//! Shared parsing helpers for `vs-macros` compile-time literal proc-macros.

use proc_macro2::Span;
use syn::parse::ParseStream;
use syn::spanned::Spanned as _;
use syn::{Ident, LitFloat, LitInt, Path, Token};

/// Three-way range shape for rule families supporting both closed and
/// one-sided bounds (`duration!`, `date!`).
#[derive(Debug)]
pub enum RangeInput<T> {
    /// Closed inclusive range `lo..=hi`.
    Closed { lo: T, hi: T, range_span: Span },
    /// Open-ended lower bound `lo..`.
    Lower { lo: T },
    /// Open-ended upper bound `..=hi`.
    Upper { hi: T },
}

/// Parse a closed (`lo..=hi`), lower-bounded (`lo..`), or upper-bounded
/// (`..=hi`) range while rejecting half-open (`lo..hi`, `..hi`), unbounded
/// (`..`), and trailing tokens.
pub fn parse_open_or_closed_range<T, F>(
    input: ParseStream<'_>,
    macro_name: &str,
    mut parse_bound: F,
) -> syn::Result<RangeInput<T>>
where
    F: FnMut(ParseStream<'_>) -> syn::Result<T>,
{
    if input.is_empty() {
        return Err(syn::Error::new(
            input.span(),
            format!(
                "{macro_name}! requires a range (`lo..=hi`, `lo..`, or `..=hi`), got empty input"
            ),
        ));
    }

    if input.peek(Token![..=]) {
        let _dots: Token![..=] = input.parse()?;
        if input.is_empty() {
            return Err(syn::Error::new(
                input.span(),
                format!("{macro_name}! expected an upper bound after `..=`"),
            ));
        }
        let hi = parse_bound(input)?;
        reject_trailing_tokens(input, macro_name)?;
        return Ok(RangeInput::Upper { hi });
    }

    if input.peek(Token![..]) {
        let dots: Token![..] = input.parse()?;
        if input.is_empty() {
            return Err(syn::Error::new(
                dots.span(),
                format!(
                    "{macro_name}! does not support unbounded `..`; use `lo..=hi`, `lo..`, or `..=hi`"
                ),
            ));
        }
        return Err(syn::Error::new(
            dots.span(),
            format!(
                "{macro_name}! does not support half-open `..hi`; use `..=hi` for an inclusive upper bound"
            ),
        ));
    }

    let lo = parse_bound(input)?;
    if input.peek(Token![..=]) {
        let dots: Token![..=] = input.parse()?;
        if input.is_empty() {
            return Err(syn::Error::new(
                dots.span(),
                format!("{macro_name}! expected an upper bound after `..=`"),
            ));
        }
        let hi = parse_bound(input)?;
        reject_trailing_tokens(input, macro_name)?;
        return Ok(RangeInput::Closed {
            lo,
            hi,
            range_span: dots.span(),
        });
    }

    if input.peek(Token![..]) {
        let dots: Token![..] = input.parse()?;
        if input.is_empty() {
            return Ok(RangeInput::Lower { lo });
        }
        return Err(syn::Error::new(
            dots.span(),
            format!(
                "{macro_name}! does not support half-open `lo..hi`; use `lo..=hi` for a closed inclusive range"
            ),
        ));
    }

    Err(syn::Error::new(
        input.span(),
        format!("{macro_name}! expected `..=` or `..` after lower bound"),
    ))
}

/// Parse a closed-only inclusive range `lo..=hi`, rejecting open-ended
/// (`lo..`, `..=hi`, `..`), half-open (`lo..hi`, `..hi`), and trailing tokens.
pub fn parse_closed_only_range<T, F>(
    input: ParseStream<'_>,
    macro_name: &str,
    mut parse_bound: F,
) -> syn::Result<(T, T, Span)>
where
    F: FnMut(ParseStream<'_>) -> syn::Result<T>,
{
    if input.is_empty() {
        return Err(syn::Error::new(
            input.span(),
            format!("{macro_name}! requires a closed range `lo..=hi`, got empty input"),
        ));
    }

    if input.peek(Token![..=]) {
        let dots: Token![..=] = input.parse()?;
        return Err(syn::Error::new(
            dots.span(),
            format!(
                "{macro_name}! only supports closed ranges `lo..=hi`; open-ended `..=hi` is not supported"
            ),
        ));
    }

    if input.peek(Token![..]) {
        let dots: Token![..] = input.parse()?;
        return Err(syn::Error::new(
            dots.span(),
            format!(
                "{macro_name}! only supports closed ranges `lo..=hi`; open-ended ranges are not supported"
            ),
        ));
    }

    let lo = parse_bound(input)?;
    if input.peek(Token![..=]) {
        let dots: Token![..=] = input.parse()?;
        if input.is_empty() {
            return Err(syn::Error::new(
                dots.span(),
                format!("{macro_name}! expected an upper bound after `..=`"),
            ));
        }
        let hi = parse_bound(input)?;
        reject_trailing_tokens(input, macro_name)?;
        return Ok((lo, hi, dots.span()));
    }

    if input.peek(Token![..]) {
        let dots: Token![..] = input.parse()?;
        if input.is_empty() {
            return Err(syn::Error::new(
                dots.span(),
                format!(
                    "{macro_name}! only supports closed ranges `lo..=hi`; open-ended `lo..` is not supported"
                ),
            ));
        }
        return Err(syn::Error::new(
            dots.span(),
            format!(
                "{macro_name}! does not support half-open `lo..hi`; use `lo..=hi` for a closed inclusive range"
            ),
        ));
    }

    Err(syn::Error::new(
        input.span(),
        format!("{macro_name}! expected `..=` in closed range `lo..=hi`"),
    ))
}

/// Reject any unconsumed trailing tokens at the end of a macro input.
pub fn reject_trailing_tokens(input: ParseStream<'_>, macro_name: &str) -> syn::Result<()> {
    if !input.is_empty() {
        return Err(syn::Error::new(
            input.span(),
            format!("unexpected trailing tokens in {macro_name}!"),
        ));
    }
    Ok(())
}

/// Parsed decimal/scientific numeric literal components prior to target
/// encoding (exact rational for `float_range!`, fixed-point for `decimal!`).
#[derive(Debug, Clone)]
pub struct DecimalParts {
    /// Whether a leading `-` sign was present.
    pub negative: bool,
    /// Base-10 integer digits (without `_` separators).
    pub int_digits: String,
    /// Base-10 fractional digits (without `_` separators).
    pub frac_digits: String,
    /// Signed base-10 exponent (`0` when no `e`/`E` exponent is written).
    pub exp: i32,
    /// Span covering the numeric bound for diagnostics.
    pub span: Span,
}

/// Parse a signed base-10 integer or floating-point literal into exact decimal
/// parts, rejecting `NaN`, infinities, type suffixes, and non-decimal radices.
pub fn parse_signed_decimal_parts(
    input: ParseStream<'_>,
    macro_name: &str,
) -> syn::Result<DecimalParts> {
    if input.peek(Token![+]) {
        let plus: Token![+] = input.parse()?;
        return Err(syn::Error::new(
            plus.span(),
            format!("{macro_name}! bounds do not accept a leading `+` sign"),
        ));
    }

    let neg_token: Option<Token![-]> = input.parse()?;
    let negative = neg_token.is_some();

    // Detect explicit non-finite identifiers/paths (e.g. `NaN`, `inf`, `-inf`,
    // `INFINITY`, `NEG_INFINITY`, `f64::NAN`, `f64::INFINITY`) to produce
    // targeted diagnostics rather than a generic literal-expected error.
    if input.peek(Ident) || input.peek(Token![::]) {
        let path: Path = input.parse()?;
        let span = join_optional_span(neg_token.map(|t| t.span()), path_span(&path));
        return Err(non_finite_or_ident_error(&path, span, macro_name));
    }

    if input.peek(LitFloat) {
        let lit: LitFloat = input.parse()?;
        let span = join_optional_span(neg_token.map(|t| t.span()), lit.span());
        if !lit.suffix().is_empty() {
            return Err(syn::Error::new(
                lit.span(),
                format!(
                    "{macro_name}! bounds must not carry a type suffix (`{}`)",
                    lit.suffix()
                ),
            ));
        }
        return split_decimal_repr(&lit.to_string(), negative, span, macro_name);
    }

    if input.peek(LitInt) {
        let lit: LitInt = input.parse()?;
        let span = join_optional_span(neg_token.map(|t| t.span()), lit.span());
        if !lit.suffix().is_empty() {
            return Err(syn::Error::new(
                lit.span(),
                format!(
                    "{macro_name}! bounds must not carry a type suffix (`{}`)",
                    lit.suffix()
                ),
            ));
        }
        let repr = lit.to_string();
        if has_non_decimal_prefix(&repr) {
            return Err(syn::Error::new(
                lit.span(),
                format!("{macro_name}! bounds must be base-10 decimal literals, got `{repr}`"),
            ));
        }
        return split_decimal_repr(&repr, negative, span, macro_name);
    }

    Err(syn::Error::new(
        input.span(),
        format!("{macro_name}! expected a finite base-10 numeric literal"),
    ))
}

/// Check whether an integer literal string uses a hex, binary, or octal prefix.
pub fn has_non_decimal_prefix(repr: &str) -> bool {
    repr.starts_with("0x")
        || repr.starts_with("0X")
        || repr.starts_with("0b")
        || repr.starts_with("0B")
        || repr.starts_with("0o")
        || repr.starts_with("0O")
}

/// Join an optional leading span with a trailing span, falling back cleanly
/// when spans come from different files or synthetic test streams.
pub fn join_optional_span(lead: Option<Span>, tail: Span) -> Span {
    lead.and_then(|start| start.join(tail)).unwrap_or(tail)
}

fn path_span(path: &Path) -> Span {
    let first = path.segments.first().map(|s| s.ident.span());
    let last = path.segments.last().map(|s| s.ident.span());
    match (first, last) {
        (Some(f), Some(l)) => f.join(l).unwrap_or(f),
        (Some(f), None) => f,
        (None, Some(l)) => l,
        (None, None) => Span::call_site(),
    }
}

fn non_finite_or_ident_error(path: &Path, span: Span, macro_name: &str) -> syn::Error {
    let last_name = path
        .segments
        .last()
        .map(|seg| seg.ident.to_string())
        .unwrap_or_default();
    let lower = last_name.to_ascii_lowercase();
    if lower == "nan" {
        syn::Error::new(span, format!("{macro_name}! bounds cannot be NaN"))
    } else if matches!(lower.as_str(), "inf" | "infinity" | "neg_infinity") {
        syn::Error::new(
            span,
            format!("{macro_name}! bounds must be finite (infinities are not allowed)"),
        )
    } else {
        syn::Error::new(
            span,
            format!(
                "{macro_name}! expected a finite base-10 numeric literal, got identifier `{last_name}`"
            ),
        )
    }
}

fn split_decimal_repr(
    repr: &str,
    negative: bool,
    span: Span,
    macro_name: &str,
) -> syn::Result<DecimalParts> {
    let (mantissa_str, exp) = if let Some(idx) = repr.find(['e', 'E']) {
        let (head, tail) = repr.split_at(idx);
        let exp_str: String = tail
            .get(1..)
            .unwrap_or_default()
            .chars()
            .filter(|&c| c != '_')
            .collect();
        let exp_val = exp_str.parse::<i32>().map_err(|_| {
            syn::Error::new(
                span,
                format!("{macro_name}! bound exponent `{exp_str}` is out of range"),
            )
        })?;
        (head, exp_val)
    } else {
        (repr, 0_i32)
    };

    let (int_raw, frac_raw) = mantissa_str.split_once('.').unwrap_or((mantissa_str, ""));

    // Callers only pass unsuffixed `syn::LitFloat` or base-10 `syn::LitInt`
    // tokens, whose Rust lexical grammar guarantees non-empty ASCII integer
    // digits and ASCII fractional digits once `_` separators are removed.
    let int_digits: String = int_raw.chars().filter(|&c| c != '_').collect();
    let frac_digits: String = frac_raw.chars().filter(|&c| c != '_').collect();

    Ok(DecimalParts {
        negative,
        int_digits,
        frac_digits,
        exp,
        span,
    })
}

#[cfg(test)]
mod tests {
    use quote::quote;
    use syn::parse::ParseStream;

    use super::{has_non_decimal_prefix, parse_signed_decimal_parts};

    #[test]
    fn detects_all_non_decimal_radix_prefixes_and_accepts_decimal() {
        for prefixed in ["0x10", "0X10", "0b10", "0B10", "0o10", "0O10"] {
            assert!(
                has_non_decimal_prefix(prefixed),
                "expected non-decimal prefix for `{prefixed}`"
            );
        }

        for decimal in ["", "0", "00", "01", "10", "1x", "0d10"] {
            assert!(
                !has_non_decimal_prefix(decimal),
                "did not expect non-decimal prefix for `{decimal}`"
            );
        }
    }

    #[test]
    fn parses_signed_decimal_parts_and_rejects_malformed_bounds() {
        let parts = syn::parse::Parser::parse2(
            |stream: ParseStream<'_>| parse_signed_decimal_parts(stream, "test"),
            quote! { -1_0.2_5E+1_0 },
        )
        .expect("valid scientific literal");
        assert!(parts.negative);
        assert_eq!(parts.int_digits, "10");
        assert_eq!(parts.frac_digits, "25");
        assert_eq!(parts.exp, 10);

        let leading_colons_nan = syn::parse::Parser::parse2(
            |stream: ParseStream<'_>| parse_signed_decimal_parts(stream, "test"),
            quote! { ::core::f64::NAN },
        )
        .expect_err("leading :: NaN path rejected");
        assert!(leading_colons_nan.to_string().contains("cannot be NaN"));

        let ident = syn::parse::Parser::parse2(
            |stream: ParseStream<'_>| parse_signed_decimal_parts(stream, "test"),
            quote! { foo },
        )
        .expect_err("arbitrary ident rejected");
        assert!(ident.to_string().contains("got identifier `foo`"));

        let str_lit = syn::parse::Parser::parse2(
            |stream: ParseStream<'_>| parse_signed_decimal_parts(stream, "test"),
            quote! { "1.0" },
        )
        .expect_err("string literal rejected");
        assert!(
            str_lit
                .to_string()
                .contains("expected a finite base-10 numeric literal")
        );

        let suffixed_int = syn::parse::Parser::parse2(
            |stream: ParseStream<'_>| parse_signed_decimal_parts(stream, "test"),
            quote! { 10i32 },
        )
        .expect_err("suffixed integer rejected");
        assert!(
            suffixed_int
                .to_string()
                .contains("must not carry a type suffix (`i32`)")
        );

        let exp_overflow = syn::parse::Parser::parse2(
            |stream: ParseStream<'_>| parse_signed_decimal_parts(stream, "test"),
            quote! { 1e999999999999 },
        )
        .expect_err("out-of-range i32 exponent rejected");
        assert!(exp_overflow.to_string().contains("is out of range"));
    }
}
