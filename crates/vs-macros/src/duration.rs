//! Compile-time validated `duration!` range proc-macro (`ARC-L3-03`, `ARC-L1-04`).

use proc_macro2::{Literal, Span, TokenStream as TokenStream2};
use quote::quote;
use syn::parse::ParseStream;
use syn::spanned::Spanned as _;
use syn::{LitFloat, LitInt, Token};

use crate::parse_util::{RangeInput, has_non_decimal_prefix, parse_open_or_closed_range};

/// Maximum representable `core::time::Duration` in total nanoseconds
/// (`u64::MAX * 1_000_000_000 + 999_999_999 == Duration::MAX.as_nanos()`).
pub const DURATION_MAX_NANOS: u128 = 18_446_744_073_709_551_615_999_999_999;

const NANOS_PER_US: u128 = 1_000;
const NANOS_PER_MS: u128 = 1_000_000;
const NANOS_PER_SEC: u128 = 1_000_000_000;
const NANOS_PER_MIN: u128 = 60_000_000_000;
const NANOS_PER_HOUR: u128 = 3_600_000_000_000;
const NANOS_PER_DAY: u128 = 86_400_000_000_000;

#[derive(Debug, Clone, Copy)]
struct ParsedDuration {
    nanos: u128,
    span: Span,
}

/// Expand `duration!(...)` into `DurationInRange`, `DurationAtLeast`, or
/// `DurationAtMost`.
pub fn expand(input: TokenStream2, crate_path: &TokenStream2) -> syn::Result<TokenStream2> {
    let range = syn::parse::Parser::parse2(
        |stream: ParseStream<'_>| parse_open_or_closed_range(stream, "duration", parse_duration),
        input,
    )?;

    match range {
        RangeInput::Closed { lo, hi, range_span } => {
            if lo.nanos > hi.nanos {
                let err_span = lo.span.join(hi.span).unwrap_or(range_span);
                return Err(syn::Error::new(
                    err_span,
                    format!(
                        "duration! lower bound ({}ns) exceeds upper bound ({}ns)",
                        lo.nanos, hi.nanos
                    ),
                ));
            }
            let lo_lit = Literal::u128_unsuffixed(lo.nanos);
            let hi_lit = Literal::u128_unsuffixed(hi.nanos);
            Ok(quote! { #crate_path::DurationInRange<#lo_lit, #hi_lit> })
        }
        RangeInput::Lower { lo } => {
            let lo_lit = Literal::u128_unsuffixed(lo.nanos);
            Ok(quote! { #crate_path::DurationAtLeast<#lo_lit> })
        }
        RangeInput::Upper { hi } => {
            let hi_lit = Literal::u128_unsuffixed(hi.nanos);
            Ok(quote! { #crate_path::DurationAtMost<#hi_lit> })
        }
    }
}

fn parse_duration(input: ParseStream<'_>) -> syn::Result<ParsedDuration> {
    if input.peek(Token![-]) {
        let minus: Token![-] = input.parse()?;
        return Err(syn::Error::new(
            minus.span(),
            "duration! bounds must be non-negative (negative durations are not supported)",
        ));
    }

    if input.peek(LitFloat) {
        let lit: LitFloat = input.parse()?;
        return Err(syn::Error::new(
            lit.span(),
            "duration! bounds must be unsigned base-10 integers with a unit suffix (`ns`, `us`, `ms`, `s`, `m`, `h`, `d`); use a smaller unit instead of decimals",
        ));
    }

    if !input.peek(LitInt) {
        return Err(syn::Error::new(
            input.span(),
            "duration! expected an unsigned integer with a unit suffix (`ns`, `us`, `ms`, `s`, `m`, `h`, `d`), e.g. `250ms` or `30s`",
        ));
    }

    let lit: LitInt = input.parse()?;
    let span = lit.span();
    let repr = lit.to_string();

    if has_non_decimal_prefix(&repr) {
        return Err(syn::Error::new(
            span,
            format!("duration! bounds must be base-10 integer literals, got `{repr}`"),
        ));
    }

    let suffix = lit.suffix();
    let multiplier = match suffix {
        "" => {
            return Err(syn::Error::new(
                span,
                format!(
                    "duration! bound `{repr}` is missing a unit suffix; expected one of `ns`, `us`, `ms`, `s`, `m`, `h`, `d`"
                ),
            ));
        }
        "ns" => 1_u128,
        "us" => NANOS_PER_US,
        "ms" => NANOS_PER_MS,
        "s" => NANOS_PER_SEC,
        "m" => NANOS_PER_MIN,
        "h" => NANOS_PER_HOUR,
        "d" => NANOS_PER_DAY,
        other => {
            return Err(syn::Error::new(
                span,
                format!(
                    "duration! unknown unit suffix `{other}`; expected one of `ns`, `us`, `ms`, `s`, `m`, `h`, `d`"
                ),
            ));
        }
    };

    // `has_non_decimal_prefix(&repr)` already rejected non-decimal radices, so
    // `syn::LitInt::base10_digits` returns the exact underscore- and
    // suffix-stripped base-10 digits of this literal.
    let value = lit.base10_digits().parse::<u128>().map_err(|_| {
        syn::Error::new(
            span,
            format!("duration! bound `{repr}` overflows `u128` nanoseconds"),
        )
    })?;

    let nanos = value.checked_mul(multiplier).ok_or_else(|| {
        syn::Error::new(
            span,
            format!("duration! bound `{repr}` overflows `u128` nanoseconds"),
        )
    })?;

    if nanos > DURATION_MAX_NANOS {
        return Err(syn::Error::new(
            span,
            format!(
                "duration! bound `{repr}` ({nanos}ns) exceeds `core::time::Duration::MAX` ({DURATION_MAX_NANOS}ns)"
            ),
        ));
    }

    Ok(ParsedDuration { nanos, span })
}

#[cfg(test)]
mod tests {
    use quote::quote;

    use super::{DURATION_MAX_NANOS, expand};

    fn expand_vs(tokens: proc_macro2::TokenStream) -> syn::Result<String> {
        let path = quote! { ::vs };
        expand(tokens, &path).map(|out| out.to_string())
    }

    #[test]
    fn expands_closed_and_open_ended_forms_for_all_units() {
        assert_eq!(
            expand_vs(quote! { 250ms..=30s }).expect("valid closed range"),
            ":: vs :: DurationInRange < 250000000 , 30000000000 >"
        );
        assert_eq!(
            expand_vs(quote! { 0ns..=0ns }).expect("degenerate zero range"),
            ":: vs :: DurationInRange < 0 , 0 >"
        );
        assert_eq!(
            expand_vs(quote! { 1_000us..=2m }).expect("underscores + us/m"),
            ":: vs :: DurationInRange < 1000000 , 120000000000 >"
        );
        assert_eq!(
            expand_vs(quote! { 1h..=1d }).expect("h/d units"),
            ":: vs :: DurationInRange < 3600000000000 , 86400000000000 >"
        );
        assert_eq!(
            expand_vs(quote! { 500ms.. }).expect("lower open-ended"),
            ":: vs :: DurationAtLeast < 500000000 >"
        );
        assert_eq!(
            expand_vs(quote! { ..=10s }).expect("upper open-ended"),
            ":: vs :: DurationAtMost < 10000000000 >"
        );
        assert_eq!(
            expand_vs(quote! { 5s..=5000ms }).expect("equal cross-unit bounds"),
            ":: vs :: DurationInRange < 5000000000 , 5000000000 >"
        );
        assert_eq!(
            expand_vs(quote! { 1_000_us..=2_s }).expect("underscores before suffix"),
            ":: vs :: DurationInRange < 1000000 , 2000000000 >"
        );
    }

    #[test]
    fn respects_direct_vs_core_and_renamed_paths() {
        let core_path = quote! { ::vs_core };
        assert_eq!(
            expand(quote! { 1s..=2s }, &core_path)
                .expect("valid")
                .to_string(),
            ":: vs_core :: DurationInRange < 1000000000 , 2000000000 >"
        );
        let custom_path = quote! { ::my_vs };
        assert_eq!(
            expand(quote! { 1s.. }, &custom_path)
                .expect("valid")
                .to_string(),
            ":: my_vs :: DurationAtLeast < 1000000000 >"
        );
    }

    #[test]
    fn accepts_exact_duration_max_and_rejects_one_above() {
        assert_eq!(
            expand_vs(quote! { ..=18446744073709551615999999999ns }).expect("exact Duration::MAX"),
            format!(":: vs :: DurationAtMost < {DURATION_MAX_NANOS} >")
        );
        assert_eq!(
            expand_vs(quote! { 18446744073709551615s.. }).expect("u64::MAX seconds"),
            ":: vs :: DurationAtLeast < 18446744073709551615000000000 >"
        );

        let exceeds_max_ns = expand_vs(quote! { ..=18446744073709551616000000000ns })
            .expect_err("one above Duration::MAX nanos must fail");
        assert!(
            exceeds_max_ns
                .to_string()
                .contains("exceeds `core::time::Duration::MAX`")
        );

        let exceeds_max_secs = expand_vs(quote! { 18446744073709551616s.. })
            .expect_err("u64::MAX + 1 seconds must fail");
        assert!(
            exceeds_max_secs
                .to_string()
                .contains("exceeds `core::time::Duration::MAX`")
        );

        let mul_overflow = expand_vs(quote! { 999999999999999999999999999999999999d.. })
            .expect_err("u128 multiplication overflow must fail");
        assert!(mul_overflow.to_string().contains("overflows `u128`"));

        let parse_overflow = expand_vs(quote! { 999999999999999999999999999999999999999999ns.. })
            .expect_err("u128 parse overflow must fail");
        assert!(parse_overflow.to_string().contains("overflows `u128`"));
    }

    #[test]
    fn rejects_inverted_malformed_and_unsupported_ranges() {
        let inv = expand_vs(quote! { 30s..=250ms }).expect_err("inverted range must fail");
        assert!(inv.to_string().contains("lower bound"));
        assert!(inv.to_string().contains("exceeds upper bound"));

        let no_unit = expand_vs(quote! { 10..=20 }).expect_err("missing suffix must fail");
        assert!(no_unit.to_string().contains("missing a unit suffix"));

        let bad_unit = expand_vs(quote! { 10w..=20w }).expect_err("unknown suffix must fail");
        assert!(bad_unit.to_string().contains("unknown unit suffix `w`"));

        let neg = expand_vs(quote! { -1s..=5s }).expect_err("negative duration must fail");
        assert!(neg.to_string().contains("non-negative"));

        let float_lit = expand_vs(quote! { 1.5s..=2s }).expect_err("float duration must fail");
        assert!(float_lit.to_string().contains("unsigned base-10 integers"));

        let hex_lit = expand_vs(quote! { 0x10ms..=20ms }).expect_err("hex literal must fail");
        assert!(hex_lit.to_string().contains("base-10 integer literals"));

        for non_decimal in [
            quote! { 0X10ms..=20ms },
            quote! { 0x10d..=20d },
            quote! { 0b10ms..=20ms },
            quote! { 0B10ms..=20ms },
            quote! { 0o10ms..=20ms },
            quote! { 0O10ms..=20ms },
        ] {
            let err = expand_vs(non_decimal).expect_err("non-decimal literal must fail");
            assert!(err.to_string().contains("base-10 integer literals"));
        }

        let half_open = expand_vs(quote! { 1s..10s }).expect_err("half-open range must fail");
        assert!(half_open.to_string().contains("half-open `lo..hi`"));

        let half_open_upper =
            expand_vs(quote! { ..10s }).expect_err("half-open upper range must fail");
        assert!(half_open_upper.to_string().contains("half-open `..hi`"));

        let unbounded = expand_vs(quote! { .. }).expect_err("unbounded range must fail");
        assert!(unbounded.to_string().contains("unbounded `..`"));

        let trailing = expand_vs(quote! { 1s..=2s, extra }).expect_err("trailing tokens must fail");
        assert!(trailing.to_string().contains("unexpected trailing tokens"));

        let empty = expand_vs(quote! {}).expect_err("empty input must fail");
        assert!(empty.to_string().contains("empty input"));

        let missing_hi = expand_vs(quote! { 1s..= }).expect_err("missing hi must fail");
        assert!(missing_hi.to_string().contains("expected an upper bound"));

        let missing_upper = expand_vs(quote! { ..= }).expect_err("missing upper must fail");
        assert!(
            missing_upper
                .to_string()
                .contains("expected an upper bound")
        );

        let single = expand_vs(quote! { 1s }).expect_err("single value must fail");
        assert!(single.to_string().contains("expected `..=` or `..`"));
    }
}
