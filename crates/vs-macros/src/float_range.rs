//! Compile-time validated `float_range!` closed range proc-macro
//! (`ARC-L3-03`, `ARC-L4-02`, `VS-PRIM-02`).

use proc_macro2::{Literal, Span, TokenStream as TokenStream2};
use quote::quote;
use syn::parse::ParseStream;

use crate::parse_util::{DecimalParts, parse_closed_only_range, parse_signed_decimal_parts};

/// Exact reduced rational bound `(num / den)` with `den >= 1` and
/// `gcd(|num|, den) == 1`.
#[derive(Debug, Clone, Copy)]
struct Rational64 {
    num: i64,
    den: i64,
    span: Span,
}

/// Expand `float_range!(lo..=hi)` into `InClosedRange<N1, D1, N2, D2>`.
pub fn expand(input: TokenStream2, crate_path: &TokenStream2) -> syn::Result<TokenStream2> {
    let (lo, hi, range_span) = syn::parse::Parser::parse2(
        |stream: ParseStream<'_>| {
            parse_closed_only_range(stream, "float_range", parse_rational_bound)
        },
        input,
    )?;

    // Exact overflow-free cross-multiplication in `i128`:
    // `|i64::MIN| * i64::MAX = 2^126 - 2^63 < 2^127 - 1 = i128::MAX`.
    let lhs = i128::from(lo.num)
        .checked_mul(i128::from(hi.den))
        .ok_or_else(|| syn::Error::new(range_span, "float_range! bound comparison overflow"))?;
    let rhs = i128::from(hi.num)
        .checked_mul(i128::from(lo.den))
        .ok_or_else(|| syn::Error::new(range_span, "float_range! bound comparison overflow"))?;

    if lhs > rhs {
        let err_span = lo.span.join(hi.span).unwrap_or(range_span);
        return Err(syn::Error::new(
            err_span,
            format!(
                "float_range! lower bound ({}/{}) exceeds upper bound ({}/{})",
                lo.num, lo.den, hi.num, hi.den
            ),
        ));
    }

    let n1 = Literal::i64_unsuffixed(lo.num);
    let d1 = Literal::i64_unsuffixed(lo.den);
    let n2 = Literal::i64_unsuffixed(hi.num);
    let d2 = Literal::i64_unsuffixed(hi.den);
    Ok(quote! { #crate_path::InClosedRange<#n1, #d1, #n2, #d2> })
}

fn parse_rational_bound(input: ParseStream<'_>) -> syn::Result<Rational64> {
    let parts = parse_signed_decimal_parts(input, "float_range")?;
    decimal_parts_to_rational64(&parts)
}

fn decimal_parts_to_rational64(parts: &DecimalParts) -> syn::Result<Rational64> {
    let span = parts.span;
    let total_len = parts
        .int_digits
        .len()
        .checked_add(parts.frac_digits.len())
        .ok_or_else(|| syn::Error::new(span, "float_range! literal length overflow"))?;
    let mut all_digits = String::with_capacity(total_len);
    all_digits.push_str(&parts.int_digits);
    all_digits.push_str(&parts.frac_digits);

    let trimmed_leading = all_digits.trim_start_matches('0');
    if trimmed_leading.is_empty() {
        // Canonical zero (including `-0.0`): exact `0 / 1`.
        return Ok(Rational64 {
            num: 0,
            den: 1,
            span,
        });
    }

    let trimmed = trimmed_leading.trim_end_matches('0');
    let trailing_zeros = trimmed_leading
        .len()
        .checked_sub(trimmed.len())
        .ok_or_else(|| syn::Error::new(span, "float_range! digit count underflow"))?;

    let frac_len = i64::try_from(parts.frac_digits.len())
        .map_err(|_| syn::Error::new(span, "float_range! fractional digit count overflow"))?;
    let tz_i64 = i64::try_from(trailing_zeros)
        .map_err(|_| syn::Error::new(span, "float_range! trailing zero count overflow"))?;

    // Exact mathematical value: `sign * trimmed * 10^(exp - frac_len + trailing_zeros)`.
    let pow10 = i64::from(parts.exp)
        .checked_sub(frac_len)
        .and_then(|v| v.checked_add(tz_i64))
        .ok_or_else(|| syn::Error::new(span, "float_range! bound exponent overflow"))?;

    let mag = trimmed.parse::<u128>().map_err(|_| {
        syn::Error::new(
            span,
            "float_range! bound cannot be represented as an exact `i64` rational",
        )
    })?;

    if pow10 >= 0 {
        scale_non_negative_pow10(parts.negative, mag, pow10.unsigned_abs(), span)
    } else {
        reduce_negative_pow10(parts.negative, mag, pow10.unsigned_abs(), span)
    }
}

fn scale_non_negative_pow10(
    negative: bool,
    mut mag: u128,
    shift: u64,
    span: Span,
) -> syn::Result<Rational64> {
    // `mag >= 1` (leading/trailing zeros were stripped) and `10^39 > u128::MAX`,
    // so `checked_mul(10)` terminates in at most 39 iterations for any `shift`.
    for _ in 0..shift {
        mag = mag.checked_mul(10).ok_or_else(|| {
            syn::Error::new(
                span,
                "float_range! bound exceeds exact `i64` rational range",
            )
        })?;
    }
    let num = signed_i64_from_u128(negative, mag, span)?;
    Ok(Rational64 { num, den: 1, span })
}

fn reduce_negative_pow10(
    negative: bool,
    mut mag: u128,
    neg_exp: u64,
    span: Span,
) -> syn::Result<Rational64> {
    // `pow10 < 0`: value is `sign * mag / (2^neg_exp * 5^neg_exp)`.
    // Because trailing zeros were stripped, `mag` is not divisible by 10, so
    // factoring out powers of 2 and 5 directly produces a fully reduced fraction
    // with `gcd(mag, den) == 1`.
    let twos = u64::from(mag.trailing_zeros()).min(neg_exp);
    let shift_u32 =
        u32::try_from(twos).map_err(|_| syn::Error::new(span, "float_range! shift overflow"))?;
    mag = mag
        .checked_shr(shift_u32)
        .ok_or_else(|| syn::Error::new(span, "float_range! shift overflow"))?;

    let den_twos = neg_exp
        .checked_sub(twos)
        .ok_or_else(|| syn::Error::new(span, "float_range! exponent underflow"))?;

    let mut den_fives = neg_exp;
    while den_fives > 0 && mag.checked_rem(5) == Some(0) {
        mag = mag
            .checked_div(5)
            .ok_or_else(|| syn::Error::new(span, "float_range! reduction error"))?;
        den_fives = den_fives
            .checked_sub(1)
            .ok_or_else(|| syn::Error::new(span, "float_range! exponent underflow"))?;
    }

    // `checked_mul(2)` overflows `u128` at 128 iterations and `checked_mul(5)`
    // overflows at 56 iterations, bounding both loops before `i64::try_from`
    // rejects every denominator exceeding `i64::MAX`.
    let mut den_u128: u128 = 1;
    for _ in 0..den_twos {
        den_u128 = den_u128.checked_mul(2).ok_or_else(|| {
            syn::Error::new(
                span,
                "float_range! bound denominator exceeds exact `i64` rational range",
            )
        })?;
    }
    for _ in 0..den_fives {
        den_u128 = den_u128.checked_mul(5).ok_or_else(|| {
            syn::Error::new(
                span,
                "float_range! bound denominator exceeds exact `i64` rational range",
            )
        })?;
    }

    let den = i64::try_from(den_u128).map_err(|_| {
        syn::Error::new(
            span,
            "float_range! bound denominator exceeds exact `i64` rational range",
        )
    })?;
    let num = signed_i64_from_u128(negative, mag, span)?;
    Ok(Rational64 { num, den, span })
}

fn signed_i64_from_u128(negative: bool, mag: u128, span: Span) -> syn::Result<i64> {
    const I64_MIN_MAG: u128 = 0x8000_0000_0000_0000;
    if !negative {
        return i64::try_from(mag).map_err(|_| {
            syn::Error::new(
                span,
                "float_range! bound numerator exceeds exact `i64` rational range",
            )
        });
    }
    if mag == I64_MIN_MAG {
        return Ok(i64::MIN);
    }
    let pos = i64::try_from(mag).map_err(|_| {
        syn::Error::new(
            span,
            "float_range! bound numerator exceeds exact `i64` rational range",
        )
    })?;
    pos.checked_neg().ok_or_else(|| {
        syn::Error::new(
            span,
            "float_range! bound numerator exceeds exact `i64` rational range",
        )
    })
}

#[cfg(test)]
mod tests {
    use quote::quote;

    use super::expand;

    fn expand_vs(tokens: proc_macro2::TokenStream) -> syn::Result<String> {
        let path = quote! { ::vs };
        expand(tokens, &path).map(|out| out.to_string())
    }

    #[test]
    fn expands_closed_ranges_as_reduced_exact_rationals() {
        assert_eq!(
            expand_vs(quote! { 0.0..=1.0 }).expect("unit interval"),
            ":: vs :: InClosedRange < 0 , 1 , 1 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { -0.5..=0.25 }).expect("binary fractions"),
            ":: vs :: InClosedRange < - 1 , 2 , 1 , 4 >"
        );
        assert_eq!(
            expand_vs(quote! { -1.5..=2.5 }).expect("halves"),
            ":: vs :: InClosedRange < - 3 , 2 , 5 , 2 >"
        );
        assert_eq!(
            expand_vs(quote! { 0.1..=0.9 }).expect("tenths"),
            ":: vs :: InClosedRange < 1 , 10 , 9 , 10 >"
        );
        assert_eq!(
            expand_vs(quote! { -0.0..=0.0 }).expect("canonical negative zero"),
            ":: vs :: InClosedRange < 0 , 1 , 0 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { 0..=100 }).expect("integer bounds"),
            ":: vs :: InClosedRange < 0 , 1 , 100 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { 1e-3..=1e2 }).expect("scientific notation"),
            ":: vs :: InClosedRange < 1 , 1000 , 100 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { 5e-19..=0.50000000000000000000000000000000000000 })
                .expect("reduced large denominator and stripped trailing zeros"),
            ":: vs :: InClosedRange < 1 , 2000000000000000000 , 1 , 2 >"
        );
        assert_eq!(
            expand_vs(quote! { -9223372036854775808..=9223372036854775807 })
                .expect("exact i64::MIN..=i64::MAX"),
            ":: vs :: InClosedRange < - 9223372036854775808 , 1 , 9223372036854775807 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { -9e18..=9e18 }).expect("largest single-digit 10^18 bounds"),
            ":: vs :: InClosedRange < - 9000000000000000000 , 1 , 9000000000000000000 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { 134217728e-27..=1 }).expect("exact 1 / 5^27 denominator fits i64"),
            ":: vs :: InClosedRange < 1 , 7450580596923828125 , 1 , 1 >"
        );
    }

    #[test]
    fn respects_vs_core_crate_path() {
        let core_path = quote! { ::vs_core };
        assert_eq!(
            expand(quote! { 0.0..=1.0 }, &core_path)
                .expect("valid")
                .to_string(),
            ":: vs_core :: InClosedRange < 0 , 1 , 1 , 1 >"
        );
    }

    #[test]
    fn rejects_open_ended_half_open_and_inverted_ranges() {
        let lower_open = expand_vs(quote! { 0.0.. }).expect_err("open lower rejected");
        assert!(
            lower_open
                .to_string()
                .contains("open-ended `lo..` is not supported")
        );

        let upper_open = expand_vs(quote! { ..=1.0 }).expect_err("open upper rejected");
        assert!(
            upper_open
                .to_string()
                .contains("open-ended `..=hi` is not supported")
        );

        let unbounded = expand_vs(quote! { .. }).expect_err("unbounded rejected");
        assert!(
            unbounded
                .to_string()
                .contains("open-ended ranges are not supported")
        );

        let half_open = expand_vs(quote! { 0.0..1.0 }).expect_err("half-open rejected");
        assert!(half_open.to_string().contains("half-open `lo..hi`"));

        let inverted = expand_vs(quote! { 1.5..=1.0 }).expect_err("inverted rejected");
        assert!(inverted.to_string().contains("lower bound"));
        assert!(inverted.to_string().contains("exceeds upper bound"));

        let neg_inverted = expand_vs(quote! { -0.5..=-1.0 }).expect_err("negative inverted");
        assert!(neg_inverted.to_string().contains("exceeds upper bound"));
    }

    #[test]
    fn rejects_nan_infinities_suffixes_and_unrepresentable_rationals() {
        let nan_lo = expand_vs(quote! { NaN..=1.0 }).expect_err("NaN rejected");
        assert!(nan_lo.to_string().contains("cannot be NaN"));

        let f64_nan = expand_vs(quote! { 0.0..=f64::NAN }).expect_err("f64::NAN rejected");
        assert!(f64_nan.to_string().contains("cannot be NaN"));

        let pos_inf = expand_vs(quote! { 0.0..=inf }).expect_err("inf rejected");
        assert!(pos_inf.to_string().contains("must be finite"));

        let neg_inf = expand_vs(quote! { -inf..=1.0 }).expect_err("-inf rejected");
        assert!(neg_inf.to_string().contains("must be finite"));

        let f64_inf =
            expand_vs(quote! { f64::NEG_INFINITY..=f64::INFINITY }).expect_err("f64 inf rejected");
        assert!(f64_inf.to_string().contains("must be finite"));

        let suffixed = expand_vs(quote! { 0.0f64..=1.0f64 }).expect_err("suffix rejected");
        assert!(
            suffixed
                .to_string()
                .contains("must not carry a type suffix")
        );

        let hex_bound = expand_vs(quote! { 0x10..=20 }).expect_err("hex rejected");
        assert!(hex_bound.to_string().contains("base-10 decimal literals"));

        let plus_bound = expand_vs(quote! { +0.5..=1.0 }).expect_err("leading plus rejected");
        assert!(plus_bound.to_string().contains("leading `+`"));

        let too_large = expand_vs(quote! { 0.0..=1e19 }).expect_err("10^19 exceeds i64::MAX");
        assert!(too_large.to_string().contains("exact `i64` rational"));

        let too_large_u128 = expand_vs(quote! { 0.0..=1e40 }).expect_err("10^40 overflows u128");
        assert!(too_large_u128.to_string().contains("exact `i64` rational"));

        let too_small_den =
            expand_vs(quote! { 1e-19..=1.0 }).expect_err("10^19 denominator exceeds i64::MAX");
        assert!(too_small_den.to_string().contains("exact `i64` rational"));

        let five_28_den =
            expand_vs(quote! { 268435456e-28..=1.0 }).expect_err("5^28 denominator exceeds i64");
        assert!(five_28_den.to_string().contains("exact `i64` rational"));

        let huge_neg_exp =
            expand_vs(quote! { 1e-1000..=1.0 }).expect_err("10^1000 denominator overflows u128");
        assert!(huge_neg_exp.to_string().contains("exact `i64` rational"));

        let too_big_num =
            expand_vs(quote! { 0..=9223372036854775808 }).expect_err("i64::MAX + 1 rejected");
        assert!(too_big_num.to_string().contains("exact `i64` rational"));

        let too_small_num =
            expand_vs(quote! { -9223372036854775809..=0 }).expect_err("i64::MIN - 1 rejected");
        assert!(too_small_num.to_string().contains("exact `i64` rational"));

        let trailing = expand_vs(quote! { 0.0..=1.0, extra }).expect_err("trailing rejected");
        assert!(trailing.to_string().contains("unexpected trailing tokens"));
    }
}
