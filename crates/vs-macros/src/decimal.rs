//! Compile-time validated `decimal!` closed range proc-macro
//! (`ARC-L3-03`, `ARC-L4-02`, `VS-PRIM-02`).

use proc_macro2::{Literal, Span, TokenStream as TokenStream2};
use quote::quote;
use syn::parse::ParseStream;

use crate::parse_util::{DecimalParts, parse_closed_only_range, parse_signed_decimal_parts};

/// Maximum fractional scale supported by `rust_decimal::Decimal` (`0..=28`).
const DECIMAL_MAX_SCALE: u8 = 28;

/// Maximum unsigned 96-bit mantissa magnitude supported by `rust_decimal::Decimal`
/// (`2^96 - 1 == 79_228_162_514_264_337_593_543_950_335`).
const DECIMAL_MAX_MANTISSA: u128 = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF;

#[derive(Debug, Clone, Copy)]
struct DecimalEndpoint {
    mantissa: i128,
    scale: u8,
    span: Span,
}

/// Expand `decimal!(lo..=hi)` into `DecimalInRange<MIN_REPR, MAX_REPR, SCALE>`.
pub fn expand(input: TokenStream2, crate_path: &TokenStream2) -> syn::Result<TokenStream2> {
    let (lo, hi, range_span) = syn::parse::Parser::parse2(
        |stream: ParseStream<'_>| {
            parse_closed_only_range(stream, "decimal", parse_decimal_endpoint)
        },
        input,
    )?;

    let common_scale = lo.scale.max(hi.scale);
    let lo_scaled = rescale_to(lo, common_scale)?;
    let hi_scaled = rescale_to(hi, common_scale)?;

    if lo_scaled > hi_scaled {
        let err_span = lo.span.join(hi.span).unwrap_or(range_span);
        return Err(syn::Error::new(
            err_span,
            format!(
                "decimal! lower bound ({lo_scaled}e-{common_scale}) exceeds upper bound ({hi_scaled}e-{common_scale})"
            ),
        ));
    }

    let lo_lit = Literal::i128_unsuffixed(lo_scaled);
    let hi_lit = Literal::i128_unsuffixed(hi_scaled);
    let scale_lit = Literal::u8_unsuffixed(common_scale);
    Ok(quote! { #crate_path::DecimalInRange<#lo_lit, #hi_lit, #scale_lit> })
}

fn parse_decimal_endpoint(input: ParseStream<'_>) -> syn::Result<DecimalEndpoint> {
    let parts = parse_signed_decimal_parts(input, "decimal")?;
    decimal_parts_to_endpoint(&parts)
}

fn decimal_parts_to_endpoint(parts: &DecimalParts) -> syn::Result<DecimalEndpoint> {
    let span = parts.span;
    let frac_len = i64::try_from(parts.frac_digits.len())
        .map_err(|_| syn::Error::new(span, "decimal! fractional digit count overflow"))?;
    let raw_scale = frac_len
        .checked_sub(i64::from(parts.exp))
        .ok_or_else(|| syn::Error::new(span, "decimal! scale calculation overflow"))?;

    if raw_scale > i64::from(DECIMAL_MAX_SCALE) {
        return Err(syn::Error::new(
            span,
            format!(
                "decimal! bound scale `{raw_scale}` exceeds `rust_decimal` maximum scale of {DECIMAL_MAX_SCALE}"
            ),
        ));
    }

    let total_len = parts
        .int_digits
        .len()
        .checked_add(parts.frac_digits.len())
        .ok_or_else(|| syn::Error::new(span, "decimal! literal length overflow"))?;
    let mut all_digits = String::with_capacity(total_len);
    all_digits.push_str(&parts.int_digits);
    all_digits.push_str(&parts.frac_digits);

    let trimmed = all_digits.trim_start_matches('0');
    if trimmed.is_empty() {
        // `raw_scale <= DECIMAL_MAX_SCALE (28)` was checked above, so
        // `u8::try_from` succeeds iff `0 <= raw_scale <= 28` and fails iff
        // `raw_scale < 0` (canonical scale `0`).
        let scale = u8::try_from(raw_scale).unwrap_or(0);
        return Ok(DecimalEndpoint {
            mantissa: 0,
            scale,
            span,
        });
    }

    let mut mag = trimmed.parse::<u128>().map_err(|_| {
        syn::Error::new(
            span,
            "decimal! bound mantissa exceeds `rust_decimal` 96-bit precision limit",
        )
    })?;

    // `raw_scale <= DECIMAL_MAX_SCALE (28)` was checked above, so
    // `u8::try_from` succeeds iff `0 <= raw_scale <= 28` and fails iff
    // `raw_scale < 0`.
    let scale = if let Ok(scale) = u8::try_from(raw_scale) {
        scale
    } else {
        let shift = raw_scale.unsigned_abs();
        // `mag >= 1` (leading zeros were stripped) and `10^39 > u128::MAX`, so
        // `checked_mul(10)` terminates in at most 39 iterations for any `shift`.
        for _ in 0..shift {
            mag = mag.checked_mul(10).ok_or_else(|| {
                syn::Error::new(
                    span,
                    "decimal! bound exceeds `rust_decimal` 96-bit mantissa limit",
                )
            })?;
        }
        0_u8
    };

    if mag > DECIMAL_MAX_MANTISSA {
        return Err(syn::Error::new(
            span,
            "decimal! bound exceeds `rust_decimal` 96-bit mantissa limit",
        ));
    }

    let signed = signed_i128_from_u96(parts.negative, mag, span)?;
    Ok(DecimalEndpoint {
        mantissa: signed,
        scale,
        span,
    })
}

fn rescale_to(endpoint: DecimalEndpoint, target_scale: u8) -> syn::Result<i128> {
    let diff = target_scale
        .checked_sub(endpoint.scale)
        .ok_or_else(|| syn::Error::new(endpoint.span, "decimal! scale alignment underflow"))?;
    let mut scaled = endpoint.mantissa;
    for _ in 0..diff {
        scaled = scaled.checked_mul(10).ok_or_else(|| {
            syn::Error::new(
                endpoint.span,
                format!(
                    "decimal! bound exceeds `rust_decimal` 96-bit mantissa limit when aligned to common scale {target_scale}"
                ),
            )
        })?;
    }
    if scaled.unsigned_abs() > DECIMAL_MAX_MANTISSA {
        return Err(syn::Error::new(
            endpoint.span,
            format!(
                "decimal! bound exceeds `rust_decimal` 96-bit mantissa limit when aligned to common scale {target_scale}"
            ),
        ));
    }
    Ok(scaled)
}

fn signed_i128_from_u96(negative: bool, mag: u128, span: Span) -> syn::Result<i128> {
    // Caller guarantees `mag <= DECIMAL_MAX_MANTISSA < i128::MAX`.
    let pos = i128::try_from(mag)
        .map_err(|_| syn::Error::new(span, "decimal! mantissa conversion overflow"))?;
    if negative {
        pos.checked_neg()
            .ok_or_else(|| syn::Error::new(span, "decimal! mantissa negation overflow"))
    } else {
        Ok(pos)
    }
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
    fn expands_closed_decimal_ranges_with_aligned_scale() {
        assert_eq!(
            expand_vs(quote! { 0.01..=999.99 }).expect("currency range"),
            ":: vs :: DecimalInRange < 1 , 99999 , 2 >"
        );
        assert_eq!(
            expand_vs(quote! { -10.5..=25 }).expect("mixed scale alignment"),
            ":: vs :: DecimalInRange < - 105 , 250 , 1 >"
        );
        assert_eq!(
            expand_vs(quote! { 0..=100 }).expect("zero scale"),
            ":: vs :: DecimalInRange < 0 , 100 , 0 >"
        );
        assert_eq!(
            expand_vs(quote! { -0.00..=0.00 }).expect("canonical negative zero"),
            ":: vs :: DecimalInRange < 0 , 0 , 2 >"
        );
        assert_eq!(
            expand_vs(quote! { 0e5..=1 }).expect("zero with positive exponent has scale 0"),
            ":: vs :: DecimalInRange < 0 , 1 , 0 >"
        );
        assert_eq!(
            expand_vs(quote! { 1_000.25..=2_000.5 }).expect("underscores + mixed scales"),
            ":: vs :: DecimalInRange < 100025 , 200050 , 2 >"
        );
        assert_eq!(
            expand_vs(quote! { 1e-2..=1e2 }).expect("scientific notation"),
            ":: vs :: DecimalInRange < 1 , 10000 , 2 >"
        );
        assert_eq!(
            expand_vs(quote! { 0.0000000000000000000000000001..=1 }).expect("exact max scale 28"),
            ":: vs :: DecimalInRange < 1 , 10000000000000000000000000000 , 28 >"
        );
        assert_eq!(
            expand_vs(quote! { -79228162514264337593543950335..=79228162514264337593543950335 })
                .expect("exact rust_decimal MIN..=MAX"),
            ":: vs :: DecimalInRange < - 79228162514264337593543950335 , 79228162514264337593543950335 , 0 >"
        );
        assert_eq!(
            expand_vs(quote! { 0..=7e28 }).expect("largest single-digit 10^28 bound"),
            ":: vs :: DecimalInRange < 0 , 70000000000000000000000000000 , 0 >"
        );
        assert_eq!(
            expand_vs(quote! { 0.1..=7922816251426433759354395033 })
                .expect("largest scale-1 aligned upper bound"),
            ":: vs :: DecimalInRange < 1 , 79228162514264337593543950330 , 1 >"
        );
    }

    #[test]
    fn respects_vs_core_crate_path() {
        let core_path = quote! { ::vs_core };
        assert_eq!(
            expand(quote! { 0.01..=999.99 }, &core_path)
                .expect("valid")
                .to_string(),
            ":: vs_core :: DecimalInRange < 1 , 99999 , 2 >"
        );
    }

    #[test]
    fn rejects_open_ended_half_open_and_inverted_ranges() {
        let lower_open = expand_vs(quote! { 0.01.. }).expect_err("open lower rejected");
        assert!(
            lower_open
                .to_string()
                .contains("open-ended `lo..` is not supported")
        );

        let upper_open = expand_vs(quote! { ..=999.99 }).expect_err("open upper rejected");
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

        let half_open = expand_vs(quote! { 0.01..999.99 }).expect_err("half-open rejected");
        assert!(half_open.to_string().contains("half-open `lo..hi`"));

        let inverted = expand_vs(quote! { 10.00..=5.00 }).expect_err("inverted rejected");
        assert!(inverted.to_string().contains("lower bound"));
        assert!(inverted.to_string().contains("exceeds upper bound"));

        let mixed_inverted = expand_vs(quote! { 1.01..=1 }).expect_err("mixed-scale inverted");
        assert!(mixed_inverted.to_string().contains("exceeds upper bound"));
    }

    #[test]
    fn rejects_scale_overflow_mantissa_overflow_and_invalid_literals() {
        let scale_29 =
            expand_vs(quote! { 0.00000000000000000000000000001..=1 }).expect_err("scale 29");
        assert!(
            scale_29
                .to_string()
                .contains("exceeds `rust_decimal` maximum scale of 28")
        );

        let scale_29_zeros = expand_vs(quote! { 0.00000000000000000000000000000..=1 })
            .expect_err("29 trailing zeros still exceeds scale 28");
        assert!(
            scale_29_zeros
                .to_string()
                .contains("exceeds `rust_decimal` maximum scale of 28")
        );

        let mantissa_over =
            expand_vs(quote! { 0..=79228162514264337593543950336 }).expect_err("u96::MAX + 1");
        assert!(mantissa_over.to_string().contains("96-bit mantissa limit"));

        let align_over = expand_vs(quote! { 0.01..=79228162514264337593543950335 })
            .expect_err("rescaling upper bound overflows 96-bit mantissa");
        assert!(
            align_over
                .to_string()
                .contains("96-bit mantissa limit when aligned to common scale 2")
        );

        let align_step_over = expand_vs(quote! { 0.1..=7922816251426433759354395034 })
            .expect_err("one step above largest scale-1 aligned upper bound");
        assert!(
            align_step_over
                .to_string()
                .contains("96-bit mantissa limit when aligned to common scale 1")
        );

        let align_i128_over =
            expand_vs(quote! { 0.0000000000000000000000000001..=79228162514264337593543950335 })
                .expect_err("rescaling across scale 28 overflows i128");
        assert!(
            align_i128_over
                .to_string()
                .contains("96-bit mantissa limit when aligned to common scale 28")
        );

        let sci_u96_over = expand_vs(quote! { 0..=8e28 })
            .expect_err("8e28 fits in u128 but exceeds 96-bit mantissa");
        assert!(sci_u96_over.to_string().contains("96-bit mantissa limit"));

        let sci_shift_29 = expand_vs(quote! { 0..=1e29 }).expect_err("1e29 exceeds 96-bit limit");
        assert!(sci_shift_29.to_string().contains("96-bit mantissa limit"));

        let exp_over = expand_vs(quote! { 0..=1e40 }).expect_err("exponent u128 overflow");
        assert!(exp_over.to_string().contains("96-bit mantissa limit"));

        let nan_bound = expand_vs(quote! { NaN..=1.0 }).expect_err("NaN rejected");
        assert!(nan_bound.to_string().contains("cannot be NaN"));

        let inf_bound = expand_vs(quote! { 0.0..=inf }).expect_err("inf rejected");
        assert!(inf_bound.to_string().contains("must be finite"));

        let suffixed = expand_vs(quote! { 0.01f64..=1.0 }).expect_err("suffix rejected");
        assert!(
            suffixed
                .to_string()
                .contains("must not carry a type suffix")
        );

        let trailing = expand_vs(quote! { 0.01..=1.0, extra }).expect_err("trailing rejected");
        assert!(trailing.to_string().contains("unexpected trailing tokens"));
    }
}
