//! Compile-time validated `date!` range proc-macro (`ARC-L3-03`, `ARC-L4-02`).

use proc_macro2::{Literal, Span, TokenStream as TokenStream2};
use quote::quote;
use syn::parse::ParseStream;
use syn::spanned::Spanned as _;
use syn::{LitInt, Token};

use crate::parse_util::{RangeInput, has_non_decimal_prefix, parse_open_or_closed_range};

#[derive(Debug, Clone, Copy)]
struct ParsedDate {
    year: i32,
    month: u32,
    day: u32,
    days_from_ce: i32,
    span: Span,
}

/// Expand `date!(...)` into `DateInRange`, `DateAtLeast`, or `DateAtMost` with
/// exact `chrono::NaiveDate::num_days_from_ce()` `i32` constants.
pub fn expand(input: TokenStream2, crate_path: &TokenStream2) -> syn::Result<TokenStream2> {
    let range = syn::parse::Parser::parse2(
        |stream: ParseStream<'_>| parse_open_or_closed_range(stream, "date", parse_iso_date),
        input,
    )?;

    match range {
        RangeInput::Closed { lo, hi, range_span } => {
            if lo.days_from_ce > hi.days_from_ce {
                let err_span = lo.span.join(hi.span).unwrap_or(range_span);
                return Err(syn::Error::new(
                    err_span,
                    format!(
                        "date! lower bound ({:04}-{:02}-{:02}) exceeds upper bound ({:04}-{:02}-{:02})",
                        lo.year, lo.month, lo.day, hi.year, hi.month, hi.day
                    ),
                ));
            }
            let lo_lit = Literal::i32_unsuffixed(lo.days_from_ce);
            let hi_lit = Literal::i32_unsuffixed(hi.days_from_ce);
            Ok(quote! { #crate_path::DateInRange<#lo_lit, #hi_lit> })
        }
        RangeInput::Lower { lo } => {
            let lo_lit = Literal::i32_unsuffixed(lo.days_from_ce);
            Ok(quote! { #crate_path::DateAtLeast<#lo_lit> })
        }
        RangeInput::Upper { hi } => {
            let hi_lit = Literal::i32_unsuffixed(hi.days_from_ce);
            Ok(quote! { #crate_path::DateAtMost<#hi_lit> })
        }
    }
}

fn parse_iso_date(input: ParseStream<'_>) -> syn::Result<ParsedDate> {
    if input.peek(Token![-]) {
        let minus: Token![-] = input.parse()?;
        return Err(syn::Error::new(
            minus.span(),
            "date! expects an ISO 8601 `YYYY-MM-DD` date (`0000-01-01`..=`9999-12-31`); negative years are not supported",
        ));
    }

    let (year, year_span) = parse_fixed_digits_i32(input, 4, "year (`YYYY`)")?;
    let _dash1: Token![-] = input.parse().map_err(|_| {
        syn::Error::new(
            input.span(),
            "date! expected `-MM-DD` in `YYYY-MM-DD` date literal",
        )
    })?;
    let (month, month_span) = parse_fixed_digits_u32(input, 2, "month (`MM`)")?;
    let _dash2: Token![-] = input.parse().map_err(|_| {
        syn::Error::new(
            input.span(),
            "date! expected `-DD` in `YYYY-MM-DD` date literal",
        )
    })?;
    let (day, day_span) = parse_fixed_digits_u32(input, 2, "day (`DD`)")?;

    let span = year_span.join(day_span).unwrap_or(year_span);

    if !(1..=12).contains(&month) {
        return Err(syn::Error::new(
            month_span,
            format!("date! month `{month:02}` is out of range (expected `01`..=`12`)"),
        ));
    }

    let max_day = days_in_month(year, month);
    if day < 1 || day > max_day {
        return Err(syn::Error::new(
            day_span,
            format!(
                "date! invalid calendar date `{year:04}-{month:02}-{day:02}` (month {month:02} of year {year:04} has {max_day} days)"
            ),
        ));
    }

    let days_from_ce = days_from_ce(year, month, day)?;
    Ok(ParsedDate {
        year,
        month,
        day,
        days_from_ce,
        span,
    })
}

fn parse_fixed_digits_i32(
    input: ParseStream<'_>,
    expected_len: usize,
    label: &str,
) -> syn::Result<(i32, Span)> {
    let (repr, span) = parse_fixed_digit_token(input, expected_len, label)?;
    let val = repr
        .parse::<i32>()
        .map_err(|_| syn::Error::new(span, format!("date! invalid {label} literal `{repr}`")))?;
    Ok((val, span))
}

fn parse_fixed_digits_u32(
    input: ParseStream<'_>,
    expected_len: usize,
    label: &str,
) -> syn::Result<(u32, Span)> {
    let (repr, span) = parse_fixed_digit_token(input, expected_len, label)?;
    let val = repr
        .parse::<u32>()
        .map_err(|_| syn::Error::new(span, format!("date! invalid {label} literal `{repr}`")))?;
    Ok((val, span))
}

fn parse_fixed_digit_token(
    input: ParseStream<'_>,
    expected_len: usize,
    label: &str,
) -> syn::Result<(String, Span)> {
    if !input.peek(LitInt) {
        return Err(syn::Error::new(
            input.span(),
            format!("date! expected {expected_len}-digit {label} in `YYYY-MM-DD` date literal"),
        ));
    }
    let lit: LitInt = input.parse()?;
    let span = lit.span();
    if !lit.suffix().is_empty() {
        return Err(syn::Error::new(
            span,
            format!(
                "date! {label} must not carry a type suffix (`{}`)",
                lit.suffix()
            ),
        ));
    }
    let repr = lit.to_string();
    if has_non_decimal_prefix(&repr) || repr.contains('_') {
        return Err(syn::Error::new(
            span,
            format!(
                "date! {label} must be plain ASCII digits without prefixes or underscores, got `{repr}`"
            ),
        ));
    }
    if repr.len() != expected_len || !repr.bytes().all(|b| b.is_ascii_digit()) {
        return Err(syn::Error::new(
            span,
            format!("date! {label} must be exactly {expected_len} digits, got `{repr}`"),
        ));
    }
    Ok((repr, span))
}

const fn is_leap_year(year: i32) -> bool {
    let rem4 = year.rem_euclid(4);
    let rem100 = year.rem_euclid(100);
    let rem400 = year.rem_euclid(400);
    (rem4 == 0 && rem100 != 0) || rem400 == 0
}

const fn days_in_month(year: i32, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap_year(year) {
                29
            } else {
                28
            }
        }
        _ => 0,
    }
}

/// Howard Hinnant's proleptic Gregorian days-from-civil algorithm shifted to
/// `chrono::NaiveDate::num_days_from_ce()` (`0001-01-01 == 1`, `1970-01-01 == 719_163`).
fn days_from_ce(year: i32, month: u32, day: u32) -> syn::Result<i32> {
    days_from_ce_checked(year, month, day)
        .ok_or_else(|| syn::Error::new(Span::call_site(), "date! CE day count overflow"))
}

fn days_from_ce_checked(year: i32, month: u32, day: u32) -> Option<i32> {
    let y = if month <= 2 {
        year.checked_sub(1)?
    } else {
        year
    };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400); // 0..=399
    let m_adj = if month > 2 {
        month.checked_sub(3)?
    } else {
        month.checked_add(9)?
    };

    let day_zero = day.checked_sub(1)?;
    let doy = m_adj
        .checked_mul(153)?
        .checked_add(2)?
        .checked_div(5)?
        .checked_add(day_zero)?;
    let doy_i32 = i32::try_from(doy).ok()?;

    let q4 = yoe.checked_div(4)?;
    let q100 = yoe.checked_div(100)?;
    let yoe_days = yoe
        .checked_mul(365)?
        .checked_add(q4)?
        .checked_sub(q100)?
        .checked_add(doy_i32)?;

    // Standard Hinnant epoch offset is `-719_468` (days from 0000-03-01 to
    // 1970-01-01); adding `719_163` (`1970-01-01` in CE days) gives `-305`.
    era.checked_mul(146_097)?
        .checked_add(yoe_days)?
        .checked_sub(305)
}

#[cfg(test)]
mod tests {
    use quote::quote;

    use super::{days_from_ce, days_in_month, expand};

    fn expand_vs(tokens: proc_macro2::TokenStream) -> syn::Result<String> {
        let path = quote! { ::vs };
        expand(tokens, &path).map(|out| out.to_string())
    }

    #[test]
    fn full_400_year_gregorian_cycle_steps_by_exactly_one_day() {
        let mut expected = days_from_ce(1600, 1, 1).expect("1600-01-01 valid");
        let start = expected;
        for year in 1600..2000_i32 {
            for month in 1..=12_u32 {
                let max_day = days_in_month(year, month);
                for day in 1..=max_day {
                    let actual = days_from_ce(year, month, day).expect("valid calendar date");
                    assert_eq!(
                        actual, expected,
                        "mismatch at {year:04}-{month:02}-{day:02}"
                    );
                    expected = expected.checked_add(1).expect("no overflow");
                }
            }
        }
        // Exactly 146,097 days in every 400-year proleptic Gregorian cycle.
        assert_eq!(expected.checked_sub(start), Some(146_097));
    }

    #[test]
    fn ce_day_counts_match_known_chrono_landmarks() {
        assert_eq!(days_from_ce(0, 1, 1).expect("valid"), -365);
        assert_eq!(days_from_ce(0, 2, 29).expect("valid leap year 0"), -306);
        assert_eq!(days_from_ce(0, 3, 1).expect("valid"), -305);
        assert_eq!(days_from_ce(0, 12, 31).expect("valid"), 0);
        assert_eq!(days_from_ce(1, 1, 1).expect("valid"), 1);
        assert_eq!(days_from_ce(1970, 1, 1).expect("valid"), 719_163);
        assert_eq!(days_from_ce(2000, 1, 1).expect("valid"), 730_120);
        assert_eq!(days_from_ce(2020, 1, 1).expect("valid"), 737_425);
        assert_eq!(days_from_ce(2024, 5, 28).expect("valid"), 739_034);
        assert_eq!(days_from_ce(2030, 12, 31).expect("valid"), 741_442);
        assert_eq!(days_from_ce(2100, 12, 31).expect("valid"), 767_009);
        assert_eq!(days_from_ce(9999, 12, 31).expect("valid"), 3_652_059);
    }

    #[test]
    fn expands_closed_and_open_ended_date_ranges() {
        assert_eq!(
            expand_vs(quote! { 2020-01-01..=2030-12-31 }).expect("valid closed"),
            ":: vs :: DateInRange < 737425 , 741442 >"
        );
        assert_eq!(
            expand_vs(quote! { 2000-01-01.. }).expect("valid lower"),
            ":: vs :: DateAtLeast < 730120 >"
        );
        assert_eq!(
            expand_vs(quote! { ..=2100-12-31 }).expect("valid upper"),
            ":: vs :: DateAtMost < 767009 >"
        );
        assert_eq!(
            expand_vs(quote! { 2024-02-29..=2024-02-29 }).expect("valid leap day"),
            ":: vs :: DateInRange < 738945 , 738945 >"
        );
        assert_eq!(
            expand_vs(quote! { 2000-02-29..=2000-03-01 }).expect("400-year leap day"),
            ":: vs :: DateInRange < 730179 , 730180 >"
        );
        assert_eq!(
            expand_vs(quote! { 0000-01-01..=0001-01-01 }).expect("year 0 to year 1"),
            ":: vs :: DateInRange < - 365 , 1 >"
        );
    }

    #[test]
    fn respects_vs_core_crate_path() {
        let core_path = quote! { ::vs_core };
        assert_eq!(
            expand(quote! { 2020-01-01.. }, &core_path)
                .expect("valid")
                .to_string(),
            ":: vs_core :: DateAtLeast < 737425 >"
        );
    }

    #[test]
    fn rejects_invalid_calendar_dates_and_non_leap_years() {
        let non_leap =
            expand_vs(quote! { 2023-02-29..=2023-03-01 }).expect_err("non-leap Feb 29 must fail");
        assert!(
            non_leap
                .to_string()
                .contains("invalid calendar date `2023-02-29`")
        );

        let century_non_leap =
            expand_vs(quote! { 1900-02-29.. }).expect_err("1900 is not a leap year");
        assert!(
            century_non_leap
                .to_string()
                .contains("invalid calendar date `1900-02-29`")
        );

        let century_2100 =
            expand_vs(quote! { ..=2100-02-29 }).expect_err("2100 is not a leap year");
        assert!(
            century_2100
                .to_string()
                .contains("invalid calendar date `2100-02-29`")
        );

        let apr_31 = expand_vs(quote! { 2024-04-31.. }).expect_err("April has 30 days");
        assert!(apr_31.to_string().contains("has 30 days"));

        let month_0 = expand_vs(quote! { 2024-00-01.. }).expect_err("month 00 must fail");
        assert!(month_0.to_string().contains("month `00` is out of range"));

        let month_13 = expand_vs(quote! { 2024-13-01.. }).expect_err("month 13 must fail");
        assert!(month_13.to_string().contains("month `13` is out of range"));

        let day_0 = expand_vs(quote! { 2024-01-00.. }).expect_err("day 00 must fail");
        assert!(
            day_0
                .to_string()
                .contains("invalid calendar date `2024-01-00`")
        );

        let day_32 = expand_vs(quote! { 2024-01-32.. }).expect_err("day 32 must fail");
        assert!(day_32.to_string().contains("has 31 days"));
    }

    #[test]
    fn rejects_inverted_and_malformed_date_inputs() {
        let inv = expand_vs(quote! { 2030-01-01..=2020-01-01 })
            .expect_err("inverted date range must fail");
        assert!(inv.to_string().contains("lower bound"));
        assert!(inv.to_string().contains("exceeds upper bound"));

        let short_month = expand_vs(quote! { 2024-1-01.. }).expect_err("1-digit month must fail");
        assert!(short_month.to_string().contains("exactly 2 digits"));

        let short_year = expand_vs(quote! { 24-01-01.. }).expect_err("2-digit year must fail");
        assert!(short_year.to_string().contains("exactly 4 digits"));

        let underscore =
            expand_vs(quote! { 2_024-01-01.. }).expect_err("underscores in date must fail");
        assert!(
            underscore
                .to_string()
                .contains("without prefixes or underscores")
        );

        let suffixed = expand_vs(quote! { 2024i32-01-01.. }).expect_err("suffix must fail");
        assert!(
            suffixed
                .to_string()
                .contains("must not carry a type suffix")
        );

        let neg_year = expand_vs(quote! { -2024-01-01.. }).expect_err("negative year must fail");
        assert!(
            neg_year
                .to_string()
                .contains("negative years are not supported")
        );

        let half_open =
            expand_vs(quote! { 2020-01-01..2030-12-31 }).expect_err("half-open range must fail");
        assert!(half_open.to_string().contains("half-open `lo..hi`"));

        let unbounded = expand_vs(quote! { .. }).expect_err("unbounded range must fail");
        assert!(unbounded.to_string().contains("unbounded `..`"));

        let trailing = expand_vs(quote! { 2020-01-01..=2021-01-01, extra })
            .expect_err("trailing tokens must fail");
        assert!(trailing.to_string().contains("unexpected trailing tokens"));
    }
}
