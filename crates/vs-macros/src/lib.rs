//! `vs-macros` — compile-time literal helper and pattern proc-macros for `vs`
//! (`ARC-L3-03`, `VS-API-04`, `VS-VERUS-01`).
//!
//! All proc-macros in this crate run on 100% stable Rust (`rust-version =
//! "1.99.1"`, zero nightly features) and expand into `vs-core` rule types using
//! `proc-macro-crate` (`::vs` preferred, falling back to `::vs_core`).
//!
//! Provided macros:
//!
//! - [`duration!`]: closed (`lo..=hi`) and open-ended (`lo..`, `..=hi`)
//!   `core::time::Duration` nanosecond range rules (`DurationInRange`,
//!   `DurationAtLeast`, `DurationAtMost`).
//! - [`date!`]: closed (`YYYY-MM-DD..=YYYY-MM-DD`) and open-ended
//!   (`YYYY-MM-DD..`, `..=YYYY-MM-DD`) proleptic Gregorian calendar date range
//!   rules (`DateInRange`, `DateAtLeast`, `DateAtMost`).
//! - [`float_range!`]: closed (`lo..=hi` only) exact rational-encoded
//!   floating-point range rules (`InClosedRange`).
//! - [`decimal!`]: closed (`lo..=hi` only) fixed-point decimal range rules
//!   (`DecimalInRange`).
//! - [`define_pattern!`] (behind the `regex` feature): compile-time validated
//!   anchored whole-string (`\A(?:RE)\z`) regex pattern alias (`Pattern<P>` +
//!   `#[doc(hidden)]` `RegexPattern` marker).

mod date;
mod decimal;
mod duration;
mod float_range;
mod parse_util;
#[cfg(feature = "regex")]
mod pattern;

use proc_macro::TokenStream;
use proc_macro_crate::{FoundCrate, crate_name};
use proc_macro2::{Ident, Span, TokenStream as TokenStream2};
use quote::quote;

/// Expand a compile-time validated duration range literal into
/// `DurationInRange`, `DurationAtLeast`, or `DurationAtMost`.
///
/// Supported unit suffixes: `ns`, `us`, `ms`, `s`, `m`, `h`, `d`.
/// Supports closed ranges (`lo..=hi`), lower-bounded ranges (`lo..`), and
/// upper-bounded ranges (`..=hi`). Bounds are checked at compile time against
/// `u128` overflow, `core::time::Duration::MAX`, and `lo <= hi`.
///
/// # Examples
///
/// ```
/// # extern crate self as vs;
/// # pub struct DurationInRange<const MIN_NANOS: u128, const MAX_NANOS: u128>;
/// # pub struct DurationAtLeast<const MIN_NANOS: u128>;
/// # pub struct DurationAtMost<const MAX_NANOS: u128>;
/// use vs_macros::duration;
///
/// type Backoff = duration!(250ms..=30s);
/// type MinDelay = duration!(100us..);
/// type Timeout = duration!(..=5m);
///
/// fn main() {
///     let _ = (
///         core::any::type_name::<Backoff>(),
///         core::any::type_name::<MinDelay>(),
///         core::any::type_name::<Timeout>(),
///     );
/// }
/// ```
///
/// Inverted ranges fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct DurationInRange<const MIN_NANOS: u128, const MAX_NANOS: u128>;
/// use vs_macros::duration;
///
/// type Bad = duration!(30s..=250ms);
///
/// fn main() {
///     let _ = core::any::type_name::<Bad>();
/// }
/// ```
///
/// Bounds exceeding `Duration::MAX` fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct DurationAtLeast<const MIN_NANOS: u128>;
/// use vs_macros::duration;
///
/// type TooLong = duration!(18446744073709551616s..);
///
/// fn main() {
///     let _ = core::any::type_name::<TooLong>();
/// }
/// ```
#[proc_macro]
pub fn duration(input: TokenStream) -> TokenStream {
    let crate_path = vs_path();
    match duration::expand(input.into(), &crate_path) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Expand a compile-time validated ISO 8601 `YYYY-MM-DD` date range literal
/// into `DateInRange`, `DateAtLeast`, or `DateAtMost`.
///
/// Validates real proleptic Gregorian calendar dates (including leap years)
/// and emits exact `i32` days-from-CE constants matching
/// `chrono::NaiveDate::num_days_from_ce()`. Supports closed ranges
/// (`YYYY-MM-DD..=YYYY-MM-DD`) and open-ended ranges (`YYYY-MM-DD..`,
/// `..=YYYY-MM-DD`).
///
/// # Examples
///
/// ```
/// # extern crate self as vs;
/// # pub struct DateInRange<const MIN: i32, const MAX: i32>;
/// # pub struct DateAtLeast<const MIN: i32>;
/// # pub struct DateAtMost<const MAX: i32>;
/// use vs_macros::date;
///
/// type Decade = date!(2020-01-01..=2030-12-31);
/// type SinceY2K = date!(2000-01-01..);
/// type Until2100 = date!(..=2100-12-31);
///
/// fn main() {
///     let _ = (
///         core::any::type_name::<Decade>(),
///         core::any::type_name::<SinceY2K>(),
///         core::any::type_name::<Until2100>(),
///     );
/// }
/// ```
///
/// Non-leap-year February 29 fails at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct DateAtLeast<const MIN: i32>;
/// use vs_macros::date;
///
/// type InvalidLeap = date!(1900-02-29..);
///
/// fn main() {
///     let _ = core::any::type_name::<InvalidLeap>();
/// }
/// ```
///
/// Inverted date ranges fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct DateInRange<const MIN: i32, const MAX: i32>;
/// use vs_macros::date;
///
/// type Inverted = date!(2030-01-01..=2020-01-01);
///
/// fn main() {
///     let _ = core::any::type_name::<Inverted>();
/// }
/// ```
#[proc_macro]
pub fn date(input: TokenStream) -> TokenStream {
    let crate_path = vs_path();
    match date::expand(input.into(), &crate_path) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Expand a compile-time validated closed floating-point range `lo..=hi` into
/// rational-encoded `InClosedRange<N1, D1, N2, D2>`.
///
/// Accepts closed inclusive ranges `lo..=hi` exclusively; rejects open-ended
/// ranges, half-open ranges, `NaN`, infinities, inverted ranges, and bounds
/// that cannot be represented as exact `i64` reduced rationals.
///
/// # Examples
///
/// ```
/// # extern crate self as vs;
/// # pub struct InClosedRange<const N1: i64, const D1: i64, const N2: i64, const D2: i64>;
/// use vs_macros::float_range;
///
/// type UnitInterval = float_range!(0.0..=1.0);
/// type SignedHalf = float_range!(-0.5..=0.5);
///
/// fn main() {
///     let _ = (
///         core::any::type_name::<UnitInterval>(),
///         core::any::type_name::<SignedHalf>(),
///     );
/// }
/// ```
///
/// Open-ended ranges fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct InClosedRange<const N1: i64, const D1: i64, const N2: i64, const D2: i64>;
/// use vs_macros::float_range;
///
/// type Open = float_range!(0.0..);
///
/// fn main() {
///     let _ = core::any::type_name::<Open>();
/// }
/// ```
///
/// `NaN`, infinities, and inverted ranges fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct InClosedRange<const N1: i64, const D1: i64, const N2: i64, const D2: i64>;
/// use vs_macros::float_range;
///
/// type Bad = float_range!(NaN..=1.0);
///
/// fn main() {
///     let _ = core::any::type_name::<Bad>();
/// }
/// ```
#[proc_macro]
pub fn float_range(input: TokenStream) -> TokenStream {
    let crate_path = vs_path();
    match float_range::expand(input.into(), &crate_path) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Expand a compile-time validated closed fixed-point decimal range `lo..=hi`
/// into `DecimalInRange<MIN_REPR, MAX_REPR, SCALE>`.
///
/// Accepts closed inclusive ranges `lo..=hi` exclusively; rejects open-ended
/// ranges, half-open ranges, inverted ranges, scales above `rust_decimal`'s
/// maximum of `28`, and mantissas overflowing `rust_decimal`'s 96-bit limit.
///
/// # Examples
///
/// ```
/// # extern crate self as vs;
/// # pub struct DecimalInRange<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>;
/// use vs_macros::decimal;
///
/// type Price = decimal!(0.01..=999.99);
/// type Delta = decimal!(-10.5..=25);
///
/// fn main() {
///     let _ = (
///         core::any::type_name::<Price>(),
///         core::any::type_name::<Delta>(),
///     );
/// }
/// ```
///
/// Open-ended decimal ranges fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct DecimalInRange<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>;
/// use vs_macros::decimal;
///
/// type Open = decimal!(..=999.99);
///
/// fn main() {
///     let _ = core::any::type_name::<Open>();
/// }
/// ```
///
/// Inverted decimal ranges fail at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub struct DecimalInRange<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>;
/// use vs_macros::decimal;
///
/// type Inverted = decimal!(10.00..=5.00);
///
/// fn main() {
///     let _ = core::any::type_name::<Inverted>();
/// }
/// ```
#[proc_macro]
pub fn decimal(input: TokenStream) -> TokenStream {
    let crate_path = vs_path();
    match decimal::expand(input.into(), &crate_path) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Define a compile-time validated whole-string regex rule type alias
/// `Pattern<Marker>` on stable Rust.
///
/// Validates the exact anchored runtime expression `\A(?:RE)\z` with
/// `regex::RegexBuilder` (catching syntax errors, size-limit overflows, and
/// trailing-comment hazards such as `(?x)x #tail` at compile time), and emits
/// a `#[doc(hidden)]` `RegexPattern` marker implementation alongside the
/// requested `Pattern<...>` type alias.
///
/// # Examples
///
/// ```
/// # extern crate self as vs;
/// # pub mod __vstd {
/// #     pub mod prelude {
/// #         macro_rules! verus { ($($tt:tt)*) => { $($tt)* }; }
/// #         pub(crate) use verus;
/// #     }
/// # }
/// # pub trait RegexPattern: 'static { const PATTERN: &'static str; }
/// # pub struct Pattern<P: RegexPattern>(core::marker::PhantomData<fn() -> P>);
/// use vs_macros::define_pattern;
///
/// define_pattern!(
///     /// Uppercase ASCII identifier.
///     pub UpperId = r"^[A-Z]+$"
/// );
///
/// // Positive control: newline-terminated extended-mode comment closes cleanly.
/// define_pattern!(pub CommentOk = "(?x)x #tail\n");
///
/// fn main() {
///     let _ = (
///         core::any::type_name::<UpperId>(),
///         core::any::type_name::<CommentOk>(),
///     );
/// }
/// ```
///
/// A trailing `(?x)` comment without a newline comments out the closing `)\z`
/// of `\A(?:RE)\z` and fails at compile time:
///
/// ```compile_fail
/// # extern crate self as vs;
/// # pub mod __vstd {
/// #     pub mod prelude {
/// #         macro_rules! verus { ($($tt:tt)*) => { $($tt)* }; }
/// #         pub(crate) use verus;
/// #     }
/// # }
/// # pub trait RegexPattern: 'static { const PATTERN: &'static str; }
/// # pub struct Pattern<P: RegexPattern>(core::marker::PhantomData<fn() -> P>);
/// use vs_macros::define_pattern;
///
/// define_pattern!(pub CommentHazard = r"(?x)x #tail");
///
/// fn main() {
///     let _ = core::any::type_name::<CommentHazard>();
/// }
/// ```
#[cfg(feature = "regex")]
#[proc_macro]
pub fn define_pattern(input: TokenStream) -> TokenStream {
    let crate_path = vs_path();
    match pattern::expand(input.into(), &crate_path) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Resolve the path to the crate re-exporting `vs-core` rule types.
///
/// Prefers the `vs` facade; falls back to `vs-core` when the consumer depends
/// on the kernel crate directly.
fn vs_path() -> TokenStream2 {
    if let Ok(found) = crate_name("vs") {
        return found_crate_path(&found, "vs");
    }
    if let Ok(found) = crate_name("vs-core") {
        return found_crate_path(&found, "vs_core");
    }
    quote! { ::vs }
}

/// Convert a [`FoundCrate`] into an absolute leading crate path (`::vs`,
/// `::vs_core`, or the consumer's Cargo rename).
///
/// Emitting `::#ident` rather than `crate::` for [`FoundCrate::Itself`] ensures
/// the expansion resolves uniformly in library code, integration tests, and
/// doctests (where rustdoc compiles each doctest as an external crate).
fn found_crate_path(found: &FoundCrate, fallback: &str) -> TokenStream2 {
    let name = match found {
        FoundCrate::Itself => fallback,
        FoundCrate::Name(renamed) => renamed.as_str(),
    };
    let ident = Ident::new(name, Span::call_site());
    quote! { ::#ident }
}

#[cfg(test)]
mod tests {
    use proc_macro_crate::FoundCrate;

    use super::{found_crate_path, vs_path};

    #[test]
    fn crate_path_resolution_handles_itself_renamed_and_fallback() {
        assert_eq!(
            found_crate_path(&FoundCrate::Itself, "vs").to_string(),
            ":: vs"
        );
        assert_eq!(
            found_crate_path(&FoundCrate::Itself, "vs_core").to_string(),
            ":: vs_core"
        );
        assert_eq!(
            found_crate_path(&FoundCrate::Name("custom_vs".to_string()), "vs").to_string(),
            ":: custom_vs"
        );
        // Inside `vs-macros` itself (which depends on neither `vs` nor `vs-core`),
        // `vs_path()` falls back cleanly to `::vs`.
        assert_eq!(vs_path().to_string(), ":: vs");
    }
}
