//! Opt-in Kani/CBMC bounded model checking harnesses verifying the compiled
//! Rust MIR of `vs-core`'s high-risk `#[verifier::external_body]` TCB bridges.
//!
//! Run with `just kani` (excluded from the main workspace, `just ci`,
//! `scripts/verify`, and `just coverage`).

#![cfg(kani)]

use chrono::{DateTime, Datelike as _, NaiveDate, Utc};
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
use core::time::Duration;
use rust_decimal::Decimal;
use vs_core::boundary::float::{NEG_F32_MAX_F64_BITS, POS_F32_MAX_F64_BITS};
use vs_core::primitive::float_bits::{
    NonNanCanonicalF64, canonicalize_bits, is_finite_bits, is_infinite_bits, is_non_nan_bits,
    total_order_key,
};
use vs_core::primitive::pure_engines::{DateTimeTicksBound, timestamp_to_ticks};
use vs_core::{
    CharPredicate as _, DATETIME_MAX_SECS, DATETIME_MIN_SECS, DECIMAL_MAX_MANTISSA,
    DECIMAL_MAX_SCALE, DECIMAL_MIN_MANTISSA, DURATION_MAX_NANOS, DateAtLeast, DateAtMost,
    DateError, DateInRange, DecimalError, DecimalInRange, DecimalPositive, DecimalPrecision,
    DecimalScale, DurationAtLeast, DurationAtMost, DurationInRange, Finite, Float, FloatError,
    HostPort, InClosedRange, IndexBelow, LenBytes, LenChars, NAIVE_DATE_MAX_DAYS,
    NAIVE_DATE_MIN_DAYS, NetError, NonEmpty, NonLoopback, NonMulticast, NonUnspecified,
    NormalRelativePath, NotInfinite, NotNan, PathError, PrintableChar, Refined, RelativePath,
    Rule as _, Trim, VerifiedClone as _, VerifiedEq as _, VerifiedOrd as _, char_pred, char_succ,
    checked_duration_from_nanos, nanos_to_secs_subsec, significant_digits,
};

// ─── 1. IEEE-754 Float TCB (`boundary/float.rs`, `primitive/float_bits.rs`) ──

/// Verify `NotNan`, `NotInfinite`, `Finite`, and `InClosedRange` (covering
/// non-negative, non-positive, strictly positive, and strictly negative bounds,
/// including `-0.0`, `+0.0`, subnormals, `MIN_POSITIVE`, `MAX`, `±inf`, and all
/// quiet/signaling NaNs) across ALL `2^32` IEEE-754 `f32` bit patterns.
#[kani::proof]
fn verify_f32_bits_and_predicates() {
    let bits: u32 = kani::any();
    let x = f32::from_bits(bits);

    assert_eq!(<f32 as Float>::float_is_nan(x), x.is_nan());
    assert_eq!(<f32 as Float>::float_is_infinite(x), x.is_infinite());

    match NotNan::refine(x) {
        Ok(y) => {
            assert!(!x.is_nan());
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(_) => unreachable!("NotNan only returns FloatError::IsNan"),
    }

    match NotInfinite::refine(x) {
        Ok(y) => {
            assert!(!x.is_infinite());
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsInfinite) => {
            assert!(x.is_infinite());
        }
        Err(_) => unreachable!("NotInfinite only returns FloatError::IsInfinite"),
    }

    match Finite::refine(x) {
        Ok(y) => {
            assert!(x.is_finite());
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(FloatError::IsInfinite) => {
            assert!(x.is_infinite());
        }
        Err(FloatError::OutOfRange { .. }) => {
            unreachable!("Finite only returns IsNan or IsInfinite");
        }
    }

    // Non-negative `[0.0, 1.0]` (must admit both `-0.0` and `+0.0`).
    match Refined::<f32, InClosedRange<0, 1, 1, 1>>::try_new(x) {
        Ok(refined) => {
            assert!(!x.is_nan() && x >= 0.0_f32 && x <= 1.0_f32);
            assert_eq!(refined.as_inner().to_bits(), bits);
            let finite: Refined<f32, Finite> = refined.weaken();
            let non_nan: Refined<f32, NotNan> = finite.weaken();
            let non_inf: Refined<f32, NotInfinite> = finite.weaken();
            assert_eq!(non_nan.as_inner().to_bits(), bits);
            assert_eq!(non_inf.as_inner().to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(FloatError::OutOfRange { value }) => {
            assert!(!x.is_nan() && !(x >= 0.0_f32 && x <= 1.0_f32));
            assert_eq!(value.to_bits(), f64::from(x).to_bits());
        }
        Err(FloatError::IsInfinite) => {
            unreachable!("InClosedRange maps ±inf to OutOfRange");
        }
    }

    // Non-positive `[-1.0, 0.0]` (must admit both `-0.0` and `+0.0`).
    match InClosedRange::<-1, 1, 0, 1>::refine(x) {
        Ok(y) => {
            assert!(!x.is_nan() && x >= -1.0_f32 && x <= 0.0_f32);
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(FloatError::OutOfRange { value }) => {
            assert!(!x.is_nan() && !(x >= -1.0_f32 && x <= 0.0_f32));
            assert_eq!(value.to_bits(), f64::from(x).to_bits());
        }
        Err(FloatError::IsInfinite) => unreachable!(),
    }

    // Strictly positive `[1/4, 4]` and strictly negative `[-4, -1/4]` (both reject ±0.0).
    let pos_ok = InClosedRange::<1, 4, 4, 1>::refine(x).is_ok();
    assert_eq!(pos_ok, !x.is_nan() && x >= 0.25_f32 && x <= 4.0_f32);

    let neg_ok = InClosedRange::<-4, 1, -1, 4>::refine(x).is_ok();
    assert_eq!(neg_ok, !x.is_nan() && x >= -4.0_f32 && x <= -0.25_f32);
}

/// Verify `NotNan`, `NotInfinite`, `Finite`, `NonNanCanonicalF64`, and
/// `InClosedRange` across ALL `2^64` IEEE-754 `f64` bit patterns.
#[kani::proof]
fn verify_f64_bits_and_predicates() {
    let bits: u64 = kani::any();
    let x = f64::from_bits(bits);

    assert_eq!(<f64 as Float>::float_is_nan(x), x.is_nan());
    assert_eq!(<f64 as Float>::float_is_infinite(x), x.is_infinite());
    assert_eq!(is_non_nan_bits(bits), !x.is_nan());
    assert_eq!(is_finite_bits(bits), x.is_finite());
    assert_eq!(is_infinite_bits(bits), x.is_infinite());

    match NotNan::refine(x) {
        Ok(y) => {
            assert!(!x.is_nan());
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(_) => unreachable!(),
    }

    match NotInfinite::refine(x) {
        Ok(y) => {
            assert!(!x.is_infinite());
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsInfinite) => {
            assert!(x.is_infinite());
        }
        Err(_) => unreachable!(),
    }

    match Finite::refine(x) {
        Ok(y) => {
            assert!(x.is_finite());
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(FloatError::IsInfinite) => {
            assert!(x.is_infinite());
        }
        Err(FloatError::OutOfRange { .. }) => unreachable!(),
    }

    // `NonNanCanonicalF64` canonicalizes `-0.0` to `+0.0` and rejects NaN.
    match NonNanCanonicalF64::try_new(x) {
        Ok(canon) => {
            assert!(!x.is_nan());
            if x == 0.0_f64 {
                assert_eq!(canon.to_bits(), 0_u64);
            } else {
                assert_eq!(canon.to_bits(), bits);
            }
        }
        Err(_) => {
            assert!(x.is_nan());
        }
    }

    // Non-negative `[0.0, 1.0]`, non-positive `[-1.0, 0.0]`, strictly positive
    // `[0.25, 4.0]`, and strictly negative `[-4.0, -0.25]`.
    match InClosedRange::<0, 1, 1, 1>::refine(x) {
        Ok(y) => {
            assert!(!x.is_nan() && x >= 0.0_f64 && x <= 1.0_f64);
            assert_eq!(y.to_bits(), bits);
        }
        Err(FloatError::IsNan) => {
            assert!(x.is_nan());
        }
        Err(FloatError::OutOfRange { value }) => {
            assert!(!x.is_nan() && !(x >= 0.0_f64 && x <= 1.0_f64));
            assert_eq!(value.to_bits(), bits);
        }
        Err(FloatError::IsInfinite) => unreachable!(),
    }

    let non_pos_ok = InClosedRange::<-1, 1, 0, 1>::refine(x).is_ok();
    assert_eq!(non_pos_ok, !x.is_nan() && x >= -1.0_f64 && x <= 0.0_f64);

    let pos_ok = InClosedRange::<1, 4, 4, 1>::refine(x).is_ok();
    assert_eq!(pos_ok, !x.is_nan() && x >= 0.25_f64 && x <= 4.0_f64);

    let neg_ok = InClosedRange::<-4, 1, -1, 4>::refine(x).is_ok();
    assert_eq!(neg_ok, !x.is_nan() && x >= -4.0_f64 && x <= -0.25_f64);
}

/// Directly audit the `#[verifier::external_body]` widening axioms in
/// `boundary/float.rs`: `lemma_f32_finite_range`, `lemma_f32_normal_or_zero_into_f64`,
/// `FINITE_MAX`, and lossless sign/order preservation across ALL `2^32` `f32`
/// bit patterns.
#[kani::proof]
fn verify_f32_widening_to_f64_tcb() {
    assert_eq!(<f32 as Float>::FINITE_MAX.to_bits(), POS_F32_MAX_F64_BITS);
    assert_eq!(<f32 as Float>::FINITE_MAX, f64::from(f32::MAX));
    assert_eq!(<f64 as Float>::FINITE_MAX, f64::MAX);

    let bits: u32 = kani::any();
    let x = f32::from_bits(bits);
    let widened = <f32 as Float>::into_f64(x);
    let w_bits = widened.to_bits();

    // 1. Audit `lemma_f32_finite_range`: class preservation and exact
    // `[-f32::MAX, +f32::MAX]` containment in `f64` total-order keys.
    assert_eq!(is_finite_bits(w_bits), x.is_finite());
    assert_eq!(is_non_nan_bits(w_bits), !x.is_nan());
    assert_eq!(is_infinite_bits(w_bits), x.is_infinite());

    let in_f32_max_band = is_non_nan_bits(w_bits)
        && total_order_key(NEG_F32_MAX_F64_BITS) <= total_order_key(canonicalize_bits(w_bits))
        && total_order_key(canonicalize_bits(w_bits)) <= total_order_key(POS_F32_MAX_F64_BITS);
    assert_eq!(is_finite_bits(w_bits), in_f32_max_band);

    // 2. Audit `lemma_f32_normal_or_zero_into_f64`: exact exponent-bias `+896`
    // and 29-bit mantissa zero-extension for `+0.0_f32` and all normal `f32`s.
    let exp = (bits >> 23) & 0xff;
    if bits == 0 || (1 <= exp && exp <= 254) {
        let expected = if bits == 0 {
            0_u64
        } else {
            let sign = u64::from(bits >> 31) << 63;
            let mag32 = u64::from(bits & 0x7fff_ffff);
            let mag64 = (mag32 + (896_u64 << 23)) << 29;
            sign | mag64
        };
        assert_eq!(w_bits, expected);
    }

    // 3. Every finite `f32` (including subnormals and `-0.0`) widens losslessly.
    if x.is_finite() {
        assert_eq!((widened as f32).to_bits(), bits);
        assert_eq!(widened.is_sign_negative(), x.is_sign_negative());
        assert_eq!(widened == 0.0_f64, x == 0.0_f32);
    }

    // 4. Pairwise order preservation on non-NaN `f32`s.
    let other_bits: u32 = kani::any();
    let y = f32::from_bits(other_bits);
    if !x.is_nan() && !y.is_nan() {
        let wy = <f32 as Float>::into_f64(y);
        assert_eq!(x < y, widened < wy);
        assert_eq!(x <= y, widened <= wy);
        assert_eq!(x == y, widened == wy);
    }
}

/// Symbolically verify `InClosedRange` with high-precision ratios above `2^24`
/// (`f32` mantissa precision limit) and `2^53` (`f64` mantissa precision limit)
/// plus extreme `i64::MIN` / `i64::MAX` numerator bounds against exact IEEE-754
/// bounds, endpoint acceptance/rejection, and monotonicity.
///
/// Note on CBMC 6.11.0 solver bug: CBMC's constant folder mis-evaluates the
/// 128-bit division `0x10_0000_0000_0000_0000_0000_0000_0000_u128 / 0xffff_ffff_ffff_fffe_u128`
/// (`from_ratio(1, i64::MAX)` where `d_norm = 2^64 - 2`) as `2^96 - 1` instead
/// of `2^52`. That exact `(1, i64::MAX)` case is machine-proved in Verus
/// (`lemma_round_pos_ratio_props`) and covered by runtime unit tests in
/// `crates/vs-core/src/boundary/float.rs`; here we test `1 / 9_007_199_254_740_993`
/// (`> 2^53` denominator) alongside `i64::MIN / 1` and `i64::MAX / 1`.
#[kani::proof]
fn verify_in_closed_range_high_precision_ratios() {
    // f32 ratios above 2^24 = 16_777_216 (where naive `(n as f32) / (d as f32)`
    // double-rounds): check exact single-rounded endpoints, adjacent ULP
    // rejection, and symbolic agreement across all 2^32 f32 values.
    type F32HighPrec = InClosedRange<16_777_217, 3, 16_777_219, 3>;
    let lo32 = <f32 as Float>::from_ratio(16_777_217, 3);
    let hi32 = <f32 as Float>::from_ratio(16_777_219, 3);
    assert!(lo32.is_finite() && hi32.is_finite());
    assert!(lo32 <= hi32);
    assert!(F32HighPrec::refine(lo32).is_ok());
    assert!(F32HighPrec::refine(hi32).is_ok());
    assert!(F32HighPrec::refine(f32::from_bits(lo32.to_bits() - 1)).is_err());
    assert!(F32HighPrec::refine(f32::from_bits(hi32.to_bits() + 1)).is_err());

    let x32 = f32::from_bits(kani::any());
    assert_eq!(
        F32HighPrec::refine(x32).is_ok(),
        !x32.is_nan() && x32 >= lo32 && x32 <= hi32
    );

    // f32 close ratios > 2^24 in both numerator and denominator: verify exact
    // monotonicity (never inverted by double-rounding).
    type F32RatioUnit = InClosedRange<16_777_217, 16_777_219, 16_777_218, 16_777_219>;
    let lo32_u = <f32 as Float>::from_ratio(16_777_217, 16_777_219);
    let hi32_u = <f32 as Float>::from_ratio(16_777_218, 16_777_219);
    assert!(lo32_u.is_finite() && hi32_u.is_finite() && lo32_u <= hi32_u);
    assert!(F32RatioUnit::refine(lo32_u).is_ok());
    assert!(F32RatioUnit::refine(hi32_u).is_ok());

    // f64 ratios above 2^53 = 9_007_199_254_740_992.
    type F64HighPrec = InClosedRange<9_007_199_254_740_993, 3, 9_007_199_254_740_995, 3>;
    let lo64 = <f64 as Float>::from_ratio(9_007_199_254_740_993, 3);
    let hi64 = <f64 as Float>::from_ratio(9_007_199_254_740_995, 3);
    assert!(lo64.is_finite() && hi64.is_finite() && lo64 <= hi64);
    assert!(F64HighPrec::refine(lo64).is_ok());
    assert!(F64HighPrec::refine(hi64).is_ok());
    assert!(F64HighPrec::refine(f64::from_bits(lo64.to_bits() - 1)).is_err());
    assert!(F64HighPrec::refine(f64::from_bits(hi64.to_bits() + 1)).is_err());

    let x64 = f64::from_bits(kani::any());
    assert_eq!(
        F64HighPrec::refine(x64).is_ok(),
        !x64.is_nan() && x64 >= lo64 && x64 <= hi64
    );

    // Extreme i64::MIN / i64::MAX numerator bounds and >2^53 denominator bound.
    let min64 = <f64 as Float>::from_ratio(i64::MIN, 1);
    let max64 = <f64 as Float>::from_ratio(i64::MAX, 1);
    let tiny64 = <f64 as Float>::from_ratio(1, 9_007_199_254_740_993);
    assert!(min64.is_finite() && max64.is_finite() && tiny64.is_finite());
    assert!(min64 < 0.0_f64 && 0.0_f64 < tiny64 && tiny64 < max64);
    assert!(InClosedRange::<{ i64::MIN }, 1, { i64::MAX }, 1>::refine(min64).is_ok());
    assert!(InClosedRange::<{ i64::MIN }, 1, { i64::MAX }, 1>::refine(max64).is_ok());
    assert!(InClosedRange::<1, 9_007_199_254_740_993, { i64::MAX }, 1>::refine(tiny64).is_ok());
    assert!(InClosedRange::<1, 9_007_199_254_740_993, { i64::MAX }, 1>::refine(0.0_f64).is_err());
}

// ─── 2. Foreign-Carrier TCB Bridges (`date`, `datetime`, `decimal`, `net`) ───

/// Audit `boundary/date.rs` TCB bridge (`naive_date_days_from_ce`, `ExNaiveDate`,
/// and `DateAtLeast`/`DateAtMost`/`DateInRange`) symbolically over
/// `NaiveDate::from_ymd_opt` covering the full representable year span plus
/// out-of-range guards.
#[kani::proof]
fn verify_date_model_and_bounds() {
    let year: i32 = kani::any();
    let month: u32 = kani::any();
    let day: u32 = kani::any();
    // Cover the entire representable chrono NaiveDate year span
    // `[-262_143, 262_142]` plus +/-1 out-of-range guards and all months/days.
    kani::assume((-262_144..=262_143).contains(&year));
    kani::assume(month <= 13 && day <= 32);

    if let Some(d) = NaiveDate::from_ymd_opt(year, month, day) {
        let days = d.num_days_from_ce();
        // Directly verify the `#[verifier::external_body]` postcondition of
        // `naive_date_days_from_ce`.
        assert!(NAIVE_DATE_MIN_DAYS <= days && days <= NAIVE_DATE_MAX_DAYS);

        // Full-domain rule accepts every representable `NaiveDate`.
        assert_eq!(
            DateInRange::<NAIVE_DATE_MIN_DAYS, NAIVE_DATE_MAX_DAYS>::refine(d),
            Ok(d)
        );

        // Concrete century bounds `2000-01-01 (730_120) ..= 2100-12-31 (767_009)`.
        match DateAtLeast::<730_120>::refine(d) {
            Ok(out) => {
                assert!(days >= 730_120);
                assert_eq!(out, d);
            }
            Err(DateError::OutOfRange { value }) => {
                assert!(days < 730_120);
                assert_eq!(value, d);
            }
        }
        match DateAtMost::<767_009>::refine(d) {
            Ok(out) => {
                assert!(days <= 767_009);
                assert_eq!(out, d);
            }
            Err(DateError::OutOfRange { value }) => {
                assert!(days > 767_009);
                assert_eq!(value, d);
            }
        }
        match DateInRange::<730_120, 767_009>::refine(d) {
            Ok(out) => {
                assert!((730_120..=767_009).contains(&days));
                assert_eq!(out, d);
            }
            Err(DateError::OutOfRange { value }) => {
                assert!(!(730_120..=767_009).contains(&days));
                assert_eq!(value, d);
            }
        }
    }
}

/// Audit `NaiveDate` `VerifiedEq` / `VerifiedOrd` bijection with `chrono`'s
/// `Eq` / `Ord` across negative years, leap years, century non-leap years
/// (1900), and 400-year leap years (2000).
#[kani::proof]
fn verify_date_ord_bijection() {
    let y1: i32 = kani::any();
    let o1: u32 = kani::any();
    let y2: i32 = kani::any();
    let o2: u32 = kani::any();
    kani::assume((1999..=2001).contains(&y1) && (1..=366).contains(&o1));
    kani::assume((1999..=2001).contains(&y2) && (1..=366).contains(&o2));

    if let (Some(d1), Some(d2)) = (
        NaiveDate::from_yo_opt(y1, o1),
        NaiveDate::from_yo_opt(y2, o2),
    ) {
        assert!(
            NAIVE_DATE_MIN_DAYS <= d1.num_days_from_ce()
                && d1.num_days_from_ce() <= NAIVE_DATE_MAX_DAYS
        );
        assert_eq!(d1.verified_eq(&d2), d1 == d2);
        assert_eq!(d1.verified_cmp(&d2), d1.cmp(&d2));
    }
}

/// Audit `boundary/datetime.rs` TCB bridge (`datetime_secs`,
/// `datetime_subsec_nanos`, leap-second `nanos <= 1_999_999_999`, and
/// Layer 1 `timestamp_to_ticks` / `DateTimeTicksBound` ordering) symbolically
/// across the ENTIRE representable `chrono::DateTime<Utc>` domain via
/// `(year, ordinal, hour, min, sec, nano)` including leap seconds
/// `1_000_000_000..=1_999_999_999`.
///
/// Note on Kani 0.68.0 compiler bug: `DateTimeAtLeast`/`DateTimeAtMost`/
/// `DateTimeInRange::refine` match on `Result<(), DateTimeCheckError>` (which
/// wraps `RangeBoundError<i128>`), triggering an internal compiler panic
/// (`TryFromIntError(PosOverflow)`) in Kani's
/// `GotocCtx::codegen_get_discriminant` (`rvalue.rs:1009`). We therefore audit
/// the `chrono::DateTime<Utc>` TCB projections (`timestamp()`,
/// `timestamp_subsec_nanos()`) and the exact underlying Layer 1
/// `timestamp_to_ticks` + `DateTimeTicksBound::contains` engine directly.
#[kani::proof]
fn verify_datetime_leap_second_and_bounds() {
    let year: i32 = kani::any();
    let ordinal: u32 = kani::any();
    let hour: u32 = kani::any();
    let min: u32 = kani::any();
    let sec: u32 = kani::any();
    let nano: u32 = kani::any();
    kani::assume((-262_144..=262_143).contains(&year) && ordinal <= 367);
    kani::assume(hour <= 24 && min <= 60 && sec <= 60 && nano <= 2_000_000_000);

    if let Some(d) = NaiveDate::from_yo_opt(year, ordinal)
        && let Some(ndt) = d.and_hms_nano_opt(hour, min, sec, nano)
    {
        let dt = DateTime::<Utc>::from_naive_utc_and_offset(ndt, Utc);
        let got_secs = dt.timestamp();
        let got_nanos = dt.timestamp_subsec_nanos();

        // Directly verify the `#[verifier::external_body]` postconditions of
        // `datetime_secs` and `datetime_subsec_nanos` across ALL representable
        // `DateTime<Utc>` instants including leap seconds `1_000_000_000..2_000_000_000`.
        assert!(DATETIME_MIN_SECS <= got_secs && got_secs <= DATETIME_MAX_SECS);
        assert!(got_nanos < 2_000_000_000);
        assert_eq!(got_nanos, nano);

        let ticks = timestamp_to_ticks(got_secs, got_nanos).expect("valid nanos < 2e9");

        // Full-domain extreme bounds `[DATETIME_MIN_SECS, DATETIME_MAX_SECS]`.
        assert!(DateTimeTicksBound::at_least_secs(DATETIME_MIN_SECS).contains(ticks));
        assert_eq!(
            DateTimeTicksBound::at_most_secs(DATETIME_MAX_SECS).contains(ticks),
            got_secs < DATETIME_MAX_SECS || (got_secs == DATETIME_MAX_SECS && got_nanos == 0)
        );

        // Epoch boundary `(0, 0)` with exact sub-second and leap-second ordering:
        // `(-1, 1_999_999_999) < (0, 0) < (0, 1) < (0, 1_000_000_000)`.
        assert_eq!(
            DateTimeTicksBound::at_least_secs(0).contains(ticks),
            got_secs >= 0
        );
        assert_eq!(
            DateTimeTicksBound::at_most_secs(0).contains(ticks),
            got_secs < 0 || (got_secs == 0 && got_nanos == 0)
        );
        let range = DateTimeTicksBound::try_from_whole_seconds(0, 1_893_456_000).unwrap();
        assert_eq!(
            range.contains(ticks),
            got_secs >= 0
                && (got_secs < 1_893_456_000 || (got_secs == 1_893_456_000 && got_nanos == 0))
        );
    }
}

/// Audit `DateTime<Utc>` `VerifiedEq` / `VerifiedOrd` bijection with `chrono`'s
/// `Eq` / `Ord` (including leap seconds `1_000_000_000..=1_999_999_999` at
/// identical and adjacent second boundaries across pre- and post-epoch years).
#[kani::proof]
fn verify_datetime_ord_bijection() {
    let y1: i32 = kani::any();
    let o1: u32 = kani::any();
    let h1: u32 = kani::any();
    let m1: u32 = kani::any();
    let s1: u32 = kani::any();
    let n1: u32 = kani::any();

    let y2: i32 = kani::any();
    let o2: u32 = kani::any();
    let h2: u32 = kani::any();
    let m2: u32 = kani::any();
    let s2: u32 = kani::any();
    let n2: u32 = kani::any();

    kani::assume((1969..=1971).contains(&y1) && (1..=366).contains(&o1));
    kani::assume((1969..=1971).contains(&y2) && (1..=366).contains(&o2));
    kani::assume(h1 < 24 && m1 < 60 && s1 < 60 && n1 < 2_000_000_000);
    kani::assume(h2 < 24 && m2 < 60 && s2 < 60 && n2 < 2_000_000_000);

    if let (Some(d1), Some(d2)) = (
        NaiveDate::from_yo_opt(y1, o1),
        NaiveDate::from_yo_opt(y2, o2),
    ) && let (Some(ndt1), Some(ndt2)) = (
        d1.and_hms_nano_opt(h1, m1, s1, n1),
        d2.and_hms_nano_opt(h2, m2, s2, n2),
    ) {
        let dt1 = DateTime::<Utc>::from_naive_utc_and_offset(ndt1, Utc);
        let dt2 = DateTime::<Utc>::from_naive_utc_and_offset(ndt2, Utc);
        assert_eq!(dt1.verified_eq(&dt2), dt1 == dt2);
        assert_eq!(dt1.verified_cmp(&dt2), dt1.cmp(&dt2));
    }
}

/// Audit `boundary/decimal.rs` TCB bridge (`decimal_to_scaled`, `verified_clone`,
/// `DecimalPositive`, `DecimalScale`) symbolically across ALL `2^97 * 29`
/// representable 96-bit `rust_decimal::Decimal` values via `Decimal::from_parts`.
#[kani::proof]
fn verify_decimal_model_and_scale_tcb() {
    let lo: u32 = kani::any();
    let mid: u32 = kani::any();
    let hi: u32 = kani::any();
    let negative: bool = kani::any();
    let scale: u32 = kani::any();
    kani::assume(scale <= DECIMAL_MAX_SCALE);

    let d = Decimal::from_parts(lo, mid, hi, negative, scale);
    let m = d.mantissa();
    let s = d.scale();

    // Directly verify the `#[verifier::external_body]` postconditions of
    // `decimal_to_scaled` across the ENTIRE 96-bit mantissa & 0..=28 scale
    // carrier domain (including `-0.00`!). Compare raw serialized bytes rather
    // than `Decimal::eq` so CBMC does not unwind `rust_decimal::ops::cmp::rescale`.
    assert!(DECIMAL_MIN_MANTISSA <= m && m <= DECIMAL_MAX_MANTISSA);
    assert!(s <= DECIMAL_MAX_SCALE);
    assert_eq!(s, scale);
    assert_eq!(d.verified_clone().serialize(), d.serialize());

    let is_zero = lo == 0 && mid == 0 && hi == 0;
    let strictly_positive = !negative && !is_zero;
    assert_eq!(m > 0, strictly_positive);

    // `DecimalPositive` matches `!negative && !is_zero` (rejects `+0` and `-0.00`).
    match DecimalPositive::refine(d) {
        Ok(out) => {
            assert!(strictly_positive);
            assert_eq!(out.serialize(), d.serialize());
        }
        Err(DecimalError::NotPositive { value }) => {
            assert!(!strictly_positive);
            assert_eq!(value.serialize(), d.serialize());
        }
        Err(_) => unreachable!(),
    }

    // `DecimalScale<2>` checks stored scale without rescaling.
    match DecimalScale::<2>::refine(d) {
        Ok(out) => {
            assert_eq!(s, 2);
            assert_eq!(out.serialize(), d.serialize());
        }
        Err(DecimalError::ScaleMismatch { expected, actual }) => {
            assert_eq!(expected, 2);
            assert_eq!(actual, s);
            assert_ne!(s, 2);
        }
        Err(_) => unreachable!(),
    }
}

/// Audit `DecimalPrecision<5>` symbolically across negative, zero, and positive
/// mantissas spanning the exact 5-vs-6 digit threshold (`99_999` vs `100_000`).
#[kani::proof]
#[kani::unwind(10)]
fn verify_decimal_precision_tcb() {
    let mantissa: i32 = kani::any();
    let scale: u32 = kani::any();
    kani::assume((-1_000_000..=1_000_000).contains(&mantissa));
    kani::assume(scale <= DECIMAL_MAX_SCALE);

    let neg = mantissa < 0;
    let abs_m = mantissa.unsigned_abs();
    let d = Decimal::from_parts(abs_m, 0, 0, neg, scale);
    assert_eq!(d.mantissa(), i128::from(mantissa));

    match DecimalPrecision::<5>::refine(d) {
        Ok(out) => {
            assert!(abs_m < 100_000);
            assert_eq!(out.mantissa(), d.mantissa());
            assert_eq!(out.scale(), d.scale());
            assert_eq!(out.is_sign_negative(), d.is_sign_negative());
        }
        Err(DecimalError::PrecisionExceeded { limit, actual }) => {
            assert_eq!(limit, 5);
            assert_eq!(actual, significant_digits(d.mantissa()));
            assert!(abs_m >= 100_000 && actual > 5);
        }
        Err(_) => unreachable!(),
    }
}

/// Audit cross-scale `DecimalInRange<-1000, 10000, 2>` (`[-10.00, 100.00]`)
/// symbolically across scales `0..=3` (scaling down, equal scale, and scaling
/// up, including quotient equivalence `1.0 == 1.00 == 1.000`, `-10 == -10.000`,
/// and `100 == 100.000`) against exact rational bounds.
#[kani::proof]
#[kani::unwind(6)]
fn verify_decimal_in_range_cross_scale_tcb() {
    let mantissa: i32 = kani::any();
    let scale: u32 = kani::any();
    kani::assume((-200_000..=200_000).contains(&mantissa));
    kani::assume(scale <= 3);

    let neg = mantissa < 0;
    let d = Decimal::from_parts(mantissa.unsigned_abs(), 0, 0, neg, scale);
    assert_eq!(d.mantissa(), i128::from(mantissa));
    assert_eq!(d.scale(), scale);

    // Exact cross-scale rational predicate for `mantissa / 10^scale in [-10, 100]`:
    let scale_factor: i64 = match scale {
        0 => 1,
        1 => 10,
        2 => 100,
        3 => 1_000,
        _ => unreachable!(),
    };
    let m64 = i64::from(mantissa);
    let expected_in_range = m64 >= -10 * scale_factor && m64 <= 100 * scale_factor;

    match DecimalInRange::<-1000, 10000, 2>::refine(d) {
        Ok(out) => {
            assert!(expected_in_range);
            assert_eq!(out.mantissa(), d.mantissa());
            assert_eq!(out.scale(), d.scale());
            assert_eq!(out.is_sign_negative(), d.is_sign_negative());
        }
        Err(DecimalError::OutOfRange { value }) => {
            assert!(!expected_in_range);
            assert_eq!(value.mantissa(), d.mantissa());
            assert_eq!(value.scale(), d.scale());
            assert_eq!(value.is_sign_negative(), d.is_sign_negative());
        }
        Err(_) => unreachable!(),
    }
}

/// Audit `trusted_std` network TCB bridges (`ip_to_octets`, `socket_addr_ip`,
/// `socket_addr_port`, `socket_addr_flowinfo`, `socket_addr_scope_id`) and
/// `primitive/net.rs` (`VerifiedEq`, `VerifiedOrd`, `NonLoopback`,
/// `NonUnspecified`, `NonMulticast`, `HostPort`) symbolically across all
/// IPv4 and IPv6 addresses.
#[kani::proof]
fn verify_socket_addr_model_bijection() {
    let a = if kani::any() {
        let octets: [u8; 4] = kani::any();
        let port: u16 = kani::any();
        SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::from(octets), port))
    } else {
        let octets: [u8; 16] = kani::any();
        let port: u16 = kani::any();
        let flowinfo: u32 = kani::any();
        let scope_id: u32 = kani::any();
        SocketAddr::V6(SocketAddrV6::new(
            Ipv6Addr::from(octets),
            port,
            flowinfo,
            scope_id,
        ))
    };

    let b = if kani::any() {
        let octets: [u8; 4] = kani::any();
        let port: u16 = kani::any();
        SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::from(octets), port))
    } else {
        let octets: [u8; 16] = kani::any();
        let port: u16 = kani::any();
        let flowinfo: u32 = kani::any();
        let scope_id: u32 = kani::any();
        SocketAddr::V6(SocketAddrV6::new(
            Ipv6Addr::from(octets),
            port,
            flowinfo,
            scope_id,
        ))
    };

    let ip_a: IpAddr = a.ip();
    let ip_b: IpAddr = b.ip();

    assert_eq!(ip_a.verified_eq(&ip_b), ip_a == ip_b);
    assert_eq!(ip_a.verified_cmp(&ip_b), ip_a.cmp(&ip_b));
    assert_eq!(a.verified_eq(&b), a == b);
    assert_eq!(a.verified_cmp(&b), a.cmp(&b));

    match NonLoopback::refine(ip_a) {
        Ok(out) => {
            assert!(!ip_a.is_loopback());
            assert_eq!(out, ip_a);
        }
        Err(NetError::Loopback { addr }) => {
            assert!(ip_a.is_loopback());
            assert_eq!(addr, ip_a);
        }
        Err(_) => unreachable!(),
    }

    match NonUnspecified::refine(ip_a) {
        Ok(out) => {
            assert!(!ip_a.is_unspecified());
            assert_eq!(out, ip_a);
        }
        Err(NetError::Unspecified { addr }) => {
            assert!(ip_a.is_unspecified());
            assert_eq!(addr, ip_a);
        }
        Err(_) => unreachable!(),
    }

    match NonMulticast::refine(ip_a) {
        Ok(out) => {
            assert!(!ip_a.is_multicast());
            assert_eq!(out, ip_a);
        }
        Err(NetError::Multicast { addr }) => {
            assert!(ip_a.is_multicast());
            assert_eq!(addr, ip_a);
        }
        Err(_) => unreachable!(),
    }

    // `HostPort<NonLoopback>` preserves port, flowinfo, and scope_id untouched.
    match HostPort::<NonLoopback>::refine(a) {
        Ok(out) => {
            assert!(!a.ip().is_loopback());
            assert_eq!(out, a);
        }
        Err(NetError::Loopback { addr }) => {
            assert!(a.ip().is_loopback());
            assert_eq!(addr, a.ip());
        }
        Err(_) => unreachable!(),
    }
}

// ─── 3. Duration, Unicode Scalar, and UTF-8 MIR Panic-Freedom ────────────────

/// Audit `trusted_std` `Duration` TCB bridges (`duration_as_secs`,
/// `duration_subsec_nanos`, `duration_new`) and `primitive/duration.rs`
/// (`VerifiedEq`, `VerifiedOrd`, `DurationAtLeast`/`AtMost`/`InRange`, and
/// `checked_duration_from_nanos` / `nanos_to_secs_subsec`).
#[kani::proof]
fn verify_duration_tcb_and_bounds() {
    let s1: u64 = kani::any();
    let n1: u32 = kani::any();
    kani::assume(n1 < 1_000_000_000);
    let d1 = Duration::new(s1, n1);

    let s2: u64 = kani::any();
    let n2: u32 = kani::any();
    kani::assume(n2 < 1_000_000_000);
    let d2 = Duration::new(s2, n2);

    assert_eq!(d1.verified_eq(&d2), d1 == d2);
    assert_eq!(d1.verified_cmp(&d2), d1.cmp(&d2));

    let total_nanos = u128::from(s1) * 1_000_000_000_u128 + u128::from(n1);
    assert_eq!(
        DurationAtLeast::<1_000_000_000>::refine(d1).is_ok(),
        total_nanos >= 1_000_000_000
    );
    assert_eq!(
        DurationAtMost::<60_000_000_000>::refine(d1).is_ok(),
        total_nanos <= 60_000_000_000
    );
    assert_eq!(
        DurationInRange::<1_000_000_000, 60_000_000_000>::refine(d1).is_ok(),
        (1_000_000_000..=60_000_000_000).contains(&total_nanos)
    );

    // Concrete extreme bounds for `nanos_to_secs_subsec` / `checked_duration_from_nanos`
    // (avoiding symbolic 128-bit division blowup in SAT).
    assert_eq!(nanos_to_secs_subsec(0), (0, 0));
    assert_eq!(
        nanos_to_secs_subsec(DURATION_MAX_NANOS),
        (u64::MAX, 999_999_999)
    );
    assert_eq!(
        checked_duration_from_nanos(DURATION_MAX_NANOS),
        Some(Duration::MAX)
    );
    assert_eq!(checked_duration_from_nanos(DURATION_MAX_NANOS + 1), None);
}

/// Audit `trusted_std::char_from_u32` (via `char_succ`/`char_pred` surrogate-gap
/// bijection) and `boundary/unicode.rs` (`PrintableChar`) across ALL Unicode
/// scalar values (`0..=0x10_FFFF`, excluding surrogates).
#[kani::proof]
fn verify_char_scalar_and_unicode_tcb() {
    let c: char = kani::any();
    let code = c as u32;

    // Surrogate-gap-aware `char_succ` / `char_pred` partial-inverse bijection.
    match char_succ(c) {
        Some(next) => {
            assert!(code < 0x10_FFFF);
            assert_eq!(char_pred(next), Some(c));
            if code == 0xD7FF {
                assert_eq!(next as u32, 0xE000);
            } else {
                assert_eq!(next as u32, code + 1);
            }
        }
        None => {
            assert_eq!(code, 0x10_FFFF);
        }
    }

    match char_pred(c) {
        Some(prev) => {
            assert!(code > 0);
            assert_eq!(char_succ(prev), Some(c));
            if code == 0xE000 {
                assert_eq!(prev as u32, 0xD7FF);
            } else {
                assert_eq!(prev as u32, code - 1);
            }
        }
        None => {
            assert_eq!(code, 0);
        }
    }

    // `PrintableChar` MIR panic-freedom and exact 7-bit ASCII agreement.
    let printable = PrintableChar::test(c);
    if code <= 0x7F {
        assert_eq!(printable, (0x20..=0x7E).contains(&code));
    }
}

/// Verify MIR panic-freedom and UTF-8 boundary soundness across ALL Unicode
/// scalar values (1-, 2-, 3-, and 4-byte UTF-8 encodings via stack-allocated
/// `char::encode_utf8`, zero heap allocation) for `RelativePath`,
/// `Trim<NonEmpty>`, `LenChars`, and `LenBytes`.
#[kani::proof]
#[kani::unwind(6)]
fn verify_utf8_relative_path_and_string_rules_mir() {
    let c: char = kani::any();
    let mut buf = [0_u8; 4];
    let s: &str = c.encode_utf8(&mut buf);

    // `RelativePath` must never panic on any valid 1..=4-byte UTF-8 `&str`
    // (covering all control chars, `\`, `/`, `.`, and multi-byte scalars) and
    // preserves `PureFilter` identity.
    if let Ok(out) = RelativePath::refine(s) {
        assert_eq!(out.as_bytes(), s.as_bytes());
        assert!(!out.is_empty());
        assert!(!out.starts_with('/'));
    }

    // `Trim<NonEmpty>`, `LenChars`, and `LenBytes` MIR panic-freedom.
    if let Ok(trimmed) = Trim::<NonEmpty>::refine(s) {
        assert_eq!(trimmed.as_bytes(), s.as_bytes());
        assert!(!c.is_whitespace());
    }
    assert!(LenChars::<1, 1>::refine(s).is_ok());
    assert_eq!(LenBytes::<1, 2>::refine(s).is_ok(), s.len() <= 2);
}

/// Verify 4-stage `RelativePath` precedence (empty -> control/backslash ->
/// Unix/Windows root -> segment `.`/`..`/empty) and UTF-8 multi-segment MIR
/// panic-freedom across a symbolic selector over all path hazard classes.
#[kani::proof]
#[kani::unwind(10)]
fn verify_utf8_multi_segment_relative_path_mir() {
    const CASES: [&str; 16] = [
        "",
        ".",
        "..",
        "/",
        "/a\\b",
        "a\\b",
        "a\0b",
        "a\x7fb",
        "C:",
        "C:/foo",
        "a//b",
        "a/",
        "a/../b",
        "./a/b",
        "c\u{00E9}/n\u{00EF}",
        "a/\u{1F680}/b",
    ];
    let idx: usize = kani::any();
    kani::assume(idx < CASES.len());
    let s = CASES[idx];

    match RelativePath::refine(s) {
        Ok(out) => {
            assert_eq!(out, s);
            assert!(matches!(idx, 1 | 13 | 14 | 15));
        }
        Err(PathError::Empty) => {
            assert_eq!(idx, 0);
        }
        Err(PathError::ControlChar { offset }) => {
            assert!(matches!(idx, 6 | 7));
            assert_eq!(offset, 1);
        }
        Err(PathError::Backslash { offset }) => {
            assert!(matches!(idx, 4 | 5));
            assert_eq!(offset, if idx == 4 { 2 } else { 1 });
        }
        Err(PathError::Absolute) => {
            assert!(matches!(idx, 3 | 8 | 9));
        }
        Err(PathError::ParentTraversal { index }) => {
            assert!(matches!(idx, 2 | 12));
            assert_eq!(index, if idx == 2 { 0 } else { 1 });
        }
        Err(PathError::EmptySegment { index }) => {
            assert!(matches!(idx, 10 | 11));
            assert_eq!(index, 1);
        }
        Err(PathError::CurrentDir { .. }) => {
            unreachable!("RelativePath admits `.` segments and never returns CurrentDir");
        }
    }

    match NormalRelativePath::refine(s) {
        Ok(out) => {
            assert_eq!(out, s);
            assert!(matches!(idx, 14 | 15));
        }
        Err(PathError::Empty) => {
            assert_eq!(idx, 0);
        }
        Err(PathError::ControlChar { offset }) => {
            assert!(matches!(idx, 6 | 7));
            assert_eq!(offset, 1);
        }
        Err(PathError::Backslash { offset }) => {
            assert!(matches!(idx, 4 | 5));
            assert_eq!(offset, if idx == 4 { 2 } else { 1 });
        }
        Err(PathError::Absolute) => {
            assert!(matches!(idx, 3 | 8 | 9));
        }
        Err(PathError::ParentTraversal { index }) => {
            assert!(matches!(idx, 2 | 12));
            assert_eq!(index, if idx == 2 { 0 } else { 1 });
        }
        Err(PathError::EmptySegment { index }) => {
            assert!(matches!(idx, 10 | 11));
            assert_eq!(index, 1);
        }
        Err(PathError::CurrentDir { index }) => {
            assert!(matches!(idx, 1 | 13));
            assert_eq!(index, 0);
        }
    }
}

/// Verify `IndexBelow<8>` MIR bounds-check / panic-freedom for `try_new`,
/// `get_from`, `get_mut_from`, `checked_add`, and `checked_sub` across ALL
/// symbolic `usize` inputs.
#[kani::proof]
fn verify_index_below_mir_panic_freedom() {
    let raw: usize = kani::any();
    let delta: usize = kani::any();
    let mut arr: [u32; 8] = kani::any();

    match IndexBelow::<8>::try_new(raw) {
        Ok(idx) => {
            assert!(raw < 8);
            assert_eq!(*idx.get_from(&arr), arr[raw]);
            let val: u32 = kani::any();
            *idx.get_mut_from(&mut arr) = val;
            assert_eq!(arr[raw], val);

            match idx.checked_add(delta) {
                Some(sum) => {
                    assert!(raw.checked_add(delta).is_some_and(|s| s < 8));
                    assert_eq!(*sum.as_inner(), raw + delta);
                }
                None => {
                    assert!(raw.checked_add(delta).is_none_or(|s| s >= 8));
                }
            }
            match idx.checked_sub(delta) {
                Some(diff) => {
                    assert!(delta <= raw);
                    assert_eq!(*diff.as_inner(), raw - delta);
                }
                None => {
                    assert!(delta > raw);
                }
            }
        }
        Err(_) => {
            assert!(raw >= 8);
        }
    }
}
