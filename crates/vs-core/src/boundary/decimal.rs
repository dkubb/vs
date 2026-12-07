//! Layer 4 quarantined fixed-point `Decimal` boundary rules (`ARC-L4-02`,
//! `VS-CORE-06`, `VS-PRIM-02`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`).
//!
//! Validation rules for [`rust_decimal::Decimal`]. Each primitive is a
//! Verus-verified [`PureFilter<Decimal>`] returning the flat [`DecimalError`]
//! enum and delegating sign, digit-count, and overflow-free cross-scale range
//! logic to Layer 1's pure [`ScaledDecimal`], [`mantissa_digits`], and
//! [`DecimalRangeBound`] engines (`ARC-L1-06`).
//!
//! Available behind the `decimal` Cargo feature, which pulls in `rust_decimal`
//! (`default-features = false`).
//!
//! ## Trust boundary (`VS-TCB-01`)
//!
//! - **Verified outside TCB:** all four rule contracts ([`DecimalPositive`],
//!   [`DecimalScale`], [`DecimalPrecision`], [`DecimalInRange`]), Layer 1
//!   sign/digit/cross-scale rational ordering (`ScaledDecimal::is_positive`,
//!   `mantissa_digits`, `DecimalRangeBound`), [`PureFilter`] identity
//!   preservation (`out == raw`), and machine-checked `SchemaRule::lemma_schema_exact`
//!   for [`DecimalPositive`] and [`DecimalInRange`].
//! - **Quarantined Layer 4 TCB:** `rust_decimal::Decimal` representation
//!   projections (`mantissa()`, `scale()`, `Copy` clone), sealed compile-time
//!   `Gate::VALID` assertions, `serde` wire bridging, and `proptest` strategy
//!   construction.
//! - **Why `Decimal` omits `VerifiedEq` / `VerifiedOrd`:** [`Decimal`]'s
//!   `Model` is `(mantissa: int, scale: nat)` so representation-sensitive rules
//!   ([`DecimalScale`], [`DecimalPrecision`]) distinguish `1.0` (`(10, 1)`)
//!   from `1.00` (`(100, 2)`). By contrast, `rust_decimal::Decimal`'s standard
//!   `PartialEq`/`Ord` compare mathematical rational value (`1.0 == 1.00`).
//!   Omitting `VerifiedEq`/`VerifiedOrd` on `Decimal` prevents any silent
//!   contradiction between standard value equality and structural model equality.
//! - **Schema reflection policy (`VS-SCH-01`):** [`DecimalPositive`] and
//!   [`DecimalInRange`] expose exact Verus-proved [`SchemaRule`] intervals
//!   (`[1e-28, +inf)` and `[MIN_REPR / 10^SCALE, MAX_REPR / 10^SCALE]`,
//!   canonically scale-reduced). [`DecimalScale`] and [`DecimalPrecision`]
//!   constrain representation rather than mathematical value and deliberately
//!   omit [`SchemaRule`]; [`crate::admitted_set!`] reports
//!   `"opaque (hand-written refine)"` for them.
//! - **Single audited construction point:** zero `Refined::from_proven` calls
//!   exist in this module; `DeserializeRule` and `ArbitraryRule` converge on
//!   [`Refined::try_new`].

use crate::algebra::schema::{Schema, SchemaRule, SchemaValue};
#[cfg(verus_only)]
use crate::algebra::schema::{
    SpecDecimalInterval, SpecScalarInterval, SpecSchema, SpecSchemaValue,
    lemma_reduce_decimal_bound_props, spec_pow10 as schema_pow10, spec_reduce_decimal_bound,
};
#[cfg(feature = "decimal-serde")]
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, unwrap_proved_some};
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedClone};
use crate::primitive::pure_engines::{DecimalRangeBound, ScaledDecimal, mantissa_digits};
#[cfg(verus_only)]
use crate::primitive::pure_engines::{
    lemma_pow10_mono, lemma_pow10_pos, spec_decimal_lt, spec_mantissa_digits,
    spec_pow10 as engine_pow10,
};
use crate::trusted_std::{Gate, force_gate, sealed::GateSealed};
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use rust_decimal::Decimal;
use vstd::prelude::*;

verus! {

/// Maximum fractional scale supported by `rust_decimal::Decimal` (`0..=28`).
pub const DECIMAL_MAX_SCALE: u32 = 28;

/// Maximum fractional scale supported by `rust_decimal::Decimal` as `u8` (`0..=28`).
pub const DECIMAL_MAX_SCALE_U8: u8 = 28;

/// Maximum mantissa decimal-digit precision representable by `rust_decimal::Decimal`
/// (`2^96 - 1` has 29 decimal digits).
pub const DECIMAL_MAX_PRECISION: u8 = 29;

/// Maximum signed mantissa representable by `rust_decimal::Decimal` (`2^96 - 1`).
pub const DECIMAL_MAX_MANTISSA: i128 = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF;

/// Minimum signed mantissa representable by `rust_decimal::Decimal` (`-(2^96 - 1)`).
pub const DECIMAL_MIN_MANTISSA: i128 = -0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF;

/// Verus external type specification for `rust_decimal::Decimal` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDecimal(Decimal);

/// Uninterpreted signed 96-bit mantissa projection of a `rust_decimal::Decimal`
/// (Layer 4 TCB projection of `Decimal::mantissa()`).
pub uninterp spec fn spec_decimal_mantissa(d: Decimal) -> int;

/// Uninterpreted base-10 fractional scale projection of a `rust_decimal::Decimal`
/// (Layer 4 TCB projection of `Decimal::scale()`).
pub uninterp spec fn spec_decimal_scale(d: Decimal) -> nat;

impl Model for Decimal {
    type M = (int, nat);

    open spec fn model(&self) -> (int, nat) {
        (spec_decimal_mantissa(*self), spec_decimal_scale(*self))
    }
}

impl StableModel for Decimal {

}

impl VerifiedClone for Decimal {
    #[verifier::external_body]
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        decimal_clone_impl(self)
    }
}

impl SchemaValue for Decimal {
    open spec fn to_schema_val(v: (int, nat)) -> SpecSchemaValue {
        SpecSchemaValue::Decimal { mantissa: v.0, scale: v.1 }
    }

    open spec fn spec_in_domain(v: (int, nat)) -> bool {
        DECIMAL_MIN_MANTISSA as int <= v.0 && v.0 <= DECIMAL_MAX_MANTISSA as int && v.1
            <= DECIMAL_MAX_SCALE as nat
    }
}

/// Layer 4 TCB projection extracting `(mantissa, scale)` as a Layer 1
/// [`ScaledDecimal`].
#[verifier::external_body]
#[inline]
const fn decimal_to_scaled(d: Decimal) -> (s: ScaledDecimal)
    ensures
        s.mantissa as int == spec_decimal_mantissa(d),
        s.scale as nat == spec_decimal_scale(d),
        DECIMAL_MIN_MANTISSA <= s.mantissa && s.mantissa <= DECIMAL_MAX_MANTISSA,
        s.scale <= DECIMAL_MAX_SCALE,
{
    decimal_to_scaled_impl(d)
}

/// Proves that `algebra::schema::spec_pow10` and `primitive::pure_engines::spec_pow10`
/// compute the exact same mathematical power of 10 for every `n`.
#[cfg(verus_only)]
proof fn lemma_pow10_agree(n: nat)
    ensures
        schema_pow10(n) == engine_pow10(n),
    decreases n,
{
    if n > 0 {
        lemma_pow10_agree((n - 1) as nat);
    }
}

// ─── Structured Error Type (`DecimalError` + injective `SpecDecimalError`) ───
/// Mathematical specification model of [`DecimalError`], carrying `(int, nat)`
/// decimal models and `nat` scale/precision counts (`VS-CORE-05`, `ARC-L4-02`).
pub enum SpecDecimalError {
    /// Value was not strictly positive (`value <= 0`).
    NotPositive {
        /// Model `(mantissa, scale)` of the offending value.
        value: (int, nat),
    },
    /// Value's scale did not equal the required scale.
    ScaleMismatch {
        /// Required scale (`0..=28`).
        expected: nat,
        /// Observed scale (`0..=28`).
        actual: nat,
    },
    /// Value's significant-digit count exceeded the precision limit.
    PrecisionExceeded {
        /// Maximum admissible significant-digit count (`0..=29`).
        limit: nat,
        /// Observed significant-digit count.
        actual: nat,
    },
    /// Value fell outside the admissible closed range.
    OutOfRange {
        /// Model `(mantissa, scale)` of the offending value.
        value: (int, nat),
    },
}

/// Flat domain error for decimal rules (`VS-CORE-05`, `VS-PRIM-02`, `ARC-L4-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum DecimalError {
    /// Value was not strictly positive (`value <= 0`). Returned by
    /// [`DecimalPositive`].
    NotPositive {
        /// Offending value.
        value: Decimal,
    },
    /// Value's decimal scale (digits after the point) did not match the rule's
    /// required scale. Returned by [`DecimalScale`].
    ScaleMismatch {
        /// Required scale (`0..=28`).
        expected: u8,
        /// Scale that the value actually has.
        actual: u32,
    },
    /// Value's significant-digit count exceeded the rule's precision limit.
    /// Returned by [`DecimalPrecision`].
    PrecisionExceeded {
        /// Maximum admissible significant-digit count (`0..=29`).
        limit: u8,
        /// Significant-digit count of the offending value.
        actual: u32,
    },
    /// Value is outside the admissible closed range. Returned by
    /// [`DecimalInRange`].
    OutOfRange {
        /// Offending value.
        value: Decimal,
    },
}

impl Model for DecimalError {
    type M = SpecDecimalError;

    open spec fn model(&self) -> SpecDecimalError {
        match *self {
            Self::NotPositive { value } => SpecDecimalError::NotPositive { value: value.model() },
            Self::ScaleMismatch { expected, actual } => SpecDecimalError::ScaleMismatch {
                expected: expected as nat,
                actual: actual as nat,
            },
            Self::PrecisionExceeded { limit, actual } => SpecDecimalError::PrecisionExceeded {
                limit: limit as nat,
                actual: actual as nat,
            },
            Self::OutOfRange { value } => SpecDecimalError::OutOfRange { value: value.model() },
        }
    }
}

impl StableModel for DecimalError {

}

impl VerifiedClone for DecimalError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        match *self {
            Self::NotPositive { value } => Self::NotPositive { value: value.verified_clone() },
            Self::ScaleMismatch { expected, actual } => Self::ScaleMismatch { expected, actual },
            Self::PrecisionExceeded { limit, actual } => Self::PrecisionExceeded { limit, actual },
            Self::OutOfRange { value } => Self::OutOfRange { value: value.verified_clone() },
        }
    }
}

// ─── Significant-digit helper delegating to Layer 1 `mantissa_digits` ────────
/// Specification of stored significant-digit count (`0` has `0` significant
/// digits so [`DecimalPrecision<P>`] admits zero for every `P`).
pub open spec fn spec_significant_digits(mantissa: int) -> nat {
    if mantissa == 0 {
        0
    } else {
        spec_mantissa_digits(mantissa)
    }
}

/// Count significant digits in a signed unscaled mantissa, delegating non-zero
/// values to Layer 1's verified [`mantissa_digits`].
///
/// Treats `0` as `0` significant digits so [`DecimalPrecision<P>`] admits
/// `Decimal::ZERO` for every `P` (including `P = 0`).
#[expect(
    clippy::as_conversions,
    reason = "u8 -> u32 widening is lossless and required inside const fn"
)]
#[inline]
#[must_use]
pub const fn significant_digits(mantissa: i128) -> (digits: u32)
    ensures
        digits as nat == spec_significant_digits(mantissa as int),
        digits <= 39,
{
    if mantissa == 0 {
        0
    } else {
        mantissa_digits(mantissa) as u32
    }
}

// ─── Sealed Compile-Time Gates ───────────────────────────────────────────────
/// Sealed compile-time gate enforcing `S <= 28` for [`DecimalScale<S>`].
pub struct DecimalScaleGate<const S: u8>;

impl<const S: u8> GateSealed for DecimalScaleGate<S> {

}

impl<const S: u8> Gate for DecimalScaleGate<S> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        S <= DECIMAL_MAX_SCALE_U8,
        "DecimalScale<S>: S must be in 0..=28 (rust_decimal MAX_SCALE)"
    );

    open spec fn gate_wf() -> bool {
        S <= DECIMAL_MAX_SCALE_U8
    }
}

/// Sealed compile-time gate enforcing `P <= 29` for [`DecimalPrecision<P>`].
pub struct DecimalPrecisionGate<const P: u8>;

impl<const P: u8> GateSealed for DecimalPrecisionGate<P> {

}

impl<const P: u8> Gate for DecimalPrecisionGate<P> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        P <= DECIMAL_MAX_PRECISION,
        "DecimalPrecision<P>: P must be in 0..=29 (rust_decimal 96-bit precision limit)"
    );

    open spec fn gate_wf() -> bool {
        P <= DECIMAL_MAX_PRECISION
    }
}

/// Sealed compile-time gate enforcing `SCALE <= 28`, `MIN_REPR <= MAX_REPR`,
/// and 96-bit mantissa bounds for [`DecimalInRange<MIN_REPR, MAX_REPR, SCALE>`].
pub struct DecimalInRangeGate<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>;

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> GateSealed for DecimalInRangeGate<
    MIN_REPR,
    MAX_REPR,
    SCALE,
> {

}

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> Gate for DecimalInRangeGate<
    MIN_REPR,
    MAX_REPR,
    SCALE,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            SCALE <= DECIMAL_MAX_SCALE_U8,
            "DecimalInRange<MIN_REPR, MAX_REPR, SCALE>: SCALE must be in 0..=28 (rust_decimal MAX_SCALE)"
        );
        assert!(
            MIN_REPR <= MAX_REPR,
            "DecimalInRange<MIN_REPR, MAX_REPR, SCALE>: MIN_REPR must be <= MAX_REPR"
        );
        assert!(
            MIN_REPR >= DECIMAL_MIN_MANTISSA,
            "DecimalInRange<MIN_REPR, MAX_REPR, SCALE>: MIN_REPR below rust_decimal mantissa range"
        );
        assert!(
            MAX_REPR <= DECIMAL_MAX_MANTISSA,
            "DecimalInRange<MIN_REPR, MAX_REPR, SCALE>: MAX_REPR above rust_decimal mantissa range"
        );
    };

    open spec fn gate_wf() -> bool {
        SCALE <= DECIMAL_MAX_SCALE_U8 && MIN_REPR <= MAX_REPR && MIN_REPR >= DECIMAL_MIN_MANTISSA
            && MAX_REPR <= DECIMAL_MAX_MANTISSA
    }
}

// ─── Rule 1: DecimalPositive ─────────────────────────────────────────────────
/// Reject non-positive decimals; admit only `value > 0` (`VS-PRIM-02`, `ARC-L4-02`).
///
/// Both `Decimal::ZERO` (`0`) and negative zero (`-0.00`) are rejected.
/// Delegates sign classification to Layer 1 [`ScaledDecimal::is_positive`].
///
/// # Examples
///
/// ```
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalError, DecimalPositive, Refined};
///
/// // Admit: 1.23 is strictly positive.
/// let ok: Refined<Decimal, DecimalPositive> =
///     Refined::try_new(Decimal::new(123, 2)).unwrap();
/// assert_eq!(*ok.as_inner(), Decimal::new(123, 2));
///
/// // Reject: zero is not strictly positive.
/// let err = Refined::<Decimal, DecimalPositive>::try_new(Decimal::ZERO).unwrap_err();
/// assert_eq!(err, DecimalError::NotPositive { value: Decimal::ZERO });
/// ```
pub struct DecimalPositive;

impl SpecRule<Decimal> for DecimalPositive {
    type Error = DecimalError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: (int, nat)) -> bool {
        spec_decimal_lt((0, 0), raw)
    }

    open spec fn spec_canon(raw: (int, nat)) -> (int, nat) {
        raw
    }

    open spec fn spec_carried(val: (int, nat)) -> bool {
        spec_decimal_lt((0, 0), val)
    }

    open spec fn spec_error(raw: (int, nat)) -> SpecDecimalError {
        SpecDecimalError::NotPositive { value: raw }
    }

    proof fn lemma_canon_carried(_raw: (int, nat)) {
    }

    proof fn lemma_carried_admits(_val: (int, nat)) {
    }

    proof fn lemma_carried_idempotent(_val: (int, nat)) {
    }
}

impl Rule<Decimal> for DecimalPositive {
    #[inline]
    fn refine(raw: Decimal) -> (res: Result<Decimal, DecimalError>) {
        let scaled = decimal_to_scaled(raw);
        if scaled.is_positive() {
            Ok(raw)
        } else {
            Err(DecimalError::NotPositive { value: raw })
        }
    }
}

impl PureSealed<Decimal> for DecimalPositive {

}

impl PureFilter<Decimal> for DecimalPositive {
    proof fn lemma_pure_filter(_x: (int, nat)) {
    }
}

impl SchemaRule<Decimal> for DecimalPositive {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Decimal(
                SpecDecimalInterval {
                    lo: Some(spec_reduce_decimal_bound(1, DECIMAL_MAX_SCALE_U8)),
                    hi: None,
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        unwrap_proved_some(
            Schema::try_decimal_interval_scaled(DECIMAL_MAX_SCALE_U8, Some(1), None).ok(),
        )
    }

    proof fn lemma_schema_exact(v: (int, nat)) {
        lemma_reduce_decimal_bound_props(1, DECIMAL_MAX_SCALE_U8);
        lemma_pow10_agree(v.1);
        lemma_pow10_agree(DECIMAL_MAX_SCALE_U8 as nat);
        lemma_pow10_pos(v.1);
        lemma_pow10_pos(DECIMAL_MAX_SCALE_U8 as nat);
        lemma_pow10_mono(v.1, DECIMAL_MAX_SCALE_U8 as nat);
        assert(engine_pow10(0) == 1) by (compute_only);
        let pv = engine_pow10(v.1);
        let p28 = engine_pow10(DECIMAL_MAX_SCALE_U8 as nat);
        assert((1 * pv <= v.0 * p28) <==> (0 * pv < v.0 * 1)) by (nonlinear_arith)
            requires
                1 <= pv,
                pv <= p28,
        ;
    }
}

// ─── Rule 2: DecimalScale<S> ─────────────────────────────────────────────────
/// Require a decimal's stored fractional scale to equal `S` exactly
/// (`VS-PRIM-02`, `ARC-L4-02`).
///
/// Pure validation: callers rescale inputs explicitly before construction.
/// `S` must lie in `0..=28` (enforced at compile time by [`DecimalScaleGate`]).
///
/// # Examples
///
/// ```
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalError, DecimalScale, Refined};
///
/// // Admit: `9.99` has scale exactly 2.
/// let ok: Refined<Decimal, DecimalScale<2>> =
///     Refined::try_new(Decimal::new(999, 2)).unwrap();
/// assert_eq!(ok.as_inner().scale(), 2);
///
/// // Reject: scale 0 is not scale 2.
/// let err = Refined::<Decimal, DecimalScale<2>>::try_new(Decimal::new(10, 0)).unwrap_err();
/// assert_eq!(err, DecimalError::ScaleMismatch { expected: 2, actual: 0 });
/// ```
///
/// Scales above `28` fail at compile time:
///
/// ```compile_fail
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalScale, Refined};
///
/// let _ = Refined::<Decimal, DecimalScale<29>>::try_new(Decimal::ZERO);
/// ```
pub struct DecimalScale<const S: u8>;

impl<const S: u8> SpecRule<Decimal> for DecimalScale<S> {
    type Error = DecimalError;

    open spec fn rule_wf() -> bool {
        S <= DECIMAL_MAX_SCALE_U8
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: (int, nat)) -> bool {
        raw.1 == S as nat
    }

    open spec fn spec_canon(raw: (int, nat)) -> (int, nat) {
        raw
    }

    open spec fn spec_carried(val: (int, nat)) -> bool {
        val.1 == S as nat
    }

    open spec fn spec_error(raw: (int, nat)) -> SpecDecimalError {
        SpecDecimalError::ScaleMismatch { expected: S as nat, actual: raw.1 }
    }

    proof fn lemma_canon_carried(_raw: (int, nat)) {
    }

    proof fn lemma_carried_admits(_val: (int, nat)) {
    }

    proof fn lemma_carried_idempotent(_val: (int, nat)) {
    }
}

impl<const S: u8> Rule<Decimal> for DecimalScale<S> {
    #[expect(
        clippy::as_conversions,
        clippy::cast_lossless,
        reason = "u8 -> u32 widening is lossless and Verus-friendly"
    )]
    #[inline]
    fn refine(raw: Decimal) -> (res: Result<Decimal, DecimalError>) {
        force_gate::<DecimalScaleGate<S>>();
        let scaled = decimal_to_scaled(raw);
        if scaled.scale == S as u32 {
            Ok(raw)
        } else {
            Err(DecimalError::ScaleMismatch { expected: S, actual: scaled.scale })
        }
    }
}

impl<const S: u8> PureSealed<Decimal> for DecimalScale<S> {

}

impl<const S: u8> PureFilter<Decimal> for DecimalScale<S> {
    proof fn lemma_pure_filter(_x: (int, nat)) {
    }
}

// ─── Rule 3: DecimalPrecision<P> ─────────────────────────────────────────────
/// Require a decimal's stored significant-digit count to be at most `P`
/// (`VS-PRIM-02`, `ARC-L4-02`).
///
/// Counts significant digits in the stored unscaled mantissa via Layer 1
/// [`mantissa_digits`] (`Decimal::ZERO` is treated as `0` significant digits,
/// so `DecimalPrecision<P>` admits zero for every `P` in `0..=29`).
///
/// `P` must lie in `0..=29` (the maximum decimal digits representable by a
/// 96-bit `rust_decimal` mantissa), enforced at compile time by
/// [`DecimalPrecisionGate`].
///
/// # Examples
///
/// ```
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalError, DecimalPrecision, Refined};
///
/// // Admit: 12345 has 5 significant digits, within the limit.
/// let ok: Refined<Decimal, DecimalPrecision<5>> =
///     Refined::try_new(Decimal::new(12_345, 0)).unwrap();
/// assert_eq!(*ok.as_inner(), Decimal::new(12_345, 0));
///
/// // Reject: 123456 exceeds the limit of 5.
/// let err = Refined::<Decimal, DecimalPrecision<5>>::try_new(Decimal::new(123_456, 0))
///     .unwrap_err();
/// assert_eq!(err, DecimalError::PrecisionExceeded { limit: 5, actual: 6 });
/// ```
///
/// Precision limits above `29` fail at compile time:
///
/// ```compile_fail
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalPrecision, Refined};
///
/// let _ = Refined::<Decimal, DecimalPrecision<30>>::try_new(Decimal::ZERO);
/// ```
pub struct DecimalPrecision<const P: u8>;

impl<const P: u8> SpecRule<Decimal> for DecimalPrecision<P> {
    type Error = DecimalError;

    open spec fn rule_wf() -> bool {
        P <= DECIMAL_MAX_PRECISION
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: (int, nat)) -> bool {
        spec_significant_digits(raw.0) <= P as nat
    }

    open spec fn spec_canon(raw: (int, nat)) -> (int, nat) {
        raw
    }

    open spec fn spec_carried(val: (int, nat)) -> bool {
        spec_significant_digits(val.0) <= P as nat
    }

    open spec fn spec_error(raw: (int, nat)) -> SpecDecimalError {
        SpecDecimalError::PrecisionExceeded {
            limit: P as nat,
            actual: spec_significant_digits(raw.0),
        }
    }

    proof fn lemma_canon_carried(_raw: (int, nat)) {
    }

    proof fn lemma_carried_admits(_val: (int, nat)) {
    }

    proof fn lemma_carried_idempotent(_val: (int, nat)) {
    }
}

impl<const P: u8> Rule<Decimal> for DecimalPrecision<P> {
    #[expect(
        clippy::as_conversions,
        clippy::cast_lossless,
        reason = "u8 -> u32 widening is lossless and Verus-friendly"
    )]
    #[inline]
    fn refine(raw: Decimal) -> (res: Result<Decimal, DecimalError>) {
        force_gate::<DecimalPrecisionGate<P>>();
        let scaled = decimal_to_scaled(raw);
        let actual = significant_digits(scaled.mantissa);
        if actual <= P as u32 {
            Ok(raw)
        } else {
            Err(DecimalError::PrecisionExceeded { limit: P, actual })
        }
    }
}

impl<const P: u8> PureSealed<Decimal> for DecimalPrecision<P> {

}

impl<const P: u8> PureFilter<Decimal> for DecimalPrecision<P> {
    proof fn lemma_pure_filter(_x: (int, nat)) {
    }
}

// ─── Rule 4: DecimalInRange<MIN_REPR, MAX_REPR, SCALE> ───────────────────────
/// Closed decimal range `[MIN_REPR / 10^SCALE, MAX_REPR / 10^SCALE]` encoded
/// as scaled `i128` mantissas (`VS-PRIM-02`, `ARC-L4-02`, `ARC-L3-03`).
///
/// Prefer [`crate::decimal!`] (with the `literals` feature) to derive these
/// parameters at compile time without hand-computing scaled mantissas.
///
/// Delegates exact overflow-free cross-scale rational comparison to Layer 1
/// [`DecimalRangeBound`]. Compile-time [`DecimalInRangeGate`] rejects scales
/// above `28`, inverted bounds (`MIN_REPR > MAX_REPR`), and mantissas outside
/// `rust_decimal`'s 96-bit representable range.
///
/// # Examples
///
/// ```
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalError, DecimalInRange, Refined};
///
/// type Pct = DecimalInRange<0, 10_000, 2>;
///
/// // Admit: 50.00 is within 0.00..=100.00 (cross-scale `50` also matches).
/// let ok: Refined<Decimal, Pct> = Refined::try_new(Decimal::new(5_000, 2)).unwrap();
/// assert_eq!(*ok.as_inner(), Decimal::new(50, 0));
///
/// // Reject: 150.00 exceeds the upper bound.
/// let bad = Decimal::new(15_000, 2);
/// assert_eq!(
///     Refined::<Decimal, Pct>::try_new(bad),
///     Err(DecimalError::OutOfRange { value: bad }),
/// );
/// ```
///
/// Inverted bounds fail at compile time:
///
/// ```compile_fail
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalInRange, Refined};
///
/// let _ = Refined::<Decimal, DecimalInRange<100, 50, 2>>::try_new(Decimal::ZERO);
/// ```
///
/// Scales above `28` fail at compile time:
///
/// ```compile_fail
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalInRange, Refined};
///
/// let _ = Refined::<Decimal, DecimalInRange<0, 100, 29>>::try_new(Decimal::ZERO);
/// ```
///
/// Mantissas outside `rust_decimal`'s 96-bit limit fail at compile time:
///
/// ```compile_fail
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalInRange, Refined};
///
/// let _ = Refined::<
///     Decimal,
///     DecimalInRange<0, 79_228_162_514_264_337_593_543_950_336, 0>,
/// >::try_new(Decimal::ZERO);
/// ```
///
/// Lower mantissas below `Decimal::MIN.mantissa()` also fail at compile time:
///
/// ```compile_fail
/// use rust_decimal::Decimal;
/// use vs_core::{DecimalInRange, Refined};
///
/// let _ = Refined::<
///     Decimal,
///     DecimalInRange<-79_228_162_514_264_337_593_543_950_336, 0, 0>,
/// >::try_new(Decimal::ZERO);
/// ```
pub struct DecimalInRange<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>;

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> SpecRule<
    Decimal,
> for DecimalInRange<MIN_REPR, MAX_REPR, SCALE> {
    type Error = DecimalError;

    open spec fn rule_wf() -> bool {
        SCALE <= DECIMAL_MAX_SCALE_U8 && MIN_REPR <= MAX_REPR && MIN_REPR >= DECIMAL_MIN_MANTISSA
            && MAX_REPR <= DECIMAL_MAX_MANTISSA
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: (int, nat)) -> bool {
        !spec_decimal_lt(raw, (MIN_REPR as int, SCALE as nat)) && !spec_decimal_lt(
            (MAX_REPR as int, SCALE as nat),
            raw,
        )
    }

    open spec fn spec_canon(raw: (int, nat)) -> (int, nat) {
        raw
    }

    open spec fn spec_carried(val: (int, nat)) -> bool {
        !spec_decimal_lt(val, (MIN_REPR as int, SCALE as nat)) && !spec_decimal_lt(
            (MAX_REPR as int, SCALE as nat),
            val,
        )
    }

    open spec fn spec_error(raw: (int, nat)) -> SpecDecimalError {
        SpecDecimalError::OutOfRange { value: raw }
    }

    proof fn lemma_canon_carried(_raw: (int, nat)) {
    }

    proof fn lemma_carried_admits(_val: (int, nat)) {
    }

    proof fn lemma_carried_idempotent(_val: (int, nat)) {
    }
}

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> Rule<Decimal> for DecimalInRange<
    MIN_REPR,
    MAX_REPR,
    SCALE,
> {
    #[expect(
        clippy::as_conversions,
        clippy::cast_lossless,
        reason = "u8 -> u32 widening is lossless and Verus-friendly"
    )]
    #[inline]
    fn refine(raw: Decimal) -> (res: Result<Decimal, DecimalError>) {
        force_gate::<DecimalInRangeGate<MIN_REPR, MAX_REPR, SCALE>>();
        let scaled = decimal_to_scaled(raw);
        let bound = unwrap_proved_some(
            DecimalRangeBound::try_new_same_scale(MIN_REPR, MAX_REPR, SCALE as u32).ok(),
        );
        if bound.contains(scaled) {
            Ok(raw)
        } else {
            Err(DecimalError::OutOfRange { value: raw })
        }
    }
}

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> PureSealed<
    Decimal,
> for DecimalInRange<MIN_REPR, MAX_REPR, SCALE> {

}

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> PureFilter<
    Decimal,
> for DecimalInRange<MIN_REPR, MAX_REPR, SCALE> {
    proof fn lemma_pure_filter(_x: (int, nat)) {
    }
}

impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8> SchemaRule<
    Decimal,
> for DecimalInRange<MIN_REPR, MAX_REPR, SCALE> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Decimal(
                SpecDecimalInterval {
                    lo: Some(spec_reduce_decimal_bound(MIN_REPR as int, SCALE)),
                    hi: Some(spec_reduce_decimal_bound(MAX_REPR as int, SCALE)),
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DecimalInRangeGate<MIN_REPR, MAX_REPR, SCALE>>();
        unwrap_proved_some(
            Schema::try_decimal_interval_scaled(SCALE, Some(MIN_REPR), Some(MAX_REPR)).ok(),
        )
    }

    proof fn lemma_schema_exact(v: (int, nat)) {
        lemma_reduce_decimal_bound_props(MIN_REPR as int, SCALE);
        lemma_reduce_decimal_bound_props(MAX_REPR as int, SCALE);
        lemma_pow10_agree(SCALE as nat);
        lemma_pow10_agree(v.1);
    }
}

} // verus!

// ─── Outside-Verus Layer 4 TCB helpers, formatting, codecs, and proptest ────

const _: () = {
    assert!(
        DECIMAL_MAX_SCALE == Decimal::MAX_SCALE,
        "DECIMAL_MAX_SCALE must match rust_decimal::Decimal::MAX_SCALE"
    );
    assert!(
        DECIMAL_MAX_MANTISSA == Decimal::MAX.mantissa(),
        "DECIMAL_MAX_MANTISSA must match rust_decimal::Decimal::MAX.mantissa()"
    );
    assert!(
        DECIMAL_MIN_MANTISSA == Decimal::MIN.mantissa(),
        "DECIMAL_MIN_MANTISSA must match rust_decimal::Decimal::MIN.mantissa()"
    );
};

#[inline]
const fn decimal_to_scaled_impl(d: Decimal) -> ScaledDecimal {
    ScaledDecimal::new(d.mantissa(), d.scale())
}

#[inline]
const fn decimal_clone_impl(d: &Decimal) -> Decimal {
    *d
}

impl Display for DecimalError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NotPositive { value } => {
                write!(f, "value {value} is not strictly positive")
            }
            Self::ScaleMismatch { expected, actual } => {
                write!(
                    f,
                    "value scale {actual} does not equal required scale {expected}"
                )
            }
            Self::PrecisionExceeded { limit, actual } => {
                write!(f, "value has {actual} significant digits; limit is {limit}")
            }
            Self::OutOfRange { value } => {
                write!(f, "value {value} out of admissible range")
            }
        }
    }
}

impl Error for DecimalError {}

// ─── Serde `DeserializeRule` (Layer 4 TCB, `VS-CORE-06`) ─────────────────────

#[cfg(feature = "decimal-serde")]
impl<'de> crate::boundary::serde::DeserializeRule<'de, Decimal> for DecimalPositive {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Decimal, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        crate::boundary::serde::parse_then_refine(deserializer)
    }
}

#[cfg(feature = "decimal-serde")]
impl<'de, const S: u8> crate::boundary::serde::DeserializeRule<'de, Decimal> for DecimalScale<S> {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Decimal, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        crate::boundary::serde::parse_then_refine(deserializer)
    }
}

#[cfg(feature = "decimal-serde")]
impl<'de, const P: u8> crate::boundary::serde::DeserializeRule<'de, Decimal>
    for DecimalPrecision<P>
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Decimal, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        crate::boundary::serde::parse_then_refine(deserializer)
    }
}

#[cfg(feature = "decimal-serde")]
impl<'de, const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>
    crate::boundary::serde::DeserializeRule<'de, Decimal>
    for DecimalInRange<MIN_REPR, MAX_REPR, SCALE>
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Decimal, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        crate::boundary::serde::parse_then_refine(deserializer)
    }
}

// ─── Proptest `ArbitraryRule` (Layer 4 TCB, `VS-SCH-02`) ─────────────────────

#[cfg(feature = "proptest")]
fn precision_max_mantissa(p: u8) -> i128 {
    if p == 0 {
        0
    } else if p >= DECIMAL_MAX_PRECISION {
        DECIMAL_MAX_MANTISSA
    } else {
        10_i128
            .pow(u32::from(p))
            .checked_sub(1)
            .expect("10^p >= 10 for p in 1..=28")
    }
}

#[cfg(feature = "proptest")]
fn decimal_mantissa_range_strategy(
    lo: i128,
    hi: i128,
    scale: u32,
) -> proptest::strategy::BoxedStrategy<Decimal> {
    use proptest::prop_oneof;
    use proptest::strategy::{Just, Strategy as _};

    prop_oneof![
        1 => Just(Decimal::from_i128_with_scale(lo, scale)),
        1 => Just(Decimal::from_i128_with_scale(hi, scale)),
        8 => (lo..=hi).prop_map(move |m| Decimal::from_i128_with_scale(m, scale)),
    ]
    .boxed()
}

#[cfg(feature = "proptest")]
fn ceil_bound_at_scale(
    bound: Option<crate::algebra::schema::DecimalBound>,
    target_scale: u8,
) -> i128 {
    let Some(b) = bound else {
        return DECIMAL_MIN_MANTISSA;
    };
    let m = b.mantissa();
    let s = b.scale();
    let val = target_scale.checked_sub(s).map_or_else(
        || {
            let diff = s.wrapping_sub(target_scale);
            if diff > 38 {
                i128::from(m.is_positive())
            } else {
                let p = 10_i128.pow(u32::from(diff));
                m.div_euclid(p)
                    .wrapping_add(i128::from(m.rem_euclid(p) != 0))
            }
        },
        |diff| {
            // Callers pass `target_scale <= max(lo.scale, hi.scale)` for a valid
            // `lo <= hi` interval; when `s < target_scale <= hi.scale` and `m >= 0`,
            // `m * 10^(target_scale - s) <= hi.mantissa <= i128::MAX` cannot
            // overflow, so `None` here is strictly negative below `DECIMAL_MIN_MANTISSA`.
            m.checked_mul(10_i128.pow(u32::from(diff)))
                .unwrap_or(DECIMAL_MIN_MANTISSA)
        },
    );
    val.max(DECIMAL_MIN_MANTISSA)
}

#[cfg(feature = "proptest")]
fn floor_bound_at_scale(
    bound: Option<crate::algebra::schema::DecimalBound>,
    target_scale: u8,
) -> i128 {
    let Some(b) = bound else {
        return DECIMAL_MAX_MANTISSA;
    };
    let m = b.mantissa();
    let s = b.scale();
    let val = target_scale.checked_sub(s).map_or_else(
        || {
            let diff = s.wrapping_sub(target_scale);
            if diff > 38 {
                if m.is_negative() { -1 } else { 0 }
            } else {
                m.div_euclid(10_i128.pow(u32::from(diff)))
            }
        },
        |diff| {
            // Symmetrically, for `lo <= hi` and `s < target_scale <= lo.scale`,
            // `m <= 0` cannot overflow, so `None` is strictly above `DECIMAL_MAX_MANTISSA`.
            m.checked_mul(10_i128.pow(u32::from(diff)))
                .unwrap_or(DECIMAL_MAX_MANTISSA)
        },
    );
    val.min(DECIMAL_MAX_MANTISSA)
}

#[cfg(feature = "proptest")]
fn strategy_from_fused_decimal_schema(
    schema: &Schema,
) -> Option<proptest::strategy::BoxedStrategy<Decimal>> {
    use crate::algebra::schema::{DecimalBound, ScalarInterval, SchemaView};

    let SchemaView::Interval(ScalarInterval::Decimal(iv)) = schema.view() else {
        return None;
    };
    let lo_scale = iv.lo().map_or(0, DecimalBound::scale);
    let hi_scale = iv.hi().map_or(0, DecimalBound::scale);
    let start_scale = lo_scale.max(hi_scale).min(DECIMAL_MAX_SCALE_U8);
    for scale in (0..=start_scale).rev() {
        let lo = ceil_bound_at_scale(iv.lo(), scale);
        let hi = floor_bound_at_scale(iv.hi(), scale);
        if lo <= hi {
            return Some(decimal_mantissa_range_strategy(lo, hi, u32::from(scale)));
        }
    }
    None
}

#[cfg(feature = "proptest")]
impl crate::boundary::proptest::ArbitraryRule<Decimal> for DecimalPositive {
    type Strategy = proptest::strategy::BoxedStrategy<Decimal>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::prop_oneof;
        use proptest::strategy::{Just, Strategy as _};

        prop_oneof![
            1 => Just(Decimal::from_i128_with_scale(1, DECIMAL_MAX_SCALE)),
            1 => Just(Decimal::ONE),
            1 => Just(Decimal::MAX),
            7 => (1_i128..=DECIMAL_MAX_MANTISSA, 0_u32..=DECIMAL_MAX_SCALE)
                .prop_map(|(m, s)| Decimal::from_i128_with_scale(m, s)),
        ]
        .boxed()
    }

    #[inline]
    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    #[inline]
    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: crate::algebra::size_profile::SizeProfile,
    ) -> Option<proptest::strategy::BoxedStrategy<Decimal>> {
        strategy_from_fused_decimal_schema(schema)
    }
}

#[cfg(feature = "proptest")]
impl<const S: u8> crate::boundary::proptest::ArbitraryRule<Decimal> for DecimalScale<S> {
    type Strategy = proptest::strategy::BoxedStrategy<Decimal>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        force_gate::<DecimalScaleGate<S>>();
        decimal_mantissa_range_strategy(DECIMAL_MIN_MANTISSA, DECIMAL_MAX_MANTISSA, u32::from(S))
    }
}

#[cfg(feature = "proptest")]
impl<const P: u8> crate::boundary::proptest::ArbitraryRule<Decimal> for DecimalPrecision<P> {
    type Strategy = proptest::strategy::BoxedStrategy<Decimal>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;

        force_gate::<DecimalPrecisionGate<P>>();
        let max_mantissa = precision_max_mantissa(P);
        let min_mantissa = max_mantissa
            .checked_neg()
            .expect("max_mantissa <= DECIMAL_MAX_MANTISSA < i128::MAX");
        (min_mantissa..=max_mantissa, 0_u32..=DECIMAL_MAX_SCALE)
            .prop_map(|(m, s)| Decimal::from_i128_with_scale(m, s))
            .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>
    crate::boundary::proptest::ArbitraryRule<Decimal>
    for DecimalInRange<MIN_REPR, MAX_REPR, SCALE>
{
    type Strategy = proptest::strategy::BoxedStrategy<Decimal>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        force_gate::<DecimalInRangeGate<MIN_REPR, MAX_REPR, SCALE>>();
        decimal_mantissa_range_strategy(MIN_REPR, MAX_REPR, u32::from(SCALE))
    }

    #[inline]
    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    #[inline]
    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: crate::algebra::size_profile::SizeProfile,
    ) -> Option<proptest::strategy::BoxedStrategy<Decimal>> {
        strategy_from_fused_decimal_schema(schema)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        DECIMAL_MAX_MANTISSA, DECIMAL_MAX_PRECISION, DECIMAL_MAX_SCALE, DECIMAL_MAX_SCALE_U8,
        DECIMAL_MIN_MANTISSA, DecimalError, DecimalInRange, DecimalPositive, DecimalPrecision,
        DecimalScale, significant_digits,
    };
    use crate::admitted_set;
    use crate::algebra::schema::{IntScalarKind, Schema, SchemaRule};
    use crate::composition::{And, Or};
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule as _, VerifiedClone as _};
    use alloc::string::ToString as _;
    use rust_decimal::Decimal;

    // ─── DecimalPositive ─────────────────────────────────────────────────────

    #[test]
    fn decimal_positive_admits_strictly_positive_and_extremes() {
        let normal: Refined<Decimal, DecimalPositive> =
            Refined::try_new(Decimal::new(123, 2)).expect("1.23 is positive");
        assert_eq!(*normal.as_inner(), Decimal::new(123, 2));

        let smallest = Decimal::from_i128_with_scale(1, DECIMAL_MAX_SCALE);
        assert_eq!(
            *Refined::<Decimal, DecimalPositive>::try_new(smallest)
                .expect("1e-28 is positive")
                .as_inner(),
            smallest,
        );

        let max = Refined::<Decimal, DecimalPositive>::try_new(Decimal::MAX)
            .expect("Decimal::MAX is positive");
        assert_eq!(*max.as_inner(), Decimal::MAX);
    }

    #[test]
    fn decimal_positive_rejects_zero_negative_zero_and_negative() {
        assert_eq!(
            Refined::<Decimal, DecimalPositive>::try_new(Decimal::ZERO),
            Err(DecimalError::NotPositive {
                value: Decimal::ZERO,
            }),
        );

        let neg_zero = Decimal::from_parts(0, 0, 0, true, 2);
        assert!(neg_zero.is_zero());
        assert_eq!(
            Refined::<Decimal, DecimalPositive>::try_new(neg_zero),
            Err(DecimalError::NotPositive { value: neg_zero }),
        );

        let neg = Decimal::new(-1, 28);
        assert_eq!(
            Refined::<Decimal, DecimalPositive>::try_new(neg),
            Err(DecimalError::NotPositive { value: neg }),
        );

        assert_eq!(
            Refined::<Decimal, DecimalPositive>::try_new(Decimal::MIN),
            Err(DecimalError::NotPositive {
                value: Decimal::MIN,
            }),
        );
    }

    // ─── DecimalScale ────────────────────────────────────────────────────────

    #[test]
    fn decimal_scale_admits_exact_and_rejects_smaller_or_larger() {
        let s0: Refined<Decimal, DecimalScale<0>> =
            Refined::try_new(Decimal::new(42, 0)).expect("scale 0");
        assert_eq!(s0.as_inner().scale(), 0);

        let s2: Refined<Decimal, DecimalScale<2>> =
            Refined::try_new(Decimal::new(999, 2)).expect("scale 2");
        assert_eq!(s2.as_inner().scale(), 2);

        let s28: Refined<Decimal, DecimalScale<28>> =
            Refined::try_new(Decimal::from_i128_with_scale(1, 28)).expect("scale 28");
        assert_eq!(s28.as_inner().scale(), 28);

        assert_eq!(
            Refined::<Decimal, DecimalScale<2>>::try_new(Decimal::new(10, 0)),
            Err(DecimalError::ScaleMismatch {
                expected: 2,
                actual: 0,
            }),
        );
        assert_eq!(
            Refined::<Decimal, DecimalScale<2>>::try_new(Decimal::new(1234, 3)),
            Err(DecimalError::ScaleMismatch {
                expected: 2,
                actual: 3,
            }),
        );
    }

    // ─── DecimalPrecision ────────────────────────────────────────────────────

    #[test]
    fn significant_digits_matches_mantissa_boundaries() {
        assert_eq!(significant_digits(0), 0);
        assert_eq!(significant_digits(1), 1);
        assert_eq!(significant_digits(-1), 1);
        assert_eq!(significant_digits(9), 1);
        assert_eq!(significant_digits(10), 2);
        assert_eq!(significant_digits(99_999), 5);
        assert_eq!(significant_digits(-99_999), 5);
        assert_eq!(significant_digits(DECIMAL_MAX_MANTISSA), 29);
        assert_eq!(significant_digits(DECIMAL_MIN_MANTISSA), 29);
    }

    #[test]
    fn decimal_precision_admits_zero_and_enforces_exact_digit_boundary() {
        let zero: Refined<Decimal, DecimalPrecision<0>> =
            Refined::try_new(Decimal::ZERO).expect("zero has 0 significant digits");
        assert_eq!(*zero.as_inner(), Decimal::ZERO);

        let neg_zero = Decimal::from_parts(0, 0, 0, true, 4);
        assert!(DecimalPrecision::<0>::accepts(neg_zero));
        assert_eq!(
            Refined::<Decimal, DecimalPrecision<0>>::try_new(Decimal::new(1, 4)),
            Err(DecimalError::PrecisionExceeded {
                limit: 0,
                actual: 1,
            }),
        );

        let ok5: Refined<Decimal, DecimalPrecision<5>> =
            Refined::try_new(Decimal::new(12_345, 2)).expect("5 digits admitted");
        assert_eq!(*ok5.as_inner(), Decimal::new(12_345, 2));

        // Leading fractional zeros do not add mantissa digits (`0.001` has mantissa `1`).
        assert!(DecimalPrecision::<1>::accepts(Decimal::new(1, 3)));
        // Trailing fractional zeros DO add mantissa digits (`1.00` has mantissa `100`).
        assert!(DecimalPrecision::<3>::accepts(Decimal::new(100, 2)));
        assert_eq!(
            Refined::<Decimal, DecimalPrecision<2>>::try_new(Decimal::new(100, 2)),
            Err(DecimalError::PrecisionExceeded {
                limit: 2,
                actual: 3,
            }),
        );

        assert_eq!(
            Refined::<Decimal, DecimalPrecision<5>>::try_new(Decimal::new(123_456, 0)),
            Err(DecimalError::PrecisionExceeded {
                limit: 5,
                actual: 6,
            }),
        );

        assert!(DecimalPrecision::<29>::accepts(Decimal::MAX));
        assert!(DecimalPrecision::<29>::accepts(Decimal::MIN));
    }

    // ─── DecimalInRange ──────────────────────────────────────────────────────

    #[test]
    fn decimal_in_range_admits_endpoints_cross_scale_and_rejects_outside() {
        type Pct = DecimalInRange<0, 10_000, 2>;
        type NegPct = DecimalInRange<-10_000, 0, 2>;
        type Full = DecimalInRange<DECIMAL_MIN_MANTISSA, DECIMAL_MAX_MANTISSA, 0>;

        assert!(Pct::accepts(Decimal::new(0, 2)));
        assert!(Pct::accepts(Decimal::ZERO));
        assert!(Pct::accepts(Decimal::from_parts(0, 0, 0, true, 5)));
        assert!(Pct::accepts(Decimal::new(5_000, 2)));
        assert!(Pct::accepts(Decimal::new(50, 0)));
        assert!(Pct::accepts(Decimal::new(50_000, 3)));
        assert!(Pct::accepts(Decimal::new(10_000, 2)));
        assert!(Pct::accepts(Decimal::new(100, 0)));

        let below = Decimal::new(-1, 28);
        assert_eq!(
            Refined::<Decimal, Pct>::try_new(below),
            Err(DecimalError::OutOfRange { value: below }),
        );

        let above = Decimal::from_i128_with_scale(10_000_000_000_000_000_000_000_000_001, 26);
        assert_eq!(
            Refined::<Decimal, Pct>::try_new(above),
            Err(DecimalError::OutOfRange { value: above }),
        );

        assert!(NegPct::accepts(Decimal::new(-5_000, 2)));
        assert!(!NegPct::accepts(Decimal::new(1, 28)));

        assert!(Full::accepts(Decimal::MIN));
        assert!(Full::accepts(Decimal::MAX));
        assert!(Full::accepts(Decimal::from_i128_with_scale(1, 28)));
    }

    // ─── Error formatting, VerifiedClone, and compositions ───────────────────

    #[test]
    fn decimal_error_display_source_and_verified_clone() {
        let e1 = DecimalError::NotPositive {
            value: Decimal::new(-1, 0),
        };
        let e2 = DecimalError::ScaleMismatch {
            expected: 2,
            actual: 3,
        };
        let e3 = DecimalError::PrecisionExceeded {
            limit: 5,
            actual: 6,
        };
        let e4 = DecimalError::OutOfRange {
            value: Decimal::new(1234, 2),
        };

        assert_eq!(e1.to_string(), "value -1 is not strictly positive");
        assert_eq!(
            e2.to_string(),
            "value scale 3 does not equal required scale 2",
        );
        assert_eq!(e3.to_string(), "value has 6 significant digits; limit is 5");
        assert_eq!(e4.to_string(), "value 12.34 out of admissible range");

        for err in [e1, e2, e3, e4] {
            let dyn_err: &dyn core::error::Error = &err;
            assert!(dyn_err.source().is_none());
            assert_eq!(err.verified_clone(), err);
        }

        let d = Decimal::new(4250, 2);
        let cloned = d.verified_clone();
        assert_eq!(cloned, d);
        assert_eq!(cloned.scale(), 2);
        assert_eq!(cloned.mantissa(), 4250);
    }

    #[test]
    fn compositions_and_copy_clone_work() {
        type Money = And<DecimalPositive, DecimalScale<2>>;
        type Either = Or<DecimalInRange<-100, -1, 0>, DecimalInRange<1, 100, 0>>;

        let price = Refined::<Decimal, Money>::try_new(Decimal::new(1999, 2)).expect("valid money");
        let copied = price;
        assert_eq!(copied, price);
        assert_eq!(*copied.as_inner(), Decimal::new(1999, 2));

        assert_eq!(
            Refined::<Decimal, Money>::try_new(Decimal::new(0, 2)),
            Err(DecimalError::NotPositive {
                value: Decimal::new(0, 2),
            }),
        );
        assert_eq!(
            Refined::<Decimal, Money>::try_new(Decimal::new(20, 0)),
            Err(DecimalError::ScaleMismatch {
                expected: 2,
                actual: 0,
            }),
        );

        assert!(Either::accepts(Decimal::new(-50, 0)));
        assert!(Either::accepts(Decimal::new(50, 0)));
        assert!(!Either::accepts(Decimal::ZERO));
    }

    // ─── SchemaRule & admitted_set! ──────────────────────────────────────────

    #[test]
    fn schema_rule_reduces_scale_and_matches_admitted_set() {
        assert_eq!(
            <DecimalInRange<1, 9_999, 2> as SchemaRule<Decimal>>::schema(),
            Schema::try_decimal_interval_scaled(2, Some(1), Some(9_999)).expect("valid interval"),
        );
        // Canonical scale reduction: `0.00..=100.00` == `0..=100`.
        assert_eq!(
            <DecimalInRange<0, 10_000, 2> as SchemaRule<Decimal>>::schema(),
            <DecimalInRange<0, 100, 0> as SchemaRule<Decimal>>::schema(),
        );
        assert_eq!(
            <DecimalPositive as SchemaRule<Decimal>>::schema(),
            Schema::try_decimal_interval_scaled(28, Some(1), None).expect("valid interval"),
        );

        assert_eq!(
            admitted_set!(Decimal, DecimalInRange<1, 9_999, 2>),
            "decimal in 0.01..=99.99",
        );
        assert_eq!(
            admitted_set!(Decimal, DecimalPositive),
            "decimal in 0.0000000000000000000000000001..",
        );
        assert_eq!(
            admitted_set!(Decimal, DecimalScale<2>),
            "opaque (hand-written refine)",
        );
        assert_eq!(
            admitted_set!(Decimal, DecimalPrecision<5>),
            "opaque (hand-written refine)",
        );
    }

    // ─── End-to-end `decimal!` on direct `vs_core` path ──────────────────────

    #[cfg(feature = "literals")]
    #[test]
    fn decimal_macro_works_end_to_end_on_vs_core_path() {
        type Price = crate::decimal!(0.01..=999.99);
        type Delta = crate::decimal!(-10.5..=25);
        type Tiny = crate::decimal!(0.0000000000000000000000000001..=1);

        let p = Refined::<Decimal, Price>::try_new(Decimal::new(1999, 2)).expect("price");
        assert_eq!(*p.as_inner(), Decimal::new(1999, 2));
        assert_eq!(
            Refined::<Decimal, Price>::try_new(Decimal::ZERO),
            Err(DecimalError::OutOfRange {
                value: Decimal::ZERO,
            }),
        );

        assert!(Delta::accepts(Decimal::new(-105, 1)));
        assert!(Delta::accepts(Decimal::new(25, 0)));
        assert!(!Delta::accepts(Decimal::new(251, 1)));

        assert!(Tiny::accepts(Decimal::from_i128_with_scale(1, 28)));
        assert!(Tiny::accepts(Decimal::ONE));
        assert!(!Tiny::accepts(Decimal::ZERO));
    }

    // ─── Serde codecs (`VS-CORE-06`) ─────────────────────────────────────────

    #[cfg(feature = "decimal-serde")]
    #[test]
    fn serde_round_trips_and_gates_all_four_decimal_rules() {
        type Pct = DecimalInRange<0, 10_000, 2>;

        // DecimalPositive
        let pos: Refined<Decimal, DecimalPositive> =
            serde_json::from_str(r#""12.34""#).expect("positive decimal");
        assert_eq!(
            serde_json::to_string(&pos).expect("serialize"),
            r#""12.34""#
        );
        let pos_err = serde_json::from_str::<Refined<Decimal, DecimalPositive>>(r#""0""#)
            .expect_err("zero rejected");
        assert!(pos_err.to_string().contains("not strictly positive"));

        // DecimalScale
        let scaled: Refined<Decimal, DecimalScale<2>> =
            serde_json::from_str(r#""9.90""#).expect("exact scale 2");
        assert_eq!(scaled.as_inner().scale(), 2);
        assert_eq!(
            serde_json::to_string(&scaled).expect("serialize"),
            r#""9.90""#
        );
        let scale_err = serde_json::from_str::<Refined<Decimal, DecimalScale<2>>>(r#""9.9""#)
            .expect_err("scale 1 rejected");
        assert!(
            scale_err
                .to_string()
                .contains("does not equal required scale 2")
        );

        // DecimalPrecision
        let prec: Refined<Decimal, DecimalPrecision<4>> =
            serde_json::from_str(r#""12.34""#).expect("4 significant digits");
        assert_eq!(
            serde_json::to_string(&prec).expect("serialize"),
            r#""12.34""#
        );
        let prec_err = serde_json::from_str::<Refined<Decimal, DecimalPrecision<4>>>(r#""123.45""#)
            .expect_err("5 digits rejected");
        assert!(
            prec_err
                .to_string()
                .contains("significant digits; limit is 4")
        );

        // DecimalInRange
        let pct: Refined<Decimal, Pct> = serde_json::from_str("50.25").expect("numeric JSON");
        assert_eq!(*pct.as_inner(), Decimal::new(5025, 2));
        let wire = serde_json::to_string(&pct).expect("serialize");
        let round: Refined<Decimal, Pct> = serde_json::from_str(&wire).expect("round-trip");
        assert_eq!(round, pct);

        let range_err =
            serde_json::from_str::<Refined<Decimal, Pct>>(r#""100.01""#).expect_err("over max");
        assert!(range_err.to_string().contains("out of admissible range"));
    }

    // ─── Proptest strategies, schema fusion, and boundary cross-checks ───────

    #[cfg(feature = "proptest")]
    mod prop_tests {
        use super::*;
        use crate::boundary::proptest::ArbitraryRule;
        use crate::boundary::testing::{
            SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check,
        };
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        fn embed_decimal(d: &Decimal) -> SchemaProbe {
            let scale = u8::try_from(d.scale()).expect("rust_decimal scale fits u8");
            SchemaProbe::decimal(d.mantissa(), scale)
        }

        #[expect(
            clippy::unneeded_field_pattern,
            reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
        )]
        fn extract_decimal(probe: &SchemaProbe) -> Option<Decimal> {
            match *probe {
                SchemaProbe::Decimal { mantissa, scale } => {
                    Decimal::try_from_i128_with_scale(mantissa, u32::from(scale)).ok()
                }
                SchemaProbe::Int { kind: _, value: _ }
                | SchemaProbe::Float(_)
                | SchemaProbe::Str(_)
                | SchemaProbe::Collection(_) => None,
            }
        }

        fn any_decimal_strategy() -> proptest::strategy::BoxedStrategy<Decimal> {
            (
                DECIMAL_MIN_MANTISSA..=DECIMAL_MAX_MANTISSA,
                0_u32..=DECIMAL_MAX_SCALE,
            )
                .prop_map(|(m, s)| Decimal::from_i128_with_scale(m, s))
                .boxed()
        }

        #[test]
        fn precision_max_mantissa_matches_exact_digit_boundaries() {
            use super::super::precision_max_mantissa;

            assert_eq!(precision_max_mantissa(0), 0);
            assert_eq!(precision_max_mantissa(1), 9);
            assert_eq!(precision_max_mantissa(5), 99_999);
            assert_eq!(
                precision_max_mantissa(28),
                9_999_999_999_999_999_999_999_999_999,
            );
            assert_eq!(
                precision_max_mantissa(DECIMAL_MAX_PRECISION),
                DECIMAL_MAX_MANTISSA,
            );
        }

        #[test]
        fn strategy_from_fused_decimal_schema_covers_all_guards() {
            use super::super::strategy_from_fused_decimal_schema;
            use crate::algebra::schema::DecimalBound;

            assert!(strategy_from_fused_decimal_schema(&Schema::empty()).is_none());
            let int_s =
                Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("valid");
            assert!(strategy_from_fused_decimal_schema(&int_s).is_none());

            // Tiny scale-29 band `[1e-29, 2e-29]` contains no `rust_decimal::Decimal`.
            let scale_over_empty =
                Schema::try_decimal_interval_scaled(DECIMAL_MAX_SCALE_U8 + 1, Some(1), Some(2))
                    .expect("valid schema with scale 29");
            assert!(strategy_from_fused_decimal_schema(&scale_over_empty).is_none());

            // Extreme scale > 66 (`diff > 38`) positive/negative rounding branches.
            let tiny_pos_band =
                Schema::try_decimal_interval_scaled(100, Some(1), Some(2)).expect("valid");
            assert!(strategy_from_fused_decimal_schema(&tiny_pos_band).is_none());
            let tiny_neg_band =
                Schema::try_decimal_interval_scaled(100, Some(-2), Some(-1)).expect("valid");
            assert!(strategy_from_fused_decimal_schema(&tiny_neg_band).is_none());

            let unbounded = Schema::try_decimal_interval(None, None).expect("unbounded");
            assert!(strategy_from_fused_decimal_schema(&unbounded).is_some());

            // Lower bound above Decimal::MAX (at scale 0) yields empty representable range.
            let lo_above_max =
                Schema::try_decimal_interval_scaled(0, Some(DECIMAL_MAX_MANTISSA + 1), None)
                    .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&lo_above_max).is_none());

            // Upper bound below Decimal::MIN (at scale 0) yields empty representable range.
            let hi_below_min =
                Schema::try_decimal_interval_scaled(0, None, Some(DECIMAL_MIN_MANTISSA - 1))
                    .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&hi_below_min).is_none());

            // Overflowing scale-up on low-scale negative lo / positive hi clamps cleanly
            // when paired with a high-scale opposite endpoint (e.g. `[-i128::MAX, 1e-28]` and `[-1e-28, i128::MAX]`).
            let neg_overflow_lo = Schema::try_decimal_interval(
                Some(DecimalBound::new(i128::MIN, 0)),
                Some(DecimalBound::new(1, 28)),
            )
            .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&neg_overflow_lo).is_some());
            let pos_overflow_hi = Schema::try_decimal_interval(
                Some(DecimalBound::new(-1, 28)),
                Some(DecimalBound::new(i128::MAX, 0)),
            )
            .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&pos_overflow_hi).is_some());

            // Scaling `lo` / `hi` above `DECIMAL_MAX_MANTISSA` / below `DECIMAL_MIN_MANTISSA`
            // steps down to a smaller representable scale cleanly.
            let pos_step_down = Schema::try_decimal_interval(
                Some(DecimalBound::new(100_000_000_000_000_000_000, 0)),
                Some(DecimalBound::new(
                    1_000_000_000_000_000_000_000_000_000_001,
                    10,
                )),
            )
            .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&pos_step_down).is_some());
            let neg_step_down = Schema::try_decimal_interval(
                Some(DecimalBound::new(
                    -1_000_000_000_000_000_000_000_000_000_001,
                    10,
                )),
                Some(DecimalBound::new(-100_000_000_000_000_000_000, 0)),
            )
            .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&neg_step_down).is_some());

            // Exact `diff == 38` boundary at `scale == 0` uses `10^38` division (not the
            // `diff > 38` fast path): both `(10^38 + 1..=10^38 + 2)@s38` and its negation
            // contain no representable `Decimal` at any scale `0..=28`.
            let ten_38 = 10_i128.pow(38);
            let pos_diff38_gap = Schema::try_decimal_interval(
                Some(DecimalBound::new(ten_38 + 1, 38)),
                Some(DecimalBound::new(ten_38 + 2, 38)),
            )
            .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&pos_diff38_gap).is_none());
            let neg_diff38_gap = Schema::try_decimal_interval(
                Some(DecimalBound::new(-(ten_38 + 2), 38)),
                Some(DecimalBound::new(-(ten_38 + 1), 38)),
            )
            .expect("valid");
            assert!(strategy_from_fused_decimal_schema(&neg_diff38_gap).is_none());
        }

        #[test]
        fn strategy_from_fused_decimal_schema_samples_singletons_and_delegates() {
            use super::super::strategy_from_fused_decimal_schema;

            // Singleton fused interval (`lo == hi`) stays valid and emits the exact endpoint.
            let singleton =
                Schema::try_decimal_interval_scaled(2, Some(425), Some(425)).expect("singleton");
            let single_strat =
                strategy_from_fused_decimal_schema(&singleton).expect("singleton strategy");
            let mut runner = TestRunner::deterministic();
            assert_eq!(
                single_strat.new_tree(&mut runner).expect("tree").current(),
                Decimal::new(425, 2),
            );

            // Upper bound above DECIMAL_MAX_MANTISSA clamps cleanly and emits valid Decimals.
            let hi_clamped =
                Schema::try_decimal_interval_scaled(28, Some(1), Some(DECIMAL_MAX_MANTISSA + 100))
                    .expect("valid");
            let strat = strategy_from_fused_decimal_schema(&hi_clamped).expect("clamped strategy");
            for _ in 0..8 {
                let sample = strat.new_tree(&mut runner).expect("tree").current();
                assert!(DecimalPositive::accepts(sample));
            }

            // Exercise both rule-level `strategy_from_fused_schema` delegates directly.
            let pos_fused =
                <DecimalPositive as ArbitraryRule<Decimal>>::strategy_from_fused_schema(
                    &hi_clamped,
                    crate::algebra::size_profile::SizeProfile::FULL_BOUNDARY,
                )
                .expect("DecimalPositive fused strategy");
            let pos_sample = pos_fused.new_tree(&mut runner).expect("tree").current();
            assert!(DecimalPositive::accepts(pos_sample));

            let range_schema = <DecimalInRange<10, 50, 2> as SchemaRule<Decimal>>::schema();
            let range_fused =
                <DecimalInRange<10, 50, 2> as ArbitraryRule<Decimal>>::strategy_from_fused_schema(
                    &range_schema,
                    crate::algebra::size_profile::SizeProfile::FULL_BOUNDARY,
                )
                .expect("DecimalInRange fused strategy");
            let range_sample = range_fused.new_tree(&mut runner).expect("tree").current();
            assert!(DecimalInRange::<10, 50, 2>::accepts(range_sample));
        }

        #[test]
        fn schema_boundary_matrices_and_cross_checks_hold() {
            assert!(extract_decimal(&SchemaProbe::int(0)).is_none());
            // Irreducible scale 2.
            assert_schema_boundary_matrix::<Decimal, DecimalInRange<1, 9_999, 2>, _, _>(
                embed_decimal,
                extract_decimal,
            );
            assert_schema_boundary_matrix::<Decimal, DecimalInRange<-9_999, 9_999, 2>, _, _>(
                embed_decimal,
                extract_decimal,
            );
            // Reducible scale 2 -> canonical scale 0.
            assert_schema_boundary_matrix::<Decimal, DecimalInRange<0, 10_000, 2>, _, _>(
                embed_decimal,
                extract_decimal,
            );
            // Open upper bound (`DecimalPositive`: `[1e-28, +inf)`).
            assert_schema_boundary_matrix::<Decimal, DecimalPositive, _, _>(
                embed_decimal,
                extract_decimal,
            );

            // Property-level runtime-vs-schema cross-checks across arbitrary scales.
            prop_rule_schema_cross_check::<Decimal, DecimalInRange<1, 9_999, 2>, _, _>(
                any_decimal_strategy(),
                embed_decimal,
            );
            prop_rule_schema_cross_check::<Decimal, DecimalInRange<0, 10_000, 2>, _, _>(
                any_decimal_strategy(),
                embed_decimal,
            );
            prop_rule_schema_cross_check::<Decimal, DecimalPositive, _, _>(
                any_decimal_strategy(),
                embed_decimal,
            );
        }

        #[test]
        #[should_panic(expected = "uninhabited And conjunction: empty schema intersection")]
        fn uninhabited_decimal_conjunction_fails_loudly() {
            type Impossible = And<DecimalPositive, DecimalInRange<-100, 0, 2>>;
            let _strat = <Impossible as ArbitraryRule<Decimal>>::arbitrary_strategy();
        }

        proptest::proptest! {
            #[test]
            fn arbitrary_decimal_rules_are_admissible(
                pos in proptest::arbitrary::any::<Refined<Decimal, DecimalPositive>>(),
                scale2 in proptest::arbitrary::any::<Refined<Decimal, DecimalScale<2>>>(),
                prec0 in proptest::arbitrary::any::<Refined<Decimal, DecimalPrecision<0>>>(),
                prec5 in proptest::arbitrary::any::<Refined<Decimal, DecimalPrecision<5>>>(),
                prec29 in proptest::arbitrary::any::<Refined<Decimal, DecimalPrecision<29>>>(),
                in_range in proptest::arbitrary::any::<Refined<Decimal, DecimalInRange<0, 10_000, 2>>>(),
                fused_pos in proptest::arbitrary::any::<Refined<Decimal, And<DecimalPositive, DecimalInRange<-100, 500, 2>>>>(),
                fused_range_then_pos in proptest::arbitrary::any::<Refined<Decimal, And<DecimalInRange<-100, 500, 2>, DecimalPositive>>>(),
                fused_ranges in proptest::arbitrary::any::<Refined<Decimal, And<DecimalInRange<0, 500, 2>, DecimalInRange<25, 100, 1>>>>(),
            ) {
                proptest::prop_assert!(*pos.as_inner() > Decimal::ZERO);
                proptest::prop_assert_eq!(scale2.as_inner().scale(), 2);
                proptest::prop_assert_eq!(prec0.as_inner().mantissa(), 0);
                proptest::prop_assert!(significant_digits(prec5.as_inner().mantissa()) <= 5);
                proptest::prop_assert!(significant_digits(prec29.as_inner().mantissa()) <= 29);
                proptest::prop_assert!(*in_range.as_inner() >= Decimal::ZERO);
                proptest::prop_assert!(*in_range.as_inner() <= Decimal::new(100, 0));
                proptest::prop_assert!(*fused_pos.as_inner() > Decimal::ZERO);
                proptest::prop_assert!(*fused_pos.as_inner() <= Decimal::new(5, 0));
                proptest::prop_assert!(*fused_range_then_pos.as_inner() > Decimal::ZERO);
                proptest::prop_assert!(*fused_range_then_pos.as_inner() <= Decimal::new(5, 0));
                proptest::prop_assert!(*fused_ranges.as_inner() >= Decimal::new(25, 1));
                proptest::prop_assert!(*fused_ranges.as_inner() <= Decimal::new(500, 2));
            }
        }
    }
}
