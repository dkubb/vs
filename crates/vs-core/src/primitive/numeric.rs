//! Numeric primitive rules, carrier-width compile-time gates, and boolean
//! numeric combinators (`ARC-L1-01`, `ARC-L1-05`, `ARC-MIG-01`, `VS-PRIM-01`,
//! `VS-CORE-01`, `VS-CORE-05`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Provides:
//!
//! - Bounded rules: [`Within<MIN, MAX>`], [`AtLeast<MIN>`], [`AtMost<MAX>`],
//!   [`GreaterThan<MIN>`], [`LessThan<MAX>`], and [`EqualTo<N>`].
//! - Boolean numeric combinators: [`Not<R>`] and [`Xor<A, B>`].
//! - Standard aliases: [`NotEqualTo<N>`], [`NonZero`], [`Positive`], and
//!   [`Negative`].
//! - Verified carrier trait [`Numeric`] for `i8..=i128`, `u8..=u64`, `isize`,
//!   `usize`, and `core::num::NonZeroUsize` (explicitly excluding `u128`
//!   because it cannot widen losslessly into `i128`).
//!
//! Bounds are `i128` const generics checked against the chosen carrier at
//! monomorphisation via sealed [`Gate`] implementations AND mirrored in
//! `SpecRule::rule_wf` for Verus verification.

use crate::composition::And;
use crate::kernel::carrier::Refined;
use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel};
use crate::trusted_std::{Gate, RuleMarker, force_gate, sealed::GateSealed};
use core::fmt::{self, Display, Formatter};
use core::num::NonZeroUsize;
use vstd::prelude::*;

verus! {

/// Sealed compile-time gate ensuring `usize` and `isize` widen losslessly into
/// `i128` (`BITS <= 64`).
struct PointerWidthFitsI128Gate;

impl GateSealed for PointerWidthFitsI128Gate {

}

impl Gate for PointerWidthFitsI128Gate {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        usize::BITS <= 64 && isize::BITS <= 64,
        "usize/isize wider than 64 bits is unsupported",
    );

    open spec fn gate_wf() -> bool {
        true
    }
}

/// Structured error returned by every numeric primitive rule (`VS-CORE-05`).
///
/// Carries the offending value widened losslessly into `i128`. Invalid rule
/// configurations (such as `MIN > MAX` or bounds exceeding the chosen carrier)
/// fail at compile time via sealed [`Gate`] assertions, so no invalid-rule
/// error variant exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericError {
    /// Value lies outside the rule's admissible set.
    OutOfRange {
        /// Offending value widened losslessly into `i128`.
        value: i128,
    },
}

impl Model for NumericError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for NumericError {

}

/// Verified numeric carrier contract (`ARC-L1-01`, `ARC-MIG-01`).
///
/// Implemented for `i8`, `i16`, `i32`, `i64`, `i128`, `isize`, `u8`, `u16`,
/// `u32`, `u64`, `usize`, and `core::num::NonZeroUsize`. `u128` is deliberately
/// omitted because it cannot widen losslessly into `i128`.
///
/// Custom fixed-width integer carriers may implement `Numeric` by discharging
/// the native-bound, model-range, model-injectivity, widening, and narrowing
/// obligations below.
pub trait Numeric: StableModel<M = int> + Sized {
    /// Smallest value representable by this carrier, widened to `i128`.
    const NATIVE_MIN: i128;

    /// Largest value representable by this carrier, widened to `i128`.
    const NATIVE_MAX: i128;

    /// Transparent mathematical minimum for Verus call sites, proved equal to
    /// [`Self::NATIVE_MIN`] by [`Self::lemma_native_bounds`].
    spec fn spec_native_min() -> int;

    /// Transparent mathematical maximum for Verus call sites, proved equal to
    /// [`Self::NATIVE_MAX`] by [`Self::lemma_native_bounds`].
    spec fn spec_native_max() -> int;

    /// Proves native carrier bounds are non-empty, fit within `i128`, and agree
    /// with [`Self::NATIVE_MIN`] and [`Self::NATIVE_MAX`] (preventing any
    /// shadow divergence between compile-time `Gate::VALID` and `rule_wf`).
    proof fn lemma_native_bounds()
        ensures
            Self::NATIVE_MIN as int == Self::spec_native_min(),
            Self::NATIVE_MAX as int == Self::spec_native_max(),
            i128::MIN <= Self::spec_native_min(),
            Self::spec_native_min() <= Self::spec_native_max(),
            Self::spec_native_max() <= i128::MAX,
    ;

    /// Every value of `Self` has a mathematical model inside native bounds.
    proof fn lemma_model_bounds(tracked x: &Self)
        ensures
            Self::spec_native_min() <= x.model() && x.model() <= Self::spec_native_max(),
    ;

    /// Mathematical model equality implies structural equality (`from_i128`
    /// round-trip uniqueness).
    proof fn lemma_model_injective(a: Self, b: Self)
        requires
            a.model() == b.model(),
        ensures
            a == b,
    ;

    /// Borrow-based lossless widening into `i128`.
    #[must_use]
    fn to_i128(&self) -> (widened: i128)
        ensures
            widened as int == self.model(),
            Self::spec_native_min() <= widened as int && widened as int <= Self::spec_native_max(),
    ;

    /// By-value lossless widening into `i128`.
    #[inline]
    #[must_use]
    fn into_i128(self) -> (widened: i128)
        ensures
            widened as int == self.model(),
            Self::spec_native_min() <= widened as int && widened as int <= Self::spec_native_max(),
    {
        self.to_i128()
    }

    /// Narrow `value` back into `Self`, or return [`NumericError::OutOfRange`]
    /// when `value` lies outside native carrier bounds.
    ///
    /// # Errors
    ///
    /// Returns [`NumericError::OutOfRange`] when `value` cannot be represented
    /// as `Self`.
    fn from_i128(value: i128) -> (res: Result<Self, NumericError>)
        ensures
            res.is_ok() <==> (Self::spec_native_min() <= value as int && value as int
                <= Self::spec_native_max()),
            match res {
                Ok(v) => v.model() == value as int,
                Err(e) => e == NumericError::OutOfRange { value },
            },
    ;
}

/// Corollary of [`Numeric`]: widening then narrowing round-trips losslessly
/// for every value `x: T`.
///
/// # Errors
///
/// Never returns `Err` (proved statically by Verus `ensures res == Ok(x)`).
pub fn numeric_roundtrip<T: Numeric>(x: T) -> (res: Result<T, NumericError>)
    ensures
        res == Ok(x),
{
    let widened = x.into_i128();
    let res = T::from_i128(widened);
    proof {
        let ok_val = res.unwrap();
        T::lemma_model_injective(ok_val, x);
    }
    res
}

// ─── Fixed-width signed and unsigned Numeric impls ──────────────────────────
impl Numeric for i128 {
    const NATIVE_MIN: Self = Self::MIN;

    const NATIVE_MAX: Self = Self::MAX;

    open spec fn spec_native_min() -> int {
        i128::MIN as int
    }

    open spec fn spec_native_max() -> int {
        i128::MAX as int
    }

    proof fn lemma_native_bounds() {
    }

    proof fn lemma_model_bounds(tracked _x: &Self) {
    }

    proof fn lemma_model_injective(_a: Self, _b: Self) {
    }

    #[inline]
    fn to_i128(&self) -> (widened: i128) {
        *self
    }

    #[inline]
    fn from_i128(value: i128) -> (res: Result<Self, NumericError>) {
        Ok(value)
    }
}

impl Numeric for usize {
    const NATIVE_MIN: i128 = 0;

    #[expect(
        clippy::as_conversions,
        reason = "const-item lossless widening of usize::MAX to i128 (guarded by PointerWidthFitsI128Gate)"
    )]
    const NATIVE_MAX: i128 = Self::MAX as i128;

    open spec fn spec_native_min() -> int {
        0
    }

    open spec fn spec_native_max() -> int {
        usize::MAX as int
    }

    proof fn lemma_native_bounds() {
    }

    proof fn lemma_model_bounds(tracked _x: &Self) {
    }

    proof fn lemma_model_injective(_a: Self, _b: Self) {
    }

    #[expect(
        clippy::as_conversions,
        reason = "Verus verifies usize <= u64::MAX < i128::MAX and PointerWidthFitsI128Gate enforces BITS <= 64"
    )]
    #[inline]
    fn to_i128(&self) -> (widened: i128) {
        force_gate::<PointerWidthFitsI128Gate>();
        *self as i128
    }

    #[expect(
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Result match directly without closure spec plumbing"
    )]
    #[inline]
    fn from_i128(value: i128) -> (res: Result<Self, NumericError>) {
        force_gate::<PointerWidthFitsI128Gate>();
        match Self::try_from(value) {
            Ok(v) => Ok(v),
            Err(_) => Err(NumericError::OutOfRange { value }),
        }
    }
}

impl Numeric for isize {
    #[expect(
        clippy::as_conversions,
        reason = "const-item lossless widening of isize::MIN to i128 (guarded by PointerWidthFitsI128Gate)"
    )]
    const NATIVE_MIN: i128 = Self::MIN as i128;

    #[expect(
        clippy::as_conversions,
        reason = "const-item lossless widening of isize::MAX to i128 (guarded by PointerWidthFitsI128Gate)"
    )]
    const NATIVE_MAX: i128 = Self::MAX as i128;

    open spec fn spec_native_min() -> int {
        isize::MIN as int
    }

    open spec fn spec_native_max() -> int {
        isize::MAX as int
    }

    proof fn lemma_native_bounds() {
    }

    proof fn lemma_model_bounds(tracked _x: &Self) {
    }

    proof fn lemma_model_injective(_a: Self, _b: Self) {
    }

    #[expect(
        clippy::as_conversions,
        reason = "Verus verifies isize fits in i64 within i128 and PointerWidthFitsI128Gate enforces BITS <= 64"
    )]
    #[inline]
    fn to_i128(&self) -> (widened: i128) {
        force_gate::<PointerWidthFitsI128Gate>();
        *self as i128
    }

    #[expect(
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Result match directly without closure spec plumbing"
    )]
    #[inline]
    fn from_i128(value: i128) -> (res: Result<Self, NumericError>) {
        force_gate::<PointerWidthFitsI128Gate>();
        match Self::try_from(value) {
            Ok(v) => Ok(v),
            Err(_) => Err(NumericError::OutOfRange { value }),
        }
    }
}

impl Numeric for NonZeroUsize {
    const NATIVE_MIN: i128 = 1;

    #[expect(
        clippy::as_conversions,
        reason = "const-item lossless widening of usize::MAX to i128 (guarded by PointerWidthFitsI128Gate)"
    )]
    const NATIVE_MAX: i128 = usize::MAX as i128;

    open spec fn spec_native_min() -> int {
        1
    }

    open spec fn spec_native_max() -> int {
        usize::MAX as int
    }

    proof fn lemma_native_bounds() {
    }

    proof fn lemma_model_bounds(tracked x: &Self) {
        broadcast use vstd::std_specs::nonzero::group_nonzero_axioms;

    }

    proof fn lemma_model_injective(a: Self, b: Self) {
        broadcast use vstd::std_specs::nonzero::group_nonzero_axioms;

        assert(vstd::std_specs::nonzero::nonzero_from_primitive(a@) == a);
        assert(vstd::std_specs::nonzero::nonzero_from_primitive(b@) == b);
    }

    #[expect(
        clippy::as_conversions,
        reason = "Verus verifies NonZeroUsize::get() <= usize::MAX < i128::MAX and PointerWidthFitsI128Gate enforces BITS <= 64"
    )]
    #[inline]
    fn to_i128(&self) -> (widened: i128) {
        force_gate::<PointerWidthFitsI128Gate>();
        proof {
            broadcast use vstd::std_specs::nonzero::group_nonzero_axioms;

        }
        self.get() as i128
    }

    #[expect(
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Result/Option match directly without closure spec plumbing"
    )]
    #[inline]
    fn from_i128(value: i128) -> (res: Result<Self, NumericError>) {
        force_gate::<PointerWidthFitsI128Gate>();
        match usize::try_from(value) {
            Ok(raw) => match Self::new(raw) {
                Some(nz) => Ok(nz),
                None => Err(NumericError::OutOfRange { value }),
            },
            Err(_) => Err(NumericError::OutOfRange { value }),
        }
    }
}

// ─── Sealed carrier-width and bound Gates ───────────────────────────────────
/// Sealed compile-time gate for [`Within<MIN, MAX>`] on carrier `T`.
#[verifier::reject_recursive_types(T)]
pub(crate) struct WithinGate<T, const MIN: i128, const MAX: i128>(RuleMarker<T>);

impl<T: Numeric, const MIN: i128, const MAX: i128> GateSealed for WithinGate<T, MIN, MAX> {

}

impl<T: Numeric, const MIN: i128, const MAX: i128> Gate for WithinGate<T, MIN, MAX> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(MIN <= MAX, "Within: MIN must be <= MAX");
        assert!(
            MIN >= T::NATIVE_MIN && MAX <= T::NATIVE_MAX,
            "Within: bounds must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        MIN <= MAX && T::spec_native_min() <= MIN as int && MAX as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for [`AtLeast<MIN>`] on carrier `T`.
#[verifier::reject_recursive_types(T)]
pub(crate) struct AtLeastGate<T, const MIN: i128>(RuleMarker<T>);

impl<T: Numeric, const MIN: i128> GateSealed for AtLeastGate<T, MIN> {

}

impl<T: Numeric, const MIN: i128> Gate for AtLeastGate<T, MIN> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        MIN >= T::NATIVE_MIN && MIN <= T::NATIVE_MAX,
        "AtLeast: MIN must fit in the carrier type",
    );

    open spec fn gate_wf() -> bool {
        T::spec_native_min() <= MIN as int && MIN as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for [`AtMost<MAX>`] on carrier `T`.
#[verifier::reject_recursive_types(T)]
pub(crate) struct AtMostGate<T, const MAX: i128>(RuleMarker<T>);

impl<T: Numeric, const MAX: i128> GateSealed for AtMostGate<T, MAX> {

}

impl<T: Numeric, const MAX: i128> Gate for AtMostGate<T, MAX> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        MAX >= T::NATIVE_MIN && MAX <= T::NATIVE_MAX,
        "AtMost: MAX must fit in the carrier type",
    );

    open spec fn gate_wf() -> bool {
        T::spec_native_min() <= MAX as int && MAX as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for [`GreaterThan<MIN>`] on carrier `T`.
#[verifier::reject_recursive_types(T)]
pub(crate) struct GreaterThanGate<T, const MIN: i128>(RuleMarker<T>);

impl<T: Numeric, const MIN: i128> GateSealed for GreaterThanGate<T, MIN> {

}

impl<T: Numeric, const MIN: i128> Gate for GreaterThanGate<T, MIN> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        MIN >= T::NATIVE_MIN && MIN < T::NATIVE_MAX,
        "GreaterThan: MIN must leave an admissible carrier value",
    );

    open spec fn gate_wf() -> bool {
        T::spec_native_min() <= (MIN as int) && (MIN as int) < T::spec_native_max()
    }
}

/// Sealed compile-time gate for [`LessThan<MAX>`] on carrier `T`.
#[verifier::reject_recursive_types(T)]
pub(crate) struct LessThanGate<T, const MAX: i128>(RuleMarker<T>);

impl<T: Numeric, const MAX: i128> GateSealed for LessThanGate<T, MAX> {

}

impl<T: Numeric, const MAX: i128> Gate for LessThanGate<T, MAX> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        MAX > T::NATIVE_MIN && MAX <= T::NATIVE_MAX,
        "LessThan: MAX must leave an admissible carrier value",
    );

    open spec fn gate_wf() -> bool {
        T::spec_native_min() < MAX as int && MAX as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for [`EqualTo<N>`] on carrier `T`.
#[verifier::reject_recursive_types(T)]
pub(crate) struct EqualToGate<T, const N: i128>(RuleMarker<T>);

impl<T: Numeric, const N: i128> GateSealed for EqualToGate<T, N> {

}

impl<T: Numeric, const N: i128> Gate for EqualToGate<T, N> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
        "EqualTo: N must fit in the carrier type",
    );

    open spec fn gate_wf() -> bool {
        T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

// ─── Numeric rule markers ───────────────────────────────────────────────────
/// Inclusive numeric range rule: `MIN <= value <= MAX` (`ARC-L1-01`).
///
/// Rejects `MIN > MAX` and out-of-width carrier bounds at compile time via
/// sealed [`Gate`] assertions and mirrors the exact same side conditions in
/// `SpecRule::rule_wf`.
///
/// # Examples
///
/// ```
/// use core::num::NonZeroUsize;
/// use vs_core::Refined;
/// use vs_core::primitive::{NumericError, Within};
///
/// let ok: Refined<i32, Within<0, 100>> = Refined::try_new(50).unwrap();
/// assert_eq!(*ok.as_inner(), 50);
///
/// assert_eq!(
///     Refined::<i32, Within<0, 100>>::try_new(-1),
///     Err(NumericError::OutOfRange { value: -1 }),
/// );
/// assert_eq!(
///     Refined::<i32, Within<0, 100>>::try_new(101),
///     Err(NumericError::OutOfRange { value: 101 }),
/// );
///
/// let cap: Refined<NonZeroUsize, Within<1, 1024>> =
///     Refined::try_new(NonZeroUsize::new(1024).unwrap()).unwrap();
/// assert_eq!(cap.as_inner().get(), 1024);
/// ```
///
/// Inverted bounds (`MIN > MAX`) fail to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::Within;
///
/// let _ = Refined::<i32, Within<10, 5>>::try_new(7);
/// ```
///
/// Bounds wider than the chosen carrier fail to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::Within;
///
/// let _ = Refined::<u8, Within<0, 300>>::try_new(42_u8);
/// ```
///
/// A zero-inclusive bound on `NonZeroUsize` also fails to compile:
///
/// ```compile_fail
/// use core::num::NonZeroUsize;
/// use vs_core::Refined;
/// use vs_core::primitive::Within;
///
/// let _ = Refined::<NonZeroUsize, Within<0, 5>>::try_new(
///     NonZeroUsize::new(3).unwrap(),
/// );
/// ```
///
/// A negative lower bound on an unsigned carrier fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::Within;
///
/// let _ = Refined::<u8, Within<-1, 5>>::try_new(3_u8);
/// ```
///
/// `u128` is intentionally excluded from [`Numeric`] and fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::Within;
///
/// let _ = Refined::<u128, Within<0, 10>>::try_new(5_u128);
/// ```
pub struct Within<const MIN: i128, const MAX: i128>;

/// Lower-bound rule: `MIN <= value` (`ARC-L1-01`).
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{AtLeast, NumericError};
///
/// let ok: Refined<i32, AtLeast<10>> = Refined::try_new(10).unwrap();
/// assert_eq!(*ok.as_inner(), 10);
/// assert_eq!(
///     Refined::<i32, AtLeast<10>>::try_new(9),
///     Err(NumericError::OutOfRange { value: 9 }),
/// );
/// ```
///
/// A lower bound outside the carrier fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::AtLeast;
///
/// let _ = Refined::<u8, AtLeast<256>>::try_new(0_u8);
/// ```
pub struct AtLeast<const MIN: i128>;

/// Upper-bound rule: `value <= MAX` (`ARC-L1-01`).
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{AtMost, NumericError};
///
/// let ok: Refined<i32, AtMost<10>> = Refined::try_new(10).unwrap();
/// assert_eq!(*ok.as_inner(), 10);
/// assert_eq!(
///     Refined::<i32, AtMost<10>>::try_new(11),
///     Err(NumericError::OutOfRange { value: 11 }),
/// );
/// ```
///
/// An upper bound outside the carrier fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::AtMost;
///
/// let _ = Refined::<u8, AtMost<-1>>::try_new(0_u8);
/// ```
pub struct AtMost<const MAX: i128>;

/// Strict lower-bound rule: `value > MIN` (`ARC-L1-01`).
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{GreaterThan, NumericError};
///
/// let ok: Refined<i32, GreaterThan<0>> = Refined::try_new(1).unwrap();
/// assert_eq!(*ok.as_inner(), 1);
/// assert_eq!(
///     Refined::<i32, GreaterThan<0>>::try_new(0),
///     Err(NumericError::OutOfRange { value: 0 }),
/// );
/// ```
///
/// A strict lower bound leaving no admissible carrier value fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::GreaterThan;
///
/// let _ = Refined::<u8, GreaterThan<255>>::try_new(255_u8);
/// ```
///
/// A lower bound below `NonZeroUsize`'s native minimum (`1`) fails to compile:
///
/// ```compile_fail
/// use core::num::NonZeroUsize;
/// use vs_core::Refined;
/// use vs_core::primitive::GreaterThan;
///
/// let _ = Refined::<NonZeroUsize, GreaterThan<0>>::try_new(
///     NonZeroUsize::new(1).unwrap(),
/// );
/// ```
pub struct GreaterThan<const MIN: i128>;

/// Strict upper-bound rule: `value < MAX` (`ARC-L1-01`).
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{LessThan, NumericError};
///
/// let ok: Refined<i32, LessThan<0>> = Refined::try_new(-1).unwrap();
/// assert_eq!(*ok.as_inner(), -1);
/// assert_eq!(
///     Refined::<i32, LessThan<0>>::try_new(0),
///     Err(NumericError::OutOfRange { value: 0 }),
/// );
/// ```
///
/// A strict upper bound leaving no admissible carrier value fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::LessThan;
///
/// let _ = Refined::<u8, LessThan<0>>::try_new(0_u8);
/// ```
///
/// `LessThan<1>` on `NonZeroUsize` leaves no admissible value and fails to compile:
///
/// ```compile_fail
/// use core::num::NonZeroUsize;
/// use vs_core::Refined;
/// use vs_core::primitive::LessThan;
///
/// let _ = Refined::<NonZeroUsize, LessThan<1>>::try_new(
///     NonZeroUsize::new(1).unwrap(),
/// );
/// ```
pub struct LessThan<const MAX: i128>;

/// Exact singleton value rule: `value == N` (`ARC-L1-01`).
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{EqualTo, NumericError};
///
/// let ok: Refined<i32, EqualTo<42>> = Refined::try_new(42).unwrap();
/// assert_eq!(*ok.as_inner(), 42);
/// assert_eq!(
///     Refined::<i32, EqualTo<42>>::try_new(41),
///     Err(NumericError::OutOfRange { value: 41 }),
/// );
/// ```
///
/// A singleton outside the carrier fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::EqualTo;
///
/// let _ = Refined::<u8, EqualTo<256>>::try_new(0_u8);
/// ```
pub struct EqualTo<const N: i128>;

/// Logical negation of a numeric rule (`ARC-L1-05`).
///
/// Admits every `T: Numeric + Copy` value that `R` rejects, returning the input
/// verbatim (pure filter). Rejects every value `R` admits with
/// [`NumericError::OutOfRange`].
///
/// # Examples
///
/// ```
/// use vs_core::{Not, Refined};
/// use vs_core::primitive::{EqualTo, NumericError};
///
/// let ok: Refined<i32, Not<EqualTo<42>>> = Refined::try_new(7).unwrap();
/// assert_eq!(*ok.as_inner(), 7);
/// assert_eq!(
///     Refined::<i32, Not<EqualTo<42>>>::try_new(42),
///     Err(NumericError::OutOfRange { value: 42 }),
/// );
/// ```
#[verifier::reject_recursive_types(R)]
pub struct Not<R>(RuleMarker<R>);

/// Exclusive disjunction of two numeric rules (`ARC-L1-05`).
///
/// Admits `raw` iff exactly one of `A` or `B` admits `raw`, returning `raw`
/// verbatim (pure filter). Rejects when both accept or both reject with
/// [`NumericError::OutOfRange`].
///
/// # Examples
///
/// ```
/// use vs_core::{Refined, Xor};
/// use vs_core::primitive::{AtLeast, AtMost, NumericError};
///
/// type Outside = Xor<AtLeast<0>, AtMost<10>>;
///
/// assert_eq!(*Refined::<i32, Outside>::try_new(-5).unwrap().as_inner(), -5);
/// assert_eq!(*Refined::<i32, Outside>::try_new(100).unwrap().as_inner(), 100);
/// assert_eq!(
///     Refined::<i32, Outside>::try_new(5),
///     Err(NumericError::OutOfRange { value: 5 }),
/// );
/// ```
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct Xor<A, B>(RuleMarker<(A, B)>);

/// Exclusion rule (`value != N`) — alias for `Not<EqualTo<N>>`.
pub type NotEqualTo<const N: i128> = Not<EqualTo<N>>;

/// Non-zero numeric rule (`value != 0`) — alias for `NotEqualTo<0>`.
///
/// Rejects `NonZeroUsize` at compile time because `0` lies below
/// `NonZeroUsize::NATIVE_MIN` (`1`):
///
/// ```compile_fail
/// use core::num::NonZeroUsize;
/// use vs_core::Refined;
/// use vs_core::primitive::NonZero;
///
/// let _ = Refined::<NonZeroUsize, NonZero>::try_new(
///     NonZeroUsize::new(1).unwrap(),
/// );
/// ```
pub type NonZero = NotEqualTo<0>;

/// Strict positivity rule (`value > 0`) — alias for `GreaterThan<0>`.
pub type Positive = GreaterThan<0>;

/// Strict negativity rule (`value < 0`) — alias for `LessThan<0>`.
pub type Negative = LessThan<0>;

// ─── SpecRule / Rule / PureFilter impls ─────────────────────────────────────
impl<T: Numeric, const MIN: i128> SpecRule<T> for AtLeast<MIN> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        T::spec_native_min() <= MIN as int && MIN as int <= T::spec_native_max()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        MIN as int <= raw
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        MIN as int <= val
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric, const MIN: i128> Rule<T> for AtLeast<MIN> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        force_gate::<AtLeastGate<T, MIN>>();
        let widened = raw.to_i128();
        if widened < MIN {
            Err(NumericError::OutOfRange { value: widened })
        } else {
            Ok(raw)
        }
    }
}

impl<T: Numeric, const MIN: i128> PureSealed<T> for AtLeast<MIN> {

}

impl<T: Numeric, const MIN: i128> PureFilter<T> for AtLeast<MIN> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<T: Numeric, const MAX: i128> SpecRule<T> for AtMost<MAX> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        T::spec_native_min() <= MAX as int && MAX as int <= T::spec_native_max()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw <= MAX as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val <= MAX as int
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric, const MAX: i128> Rule<T> for AtMost<MAX> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        force_gate::<AtMostGate<T, MAX>>();
        let widened = raw.to_i128();
        if widened > MAX {
            Err(NumericError::OutOfRange { value: widened })
        } else {
            Ok(raw)
        }
    }
}

impl<T: Numeric, const MAX: i128> PureSealed<T> for AtMost<MAX> {

}

impl<T: Numeric, const MAX: i128> PureFilter<T> for AtMost<MAX> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<T: Numeric, const MIN: i128, const MAX: i128> SpecRule<T> for Within<MIN, MAX> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        MIN <= MAX && T::spec_native_min() <= MIN as int && MAX as int <= T::spec_native_max()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        MIN as int <= raw && raw <= MAX as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        MIN as int <= val && val <= MAX as int
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric, const MIN: i128, const MAX: i128> Rule<T> for Within<MIN, MAX> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        force_gate::<WithinGate<T, MIN, MAX>>();
        <And<AtLeast<MIN>, AtMost<MAX>> as Rule<T>>::refine(raw)
    }
}

impl<T: Numeric, const MIN: i128, const MAX: i128> PureSealed<T> for Within<MIN, MAX> {

}

impl<T: Numeric, const MIN: i128, const MAX: i128> PureFilter<T> for Within<MIN, MAX> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<T: Numeric, const MIN: i128> SpecRule<T> for GreaterThan<MIN> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        T::spec_native_min() <= (MIN as int) && (MIN as int) < T::spec_native_max()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        (MIN as int) < raw
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        (MIN as int) < val
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric, const MIN: i128> Rule<T> for GreaterThan<MIN> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        force_gate::<GreaterThanGate<T, MIN>>();
        let widened = raw.to_i128();
        if widened <= MIN {
            Err(NumericError::OutOfRange { value: widened })
        } else {
            Ok(raw)
        }
    }
}

impl<T: Numeric, const MIN: i128> PureSealed<T> for GreaterThan<MIN> {

}

impl<T: Numeric, const MIN: i128> PureFilter<T> for GreaterThan<MIN> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<T: Numeric, const MAX: i128> SpecRule<T> for LessThan<MAX> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        T::spec_native_min() < MAX as int && MAX as int <= T::spec_native_max()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw < MAX as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val < MAX as int
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric, const MAX: i128> Rule<T> for LessThan<MAX> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        force_gate::<LessThanGate<T, MAX>>();
        let widened = raw.to_i128();
        if widened >= MAX {
            Err(NumericError::OutOfRange { value: widened })
        } else {
            Ok(raw)
        }
    }
}

impl<T: Numeric, const MAX: i128> PureSealed<T> for LessThan<MAX> {

}

impl<T: Numeric, const MAX: i128> PureFilter<T> for LessThan<MAX> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<T: Numeric, const N: i128> SpecRule<T> for EqualTo<N> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw == N as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val == N as int
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric, const N: i128> Rule<T> for EqualTo<N> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        force_gate::<EqualToGate<T, N>>();
        let widened = raw.to_i128();
        if widened == N {
            Ok(raw)
        } else {
            Err(NumericError::OutOfRange { value: widened })
        }
    }
}

impl<T: Numeric, const N: i128> PureSealed<T> for EqualTo<N> {

}

impl<T: Numeric, const N: i128> PureFilter<T> for EqualTo<N> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<T: Numeric + Copy, R: SpecRule<T, Error = NumericError>> SpecRule<T> for Not<R> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        !R::spec_admits(raw)
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        !R::spec_admits(val)
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric + Copy, R: Rule<T, Error = NumericError>> Rule<T> for Not<R> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        if R::accepts(raw) {
            Err(NumericError::OutOfRange { value: raw.to_i128() })
        } else {
            Ok(raw)
        }
    }
}

impl<T: Numeric + Copy, R: Rule<T, Error = NumericError>> PureSealed<T> for Not<R> {

}

impl<T: Numeric + Copy, R: Rule<T, Error = NumericError>> PureFilter<T> for Not<R> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<
    T: Numeric + Copy,
    A: SpecRule<T, Error = NumericError>,
    B: SpecRule<T, Error = NumericError>,
> SpecRule<T> for Xor<A, B> {
    type Error = NumericError;

    open spec fn rule_wf() -> bool {
        A::rule_wf() && B::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        A::spec_admits(raw) != B::spec_admits(raw)
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        A::spec_admits(val) != B::spec_admits(val)
    }

    open spec fn spec_error(raw: int) -> NumericError {
        NumericError::OutOfRange { value: raw as i128 }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<T: Numeric + Copy, A: Rule<T, Error = NumericError>, B: Rule<T, Error = NumericError>> Rule<
    T,
> for Xor<A, B> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, NumericError>) {
        let a_ok = A::accepts(raw);
        let b_ok = B::accepts(raw);
        if a_ok ^ b_ok {
            Ok(raw)
        } else {
            Err(NumericError::OutOfRange { value: raw.to_i128() })
        }
    }
}

impl<
    T: Numeric + Copy,
    A: Rule<T, Error = NumericError>,
    B: Rule<T, Error = NumericError>,
> PureSealed<T> for Xor<A, B> {

}

impl<
    T: Numeric + Copy,
    A: Rule<T, Error = NumericError>,
    B: Rule<T, Error = NumericError>,
> PureFilter<T> for Xor<A, B> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

} // verus!

// ─── Fixed-width Numeric impls (i8..=i64, u8..=u64) ─────────────────────────
macro_rules! impl_numeric_fixed {
    ($($ty:ty),+ $(,)?) => {
        verus! {
        $(
            impl Numeric for $ty {
                #[expect(
                    clippy::as_conversions,
                    reason = "const-item lossless widening to i128; From is not const"
                )]
                const NATIVE_MIN: i128 = <$ty>::MIN as i128;

                #[expect(
                    clippy::as_conversions,
                    reason = "const-item lossless widening to i128; From is not const"
                )]
                const NATIVE_MAX: i128 = <$ty>::MAX as i128;

                open spec fn spec_native_min() -> int {
                    <$ty>::MIN as int
                }

                open spec fn spec_native_max() -> int {
                    <$ty>::MAX as int
                }

                proof fn lemma_native_bounds() {}

                proof fn lemma_model_bounds(tracked _x: &Self) {}

                proof fn lemma_model_injective(_a: Self, _b: Self) {}

                #[inline]
                fn to_i128(&self) -> (widened: i128) {
                    i128::from(*self)
                }

                #[inline]
                fn from_i128(value: i128) -> (res: Result<Self, NumericError>) {
                    match Self::try_from(value) {
                        Ok(v) => Ok(v),
                        Err(_) => Err(NumericError::OutOfRange { value }),
                    }
                }
            }
        )+
        }
    };
}

impl_numeric_fixed!(i8, i16, i32, i64, u8, u16, u32, u64);

// ─── `const fn` constructors for `Within<MIN, MAX>` ─────────────────────────
macro_rules! const_within_constructor {
    ($(#[$doc:meta])* $method:ident, $ty:ty) => {
        verus! {
        impl<const MIN: i128, const MAX: i128> Within<MIN, MAX> {
            $(#[$doc])*
            ///
            /// Forces `WithinGate` at compile time and calls
            /// `Refined::from_proven` directly inside `verus!`.
            ///
            /// # Errors
            ///
            /// Returns [`NumericError::OutOfRange`] when `raw` lies outside
            /// `MIN..=MAX`.
            #[expect(
                clippy::as_conversions,
                reason = "const fn lossless widening to i128; From is not const"
            )]
            #[inline]
            pub const fn $method(raw: $ty) -> (res: Result<Refined<$ty, Self>, NumericError>)
                ensures
                    <Self as SpecRule<$ty>>::rule_wf(),
                    res.is_ok() <==> <Self as SpecRule<$ty>>::spec_admits(raw.model()),
                    match res {
                        Ok(v) => v.model() == raw.model()
                            && <Self as SpecRule<$ty>>::spec_carried(v.model()),
                        Err(e) => e == NumericError::OutOfRange { value: raw as i128 },
                    },
            {
                force_gate::<WithinGate<$ty, MIN, MAX>>();
                let widened = raw as i128;
                if widened < MIN || widened > MAX {
                    Err(NumericError::OutOfRange { value: widened })
                } else {
                    Ok(Refined::from_proven(raw))
                }
            }
        }
        }
    };
}

const_within_constructor!(
    /// Const-capable construction for `i8` carriers.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Refined;
    /// use vs_core::primitive::Within;
    ///
    /// const OK: Refined<i8, Within<-10, 10>> = match Within::<-10, 10>::try_new_i8(7) {
    ///     Ok(value) => value,
    ///     Err(_) => panic!("invalid literal"),
    /// };
    /// assert_eq!(*OK.as_inner(), 7);
    /// ```
    try_new_i8,
    i8
);
const_within_constructor!(
    /// Const-capable construction for `i16` carriers.
    try_new_i16,
    i16
);
const_within_constructor!(
    /// Const-capable construction for `i32` carriers.
    ///
    /// Inverted bounds (`MIN > MAX`) fail to compile:
    ///
    /// ```compile_fail
    /// use vs_core::primitive::Within;
    ///
    /// let _ = Within::<10, 5>::try_new_i32(7);
    /// ```
    try_new_i32,
    i32
);
const_within_constructor!(
    /// Const-capable construction for `i64` carriers.
    try_new_i64,
    i64
);
const_within_constructor!(
    /// Const-capable construction for `isize` carriers.
    try_new_isize,
    isize
);
const_within_constructor!(
    /// Const-capable construction for `u8` carriers.
    ///
    /// Over-width bounds on `u8` fail to compile:
    ///
    /// ```compile_fail
    /// use vs_core::primitive::Within;
    ///
    /// let _ = Within::<0, 300>::try_new_u8(1);
    /// ```
    try_new_u8,
    u8
);
const_within_constructor!(
    /// Const-capable construction for `u16` carriers.
    try_new_u16,
    u16
);
const_within_constructor!(
    /// Const-capable construction for `u32` carriers.
    try_new_u32,
    u32
);
const_within_constructor!(
    /// Const-capable construction for `u64` carriers.
    try_new_u64,
    u64
);
const_within_constructor!(
    /// Const-capable construction for `usize` carriers.
    try_new_usize,
    usize
);

verus! {

impl<const MIN: i128, const MAX: i128> Within<MIN, MAX> {
    /// Const-capable construction for `i128` carriers.
    ///
    /// Forces `WithinGate` at compile time and calls `Refined::from_proven`
    /// directly inside `verus!`.
    ///
    /// # Errors
    ///
    /// Returns [`NumericError::OutOfRange`] when `raw` lies outside
    /// `MIN..=MAX`.
    #[inline]
    pub const fn try_new_i128(raw: i128) -> (res: Result<Refined<i128, Self>, NumericError>)
        ensures
            <Self as SpecRule<i128>>::rule_wf(),
            res.is_ok() <==> <Self as SpecRule<i128>>::spec_admits(raw.model()),
            match res {
                Ok(v) => v.model() == raw.model() && <Self as SpecRule<i128>>::spec_carried(
                    v.model(),
                ),
                Err(e) => e == NumericError::OutOfRange { value: raw },
            },
    {
        force_gate::<WithinGate<i128, MIN, MAX>>();
        if raw < MIN || raw > MAX {
            Err(NumericError::OutOfRange { value: raw })
        } else {
            Ok(Refined::from_proven(raw))
        }
    }
}

} // verus!

impl Display for NumericError {
    #[inline]
    fn fmt(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::OutOfRange { value } => {
                write!(formatter, "value {value} not in admissible range")
            }
        }
    }
}

impl core::error::Error for NumericError {}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit unwrap in unit test fixtures"
)]
mod tests {
    use alloc::format;
    use alloc::string::ToString;
    use core::fmt;
    use core::num::NonZeroUsize;

    use super::{
        AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, Not, NotEqualTo,
        Numeric, NumericError, Positive, Within, Xor, numeric_roundtrip,
    };
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Model, Rule, StableModel};

    struct FailingWriter;
    impl fmt::Write for FailingWriter {
        fn write_str(&mut self, _text: &str) -> fmt::Result {
            Err(fmt::Error)
        }
    }

    #[test]
    fn within_admits_bounds_and_rejects_outside() {
        assert_eq!(
            *Refined::<i32, Within<0, 100>>::try_new(0)
                .unwrap()
                .as_inner(),
            0
        );
        assert_eq!(
            *Refined::<i32, Within<0, 100>>::try_new(50)
                .unwrap()
                .as_inner(),
            50
        );
        assert_eq!(
            *Refined::<i32, Within<0, 100>>::try_new(100)
                .unwrap()
                .as_inner(),
            100
        );
        assert_eq!(
            Refined::<i32, Within<0, 100>>::try_new(-1),
            Err(NumericError::OutOfRange { value: -1 }),
        );
        assert_eq!(
            Refined::<i32, Within<0, 100>>::try_new(101),
            Err(NumericError::OutOfRange { value: 101 }),
        );
        assert_eq!(
            *Refined::<i32, Within<7, 7>>::try_new(7).unwrap().as_inner(),
            7
        );
    }

    #[test]
    fn one_sided_and_strict_bounds_enforce_exact_boundaries() {
        assert_eq!(
            *Refined::<i32, AtLeast<10>>::try_new(10).unwrap().as_inner(),
            10
        );
        assert_eq!(
            Refined::<i32, AtLeast<10>>::try_new(9),
            Err(NumericError::OutOfRange { value: 9 }),
        );

        assert_eq!(
            *Refined::<i32, AtMost<10>>::try_new(10).unwrap().as_inner(),
            10
        );
        assert_eq!(
            Refined::<i32, AtMost<10>>::try_new(11),
            Err(NumericError::OutOfRange { value: 11 }),
        );

        assert_eq!(
            *Refined::<i32, GreaterThan<10>>::try_new(11)
                .unwrap()
                .as_inner(),
            11
        );
        assert_eq!(
            Refined::<i32, GreaterThan<10>>::try_new(10),
            Err(NumericError::OutOfRange { value: 10 }),
        );

        assert_eq!(
            *Refined::<i32, LessThan<10>>::try_new(9).unwrap().as_inner(),
            9
        );
        assert_eq!(
            Refined::<i32, LessThan<10>>::try_new(10),
            Err(NumericError::OutOfRange { value: 10 }),
        );

        assert_eq!(
            *Refined::<i32, EqualTo<42>>::try_new(42).unwrap().as_inner(),
            42
        );
        assert_eq!(
            Refined::<i32, EqualTo<42>>::try_new(41),
            Err(NumericError::OutOfRange { value: 41 }),
        );
    }

    #[test]
    fn not_xor_and_aliases_match_truth_tables() {
        type Overlap = Xor<Within<0, 10>, Within<5, 15>>;

        assert_eq!(
            *Refined::<i32, Not<EqualTo<42>>>::try_new(7)
                .unwrap()
                .as_inner(),
            7
        );
        assert_eq!(
            Refined::<i32, Not<EqualTo<42>>>::try_new(42),
            Err(NumericError::OutOfRange { value: 42 }),
        );

        assert_eq!(
            *Refined::<i32, NotEqualTo<-1>>::try_new(0)
                .unwrap()
                .as_inner(),
            0
        );
        assert_eq!(
            Refined::<i32, NotEqualTo<-1>>::try_new(-1),
            Err(NumericError::OutOfRange { value: -1 }),
        );

        assert_eq!(
            *Refined::<i32, NonZero>::try_new(-3).unwrap().as_inner(),
            -3
        );
        assert_eq!(
            Refined::<i32, NonZero>::try_new(0),
            Err(NumericError::OutOfRange { value: 0 }),
        );

        assert_eq!(*Refined::<i32, Positive>::try_new(1).unwrap().as_inner(), 1);
        assert_eq!(
            Refined::<i32, Positive>::try_new(0),
            Err(NumericError::OutOfRange { value: 0 }),
        );

        assert_eq!(
            *Refined::<i32, Negative>::try_new(-1).unwrap().as_inner(),
            -1
        );
        assert_eq!(
            Refined::<i32, Negative>::try_new(0),
            Err(NumericError::OutOfRange { value: 0 }),
        );

        // Xor truth table: (T,F)->Ok, (F,T)->Ok, (T,T)->Err, (F,F)->Err.
        assert_eq!(*Refined::<i32, Overlap>::try_new(2).unwrap().as_inner(), 2);
        assert_eq!(
            *Refined::<i32, Overlap>::try_new(12).unwrap().as_inner(),
            12
        );
        assert_eq!(
            Refined::<i32, Overlap>::try_new(7),
            Err(NumericError::OutOfRange { value: 7 }),
        );
        assert_eq!(
            Refined::<i32, Overlap>::try_new(20),
            Err(NumericError::OutOfRange { value: 20 }),
        );
    }

    #[test]
    fn non_zero_usize_carrier_bounds_and_conversions() {
        assert_eq!(<NonZeroUsize as Numeric>::NATIVE_MIN, 1);
        assert_eq!(
            <NonZeroUsize as Numeric>::NATIVE_MAX,
            i128::try_from(usize::MAX).unwrap()
        );

        let one = NonZeroUsize::new(1).unwrap();
        let thousand = NonZeroUsize::new(1000).unwrap();
        let over = NonZeroUsize::new(1001).unwrap();

        assert_eq!(one.into_i128(), 1);
        assert_eq!(numeric_roundtrip(thousand), Ok(thousand));
        assert_eq!(NonZeroUsize::from_i128(1), Ok(one));
        assert_eq!(
            NonZeroUsize::from_i128(0),
            Err(NumericError::OutOfRange { value: 0 }),
        );
        assert_eq!(
            NonZeroUsize::from_i128(-1),
            Err(NumericError::OutOfRange { value: -1 }),
        );
        assert_eq!(
            NonZeroUsize::from_i128(i128::MAX),
            Err(NumericError::OutOfRange { value: i128::MAX }),
        );

        let r1: Refined<NonZeroUsize, Within<1, 1000>> = Refined::try_new(one).unwrap();
        let r2: Refined<NonZeroUsize, Within<1, 1000>> = Refined::try_new(thousand).unwrap();
        assert_eq!(r1.as_inner().get(), 1);
        assert_eq!(r2.as_inner().get(), 1000);
        assert_eq!(
            Refined::<NonZeroUsize, Within<1, 1000>>::try_new(over),
            Err(NumericError::OutOfRange { value: 1001 }),
        );
    }

    fn check_carrier_roundtrip<T: Numeric + Copy + core::fmt::Debug + PartialEq>(sample: T) {
        let widened = sample.into_i128();
        assert_eq!(sample.to_i128(), widened);
        assert_eq!(T::from_i128(widened), Ok(sample));
        assert_eq!(numeric_roundtrip(sample), Ok(sample));
    }

    fn check_carrier_overflow<T: Numeric + core::fmt::Debug + PartialEq>(oob: i128) {
        assert_eq!(
            T::from_i128(oob),
            Err(NumericError::OutOfRange { value: oob })
        );
    }

    #[test]
    fn all_standard_integer_carriers_implement_numeric_and_within() {
        check_carrier_roundtrip(42_i8);
        check_carrier_overflow::<i8>(200);
        check_carrier_roundtrip(42_i16);
        check_carrier_overflow::<i16>(100_000);
        check_carrier_roundtrip(42_i32);
        check_carrier_overflow::<i32>(i128::from(i32::MAX) + 1);
        check_carrier_roundtrip(42_i64);
        check_carrier_overflow::<i64>(i128::from(i64::MAX) + 1);
        check_carrier_roundtrip(42_i128);
        check_carrier_roundtrip(42_isize);
        check_carrier_overflow::<isize>(i128::MAX);
        check_carrier_roundtrip(42_u8);
        check_carrier_overflow::<u8>(300);
        check_carrier_roundtrip(42_u16);
        check_carrier_overflow::<u16>(70_000);
        check_carrier_roundtrip(42_u32);
        check_carrier_overflow::<u32>(-1);
        check_carrier_roundtrip(42_u64);
        check_carrier_overflow::<u64>(-1);
        check_carrier_roundtrip(42_usize);
        check_carrier_overflow::<usize>(-1);

        assert_eq!(
            *Refined::<i8, Within<-100, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<i16, Within<-100, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<i64, Within<-100, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<i128, Within<-100, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<isize, Within<-100, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<u8, Within<0, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<u16, Within<0, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<u32, Within<0, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<u64, Within<0, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            *Refined::<usize, Within<0, 100>>::try_new(42)
                .unwrap()
                .as_inner(),
            42
        );
        assert_eq!(
            Refined::<usize, Within<0, 100>>::try_new(200),
            Err(NumericError::OutOfRange { value: 200 }),
        );
        assert_eq!(
            Refined::<isize, Within<-100, 100>>::try_new(200),
            Err(NumericError::OutOfRange { value: 200 }),
        );
    }

    #[test]
    fn const_within_constructors_cover_signed_carriers() {
        const C_I8: Refined<i8, Within<-10, 10>> = match Within::<-10, 10>::try_new_i8(7) {
            Ok(v) => v,
            Err(_) => panic!("valid"),
        };
        assert_eq!(*C_I8.as_inner(), 7);
        assert_eq!(*Within::<-10, 10>::try_new_i8(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<-10, 10>::try_new_i8(-11),
            Err(NumericError::OutOfRange { value: -11 })
        );
        assert_eq!(
            Within::<-10, 10>::try_new_i8(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<-10, 10>::try_new_i16(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<-10, 10>::try_new_i16(-11),
            Err(NumericError::OutOfRange { value: -11 })
        );
        assert_eq!(
            Within::<-10, 10>::try_new_i16(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<-10, 10>::try_new_i32(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<-10, 10>::try_new_i32(-11),
            Err(NumericError::OutOfRange { value: -11 })
        );
        assert_eq!(
            Within::<-10, 10>::try_new_i32(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<-10, 10>::try_new_i64(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<-10, 10>::try_new_i64(-11),
            Err(NumericError::OutOfRange { value: -11 })
        );
        assert_eq!(
            Within::<-10, 10>::try_new_i64(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<-10, 10>::try_new_i128(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<-10, 10>::try_new_i128(-11),
            Err(NumericError::OutOfRange { value: -11 })
        );
        assert_eq!(
            Within::<-10, 10>::try_new_i128(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<-10, 10>::try_new_isize(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<-10, 10>::try_new_isize(-11),
            Err(NumericError::OutOfRange { value: -11 })
        );
        assert_eq!(
            Within::<-10, 10>::try_new_isize(11),
            Err(NumericError::OutOfRange { value: 11 })
        );
    }

    #[test]
    fn const_within_constructors_cover_unsigned_carriers() {
        assert_eq!(*Within::<1, 10>::try_new_u8(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<1, 10>::try_new_u8(0),
            Err(NumericError::OutOfRange { value: 0 })
        );
        assert_eq!(
            Within::<1, 10>::try_new_u8(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<1, 10>::try_new_u16(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<1, 10>::try_new_u16(0),
            Err(NumericError::OutOfRange { value: 0 })
        );
        assert_eq!(
            Within::<1, 10>::try_new_u16(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<1, 10>::try_new_u32(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<1, 10>::try_new_u32(0),
            Err(NumericError::OutOfRange { value: 0 })
        );
        assert_eq!(
            Within::<1, 10>::try_new_u32(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<1, 10>::try_new_u64(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<1, 10>::try_new_u64(0),
            Err(NumericError::OutOfRange { value: 0 })
        );
        assert_eq!(
            Within::<1, 10>::try_new_u64(11),
            Err(NumericError::OutOfRange { value: 11 })
        );

        assert_eq!(*Within::<1, 10>::try_new_usize(7).unwrap().as_inner(), 7);
        assert_eq!(
            Within::<1, 10>::try_new_usize(0),
            Err(NumericError::OutOfRange { value: 0 })
        );
        assert_eq!(
            Within::<1, 10>::try_new_usize(11),
            Err(NumericError::OutOfRange { value: 11 })
        );
    }

    #[test]
    fn numeric_error_debug_display_and_traits() {
        fn assert_error_and_model<E: core::error::Error + Model + StableModel>() {}
        assert_error_and_model::<NumericError>();

        let error = NumericError::OutOfRange { value: -5 };
        assert_eq!(format!("{error:?}"), "OutOfRange { value: -5 }");
        assert_eq!(error.to_string(), "value -5 not in admissible range");
        assert!(<Within<0, 10> as Rule<i32>>::accepts(5));
        assert!(!<Within<0, 10> as Rule<i32>>::accepts(11));

        let mut writer = FailingWriter;
        let result = fmt::write(&mut writer, format_args!("{error}"));
        assert_eq!(result, Err(fmt::Error));
    }
}
