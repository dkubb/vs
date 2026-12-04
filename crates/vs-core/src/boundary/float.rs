//! Layer 4 IEEE-754 floating-point boundary rules, schema reflection, serde
//! codecs, and constructive property generators (`ARC-L4-02`, `ARC-MIG-01`,
//! `VS-CORE-06`, `VS-PRIM-02`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`).
//!
//! Floats sit outside the integer-widening regime of [`crate::primitive::numeric`].
//! This unconditional Layer 4 module supplies four pure-filter rules over
//! `f32` and `f64`:
//!
//! - [`NotNan`]: forbid `NaN`, admit every finite float and `±inf`.
//! - [`NotInfinite`]: forbid `±inf`, admit every finite float and `NaN`.
//! - [`Finite`]: nominal newtype composing `And<NotNan, NotInfinite>` with a
//!   flat [`FloatError`] surface; forbids `NaN` and `±inf`, admitting every
//!   finite float.
//! - [`InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>`]:
//!   inclusive rational-encoded closed range (`float_range!` target), rejecting
//!   non-positive denominators and inverted ranges at compile time via sealed
//!   [`FloatRangeGate`] using overflow-free `i128` cross-multiplication.
//!
//! # Verification and Float TCB Posture (`VS-TCB-01`)
//!
//! Non-NaN, finiteness, infinity, canonical-zero, and bit-level total-order
//! range checks reuse Layer 1 [`crate::primitive::float_bits`] directly and are
//! Verus-verified alongside `SchemaRule::lemma_schema_exact`, `PureFilter`, and
//! sealed `Implies` edges. Only the minimal IEEE-754 hardware bridges
//! (`f32 -> f64` widening class/range preservation, rational `(num as F) / (den as F)`
//! monotonicity/finiteness, sealed const `Gate::VALID` assertions, `serde`
//! adapters, and `proptest` generators) sit in the Layer 4 Float TCB
//! (`docs/verification.md` §3). Zero `Refined::from_proven` calls exist in this
//! module.
//!
//! # Serialization and Round-Trip Equivalence (`VS-CORE-06`)
//!
//! - **JSON (`serde_json`)**: JSON cannot represent `NaN` or `±inf`. Use
//!   [`Finite`] (or [`InClosedRange`]) for JSON-facing float fields, and enable
//!   `serde_json`'s `float_roundtrip` feature when bit-exact `f64` recovery is
//!   required across precision-sensitive values (such as `1e23` or subnormals).
//! - **Non-finite rules (`NotNan`, `NotInfinite`)**: round-trip unconditionally
//!   only over formats that encode IEEE-754 `±inf` / `NaN` directly (for
//!   example, binary IEEE-754 codecs). Because `NaN != NaN` under `PartialEq`,
//!   round-trip equivalence for [`NotInfinite`] is defined by `f64::total_cmp`
//!   / IEEE-754 bit equivalence (`to_bits()`).
//!
//! # Compile-Time Gate Checks with Positive Controls (`VS-PRIM-02`)
//!
//! Valid [`InClosedRange`] bounds and valid narrow-to-wide `weaken` edges
//! compile and accept boundary values:
//!
//! ```
//! use vs_core::{Finite, InClosedRange, NotInfinite, NotNan, Refined};
//!
//! let unit: Refined<f64, InClosedRange<0, 1, 1, 1>> = Refined::try_new(0.5_f64).unwrap();
//! let wider: Refined<f64, InClosedRange<-1, 1, 2, 1>> = unit.weaken();
//! let finite: Refined<f64, Finite> = wider.weaken();
//! let non_nan: Refined<f64, NotNan> = finite.weaken();
//! let non_inf: Refined<f64, NotInfinite> = finite.weaken();
//! assert_eq!(*non_nan.as_inner(), 0.5_f64);
//! assert_eq!(*non_inf.as_inner(), 0.5_f64);
//! ```
//!
//! Zero lower denominator fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let _ = Refined::<f64, InClosedRange<0, 0, 1, 1>>::try_new(0.5_f64);
//! ```
//!
//! Zero upper denominator fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let _ = Refined::<f64, InClosedRange<0, 1, 1, 0>>::try_new(0.5_f64);
//! ```
//!
//! Negative lower denominator fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let _ = Refined::<f64, InClosedRange<0, -1, 1, 1>>::try_new(0.5_f64);
//! ```
//!
//! Negative upper denominator fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let _ = Refined::<f64, InClosedRange<0, 1, 1, -1>>::try_new(0.5_f64);
//! ```
//!
//! Inverted rational range (`2/1 > 1/1`) fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let _ = Refined::<f64, InClosedRange<2, 1, 1, 1>>::try_new(1.5_f64);
//! ```
//!
//! Inverted fractional range (`1/2 > 1/3`) fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let _ = Refined::<f64, InClosedRange<1, 2, 1, 3>>::try_new(0.4_f64);
//! ```
//!
//! Widening into a narrower [`InClosedRange`] fails at compile time (`E0080`):
//!
//! ```compile_fail
//! use vs_core::{InClosedRange, Refined};
//!
//! let wide: Refined<f64, InClosedRange<0, 1, 2, 1>> = Refined::try_new(1.0_f64).unwrap();
//! let _narrow: Refined<f64, InClosedRange<0, 1, 1, 1>> = wide.weaken();
//! ```
//!
//! External crates cannot implement the sealed [`Float`] trait:
//!
//! ```compile_fail
//! use vs_core::{Float, Model, SchemaValue, StableModel};
//!
//! #[derive(Clone, Copy, PartialEq, PartialOrd)]
//! struct FakeFloat(f64);
//! impl Model for FakeFloat { type M = u64; }
//! impl StableModel for FakeFloat {}
//! impl SchemaValue for FakeFloat {}
//! impl Float for FakeFloat {
//!     const FINITE_MAX: f64 = f64::MAX;
//!     const FINITE_MAX_BITS: u64 = 0x7fef_ffff_ffff_ffff;
//!     const NEG_FINITE_MAX_BITS: u64 = 0xffef_ffff_ffff_ffff;
//!     fn into_f64(self) -> f64 { self.0 }
//!     fn float_is_nan(self) -> bool { self.0.is_nan() }
//!     fn float_is_infinite(self) -> bool { self.0.is_infinite() }
//!     fn from_ratio(num: i64, den: i64) -> Self { Self((num as f64) / (den as f64)) }
//! }
//! ```

use crate::algebra::schema::{Schema, SchemaRule, SchemaValue};
#[cfg(verus_only)]
use crate::algebra::schema::{SpecFloatInterval, SpecScalarInterval, SpecSchema, SpecSchemaValue};
use crate::composition::And;
use crate::kernel::laws::{Implies, PureFilter, unwrap_proved_some};
use crate::kernel::sealed::{EdgeSealed, PureSealed};
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedClone};
use crate::primitive::float_bits::{
    NonNanCanonicalF64, canonicalize_bits, is_infinite_bits, is_non_nan_bits, total_order_key,
};
#[cfg(verus_only)]
use crate::primitive::float_bits::{
    spec_canonicalize_bits, spec_is_canonical_non_nan_bits, spec_is_finite_bits,
    spec_is_infinite_bits, spec_is_non_nan_bits, spec_total_order_key,
};
use crate::trusted_std::{
    AlwaysValidGate, Gate, f64_from_bits_exec, f64_to_bits_exec, force_gate, sealed::GateSealed,
};
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;

verus! {

/// Exact IEEE-754 binary64 bit pattern for `-inf` (`f64::NEG_INFINITY`).
pub const NEG_INF_BITS: u64 = 0xfff0_0000_0000_0000;

/// Exact IEEE-754 binary64 bit pattern for `+inf` (`f64::INFINITY`).
pub const POS_INF_BITS: u64 = 0x7ff0_0000_0000_0000;

/// Exact IEEE-754 binary64 bit pattern for `-f64::MAX`.
pub const NEG_F64_MAX_BITS: u64 = 0xffef_ffff_ffff_ffff;

/// Exact IEEE-754 binary64 bit pattern for `f64::MAX`.
pub const POS_F64_MAX_BITS: u64 = 0x7fef_ffff_ffff_ffff;

/// Exact IEEE-754 binary64 bit pattern for `-f64::from(f32::MAX)`.
pub const NEG_F32_MAX_F64_BITS: u64 = 0xc7ef_ffff_e000_0000;

/// Exact IEEE-754 binary64 bit pattern for `f64::from(f32::MAX)`.
pub const POS_F32_MAX_F64_BITS: u64 = 0x47ef_ffff_e000_0000;

// ─── Pure-Verus bit-vector lemmas over Layer 1 `float_bits` ─────────────────
/// Proves that `[-inf, +inf]` has canonical ordered endpoints and denotes
/// every non-NaN IEEE-754 binary64 bit pattern.
pub proof fn lemma_not_nan_iff_in_inf_interval(bits: u64)
    ensures
        spec_is_canonical_non_nan_bits(NEG_INF_BITS),
        spec_is_canonical_non_nan_bits(POS_INF_BITS),
        spec_total_order_key(NEG_INF_BITS) <= spec_total_order_key(POS_INF_BITS),
        spec_is_non_nan_bits(bits) ==> (spec_total_order_key(NEG_INF_BITS) <= spec_total_order_key(
            spec_canonicalize_bits(bits),
        ) && spec_total_order_key(spec_canonicalize_bits(bits)) <= spec_total_order_key(
            POS_INF_BITS,
        )),
{
    assert(((0xfff0_0000_0000_0000u64 & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (
    0xfff0_0000_0000_0000u64 & 0x000f_ffff_ffff_ffffu64) == 0u64) && ((0xfff0_0000_0000_0000u64
        & 0x8000_0000_0000_0000u64) != 0u64) && ((0x7ff0_0000_0000_0000u64
        & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (0x7ff0_0000_0000_0000u64
        & 0x000f_ffff_ffff_ffffu64) == 0u64) && ((0x7ff0_0000_0000_0000u64
        & 0x8000_0000_0000_0000u64) == 0u64) && (!0xfff0_0000_0000_0000u64 <= (
    0x7ff0_0000_0000_0000u64 ^ 0x8000_0000_0000_0000u64))) by (bit_vector);
    assert(((bits & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (bits
        & 0x000f_ffff_ffff_ffffu64) == 0u64) ==> ({
        let c = if bits == 0x8000_0000_0000_0000u64 {
            0u64
        } else {
            bits
        };
        let k = if (c & 0x8000_0000_0000_0000u64) != 0u64 {
            !c
        } else {
            c ^ 0x8000_0000_0000_0000u64
        };
        !0xfff0_0000_0000_0000u64 <= k && k <= (0x7ff0_0000_0000_0000u64 ^ 0x8000_0000_0000_0000u64)
    })) by (bit_vector);
}

/// Proves that `spec_is_finite_bits(bits)` is equivalent to
/// `spec_is_non_nan_bits(bits) && !spec_is_infinite_bits(bits)`.
pub proof fn lemma_finite_iff_non_nan_and_not_infinite(bits: u64)
    ensures
        spec_is_finite_bits(bits) <==> (spec_is_non_nan_bits(bits) && !spec_is_infinite_bits(bits)),
{
    assert(((bits & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64) <==> (((bits
        & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (bits & 0x000f_ffff_ffff_ffffu64)
        == 0u64) && !((bits & 0x7ff0_0000_0000_0000u64) == 0x7ff0_0000_0000_0000u64 && (bits
        & 0x000f_ffff_ffff_ffffu64) == 0u64))) by (bit_vector);
}

/// Proves that `[-f64::MAX, +f64::MAX]` has canonical ordered endpoints and
/// denotes exactly the finite IEEE-754 binary64 bit patterns.
pub proof fn lemma_f64_finite_iff_in_max_interval(bits: u64)
    ensures
        spec_is_canonical_non_nan_bits(NEG_F64_MAX_BITS),
        spec_is_canonical_non_nan_bits(POS_F64_MAX_BITS),
        spec_total_order_key(NEG_F64_MAX_BITS) <= spec_total_order_key(POS_F64_MAX_BITS),
        spec_is_finite_bits(bits) <==> (spec_is_non_nan_bits(bits) && spec_total_order_key(
            NEG_F64_MAX_BITS,
        ) <= spec_total_order_key(spec_canonicalize_bits(bits)) && spec_total_order_key(
            spec_canonicalize_bits(bits),
        ) <= spec_total_order_key(POS_F64_MAX_BITS)),
{
    assert(((0xffef_ffff_ffff_ffffu64 & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (
    0xffef_ffff_ffff_ffffu64 & 0x000f_ffff_ffff_ffffu64) == 0u64) && ((0xffef_ffff_ffff_ffffu64
        & 0x8000_0000_0000_0000u64) != 0u64) && ((0x7fef_ffff_ffff_ffffu64
        & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (0x7fef_ffff_ffff_ffffu64
        & 0x000f_ffff_ffff_ffffu64) == 0u64) && ((0x7fef_ffff_ffff_ffffu64
        & 0x8000_0000_0000_0000u64) == 0u64) && (!0xffef_ffff_ffff_ffffu64 <= (
    0x7fef_ffff_ffff_ffffu64 ^ 0x8000_0000_0000_0000u64))) by (bit_vector);
    assert(((bits & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64) <==> ({
        let non_nan = (bits & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (bits
            & 0x000f_ffff_ffff_ffffu64) == 0u64;
        let c = if bits == 0x8000_0000_0000_0000u64 {
            0u64
        } else {
            bits
        };
        let k = if (c & 0x8000_0000_0000_0000u64) != 0u64 {
            !c
        } else {
            c ^ 0x8000_0000_0000_0000u64
        };
        non_nan && !0xffef_ffff_ffff_ffffu64 <= k && k <= (0x7fef_ffff_ffff_ffffu64
            ^ 0x8000_0000_0000_0000u64)
    })) by (bit_vector);
}

/// Proves that `[-f32::MAX, +f32::MAX]` widened to `f64` has canonical ordered
/// endpoints.
pub proof fn lemma_f32_max_bits_valid()
    ensures
        spec_is_canonical_non_nan_bits(NEG_F32_MAX_F64_BITS),
        spec_is_canonical_non_nan_bits(POS_F32_MAX_F64_BITS),
        spec_total_order_key(NEG_F32_MAX_F64_BITS) <= spec_total_order_key(POS_F32_MAX_F64_BITS),
{
    assert(((0xc7ef_ffff_e000_0000u64 & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (
    0xc7ef_ffff_e000_0000u64 & 0x000f_ffff_ffff_ffffu64) == 0u64) && ((0xc7ef_ffff_e000_0000u64
        & 0x8000_0000_0000_0000u64) != 0u64) && ((0x47ef_ffff_e000_0000u64
        & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64 || (0x47ef_ffff_e000_0000u64
        & 0x000f_ffff_ffff_ffffu64) == 0u64) && ((0x47ef_ffff_e000_0000u64
        & 0x8000_0000_0000_0000u64) == 0u64) && (!0xc7ef_ffff_e000_0000u64 <= (
    0x47ef_ffff_e000_0000u64 ^ 0x8000_0000_0000_0000u64))) by (bit_vector);
}

/// Proves that any non-NaN bit pattern lying between two finite `f64` endpoints
/// is itself finite (and therefore non-infinite).
pub proof fn lemma_closed_range_implies_finite(lo_bits: u64, hi_bits: u64, bits: u64)
    requires
        spec_is_finite_bits(lo_bits),
        spec_is_finite_bits(hi_bits),
        spec_is_non_nan_bits(bits),
        spec_total_order_key(spec_canonicalize_bits(lo_bits)) <= spec_total_order_key(
            spec_canonicalize_bits(bits),
        ),
        spec_total_order_key(spec_canonicalize_bits(bits)) <= spec_total_order_key(
            spec_canonicalize_bits(hi_bits),
        ),
    ensures
        spec_is_finite_bits(bits),
        !spec_is_infinite_bits(bits),
{
    lemma_f64_finite_iff_in_max_interval(lo_bits);
    lemma_f64_finite_iff_in_max_interval(hi_bits);
    lemma_f64_finite_iff_in_max_interval(bits);
    lemma_finite_iff_non_nan_and_not_infinite(bits);
}

// ─── Minimal Layer 4 Float TCB hardware bridges (enumerated in verification.md)
/// Uninterpreted specification of IEEE-754 binary32-to-binary64 lossless
/// widening (`f64::from(x: f32)`).
pub uninterp spec fn spec_f32_into_f64_bits(bits: u32) -> u64;

/// Uninterpreted specification of IEEE-754 binary64 rational division
/// `(num as f64) / (den as f64)` for `den > 0`.
pub uninterp spec fn spec_f64_ratio_bits(num: i64, den: i64) -> u64;

/// Uninterpreted specification of IEEE-754 binary32 rational division
/// `f64::from((num as f32) / (den as f32))` for `den > 0`.
pub uninterp spec fn spec_f32_ratio_f64_bits(num: i64, den: i64) -> u64;

/// Layer 4 Float TCB bridge: lossless `f32 -> f64` widening.
#[verifier::external_body]
#[inline]
fn f32_into_f64_exec(value: f32) -> (out: f64)
    ensures
        out.model() == spec_f32_into_f64_bits(value.model()),
{
    f64::from(value)
}

/// Layer 4 Float TCB bridge: every finite `f32` widens into
/// `[-f32::MAX, +f32::MAX]` in `f64`, while `±inf` widens outside that range
/// and `NaN` widens to `NaN`.
#[verifier::external_body]
proof fn lemma_f32_finite_range(bits: u32)
    ensures
        spec_is_finite_bits(spec_f32_into_f64_bits(bits)) <==> (spec_is_non_nan_bits(
            spec_f32_into_f64_bits(bits),
        ) && spec_total_order_key(NEG_F32_MAX_F64_BITS) <= spec_total_order_key(
            spec_canonicalize_bits(spec_f32_into_f64_bits(bits)),
        ) && spec_total_order_key(spec_canonicalize_bits(spec_f32_into_f64_bits(bits)))
            <= spec_total_order_key(POS_F32_MAX_F64_BITS)),
{
}

/// Layer 4 Float TCB bridge: `(num as f64) / (den as f64)` for `den > 0`.
#[verifier::external_body]
#[expect(
    clippy::as_conversions,
    clippy::cast_precision_loss,
    reason = "Layer 4 Float TCB: IEEE-754 rational endpoint lift for i64 const generics"
)]
#[inline]
fn f64_from_ratio_exec(num: i64, den: i64) -> (out: f64)
    requires
        den > 0,
    ensures
        out.model() == spec_f64_ratio_bits(num, den),
{
    (num as f64) / (den as f64)
}

/// Layer 4 Float TCB bridge: `(num as f32) / (den as f32)` for `den > 0`.
#[verifier::external_body]
#[expect(
    clippy::as_conversions,
    clippy::cast_precision_loss,
    reason = "Layer 4 Float TCB: IEEE-754 rational endpoint lift for i64 const generics"
)]
#[inline]
fn f32_from_ratio_exec(num: i64, den: i64) -> (out: f32)
    requires
        den > 0,
    ensures
        spec_f32_into_f64_bits(out.model()) == spec_f32_ratio_f64_bits(num, den),
{
    (num as f32) / (den as f32)
}

/// Layer 4 Float TCB bridge: IEEE-754 round-to-nearest-even division of `i64`
/// numerators by positive `i64` denominators yields finite values and is
/// monotone with respect to exact rational order.
#[verifier::external_body]
proof fn lemma_f64_ratio_ordered(n1: i64, d1: i64, n2: i64, d2: i64)
    requires
        d1 > 0,
        d2 > 0,
        (n1 as int) * (d2 as int) <= (n2 as int) * (d1 as int),
    ensures
        spec_is_finite_bits(spec_f64_ratio_bits(n1, d1)),
        spec_is_finite_bits(spec_f64_ratio_bits(n2, d2)),
        spec_is_non_nan_bits(spec_f64_ratio_bits(n1, d1)),
        spec_is_non_nan_bits(spec_f64_ratio_bits(n2, d2)),
        spec_total_order_key(spec_canonicalize_bits(spec_f64_ratio_bits(n1, d1)))
            <= spec_total_order_key(spec_canonicalize_bits(spec_f64_ratio_bits(n2, d2))),
{
}

/// Layer 4 Float TCB bridge: binary32 analogue of [`lemma_f64_ratio_ordered`],
/// widened losslessly to `f64` bits.
#[verifier::external_body]
proof fn lemma_f32_ratio_ordered(n1: i64, d1: i64, n2: i64, d2: i64)
    requires
        d1 > 0,
        d2 > 0,
        (n1 as int) * (d2 as int) <= (n2 as int) * (d1 as int),
    ensures
        spec_is_finite_bits(spec_f32_ratio_f64_bits(n1, d1)),
        spec_is_finite_bits(spec_f32_ratio_f64_bits(n2, d2)),
        spec_is_non_nan_bits(spec_f32_ratio_f64_bits(n1, d1)),
        spec_is_non_nan_bits(spec_f32_ratio_f64_bits(n2, d2)),
        spec_total_order_key(spec_canonicalize_bits(spec_f32_ratio_f64_bits(n1, d1)))
            <= spec_total_order_key(spec_canonicalize_bits(spec_f32_ratio_f64_bits(n2, d2))),
{
}

// ─── `SchemaValue` for `f32` (lossless widening into `SpecSchemaValue::Float`)
impl SchemaValue for f32 {
    open spec fn to_schema_val(v: u32) -> SpecSchemaValue {
        SpecSchemaValue::Float(spec_f32_into_f64_bits(v))
    }
}

// ─── Sealed `Float` carrier trait (`f32` and `f64`) ──────────────────────────
mod sealed {
    pub trait FloatSealed {

    }

    impl FloatSealed for f32 {

    }

    impl FloatSealed for f64 {

    }

}

/// Sealed IEEE-754 floating-point carrier trait (`f32` and `f64`) shared by
/// every rule in [`crate::boundary::float`] (`ARC-L4-02`, `VS-PRIM-02`).
///
/// Sealed against external implementors so future float widths can be added
/// without breaking downstream code. Classification methods are prefixed
/// `float_*` so trait dispatch never collides with inherent `f32`/`f64`
/// methods.
pub trait Float: Copy + PartialOrd + StableModel + SchemaValue + 'static + sealed::FloatSealed {
    /// Largest finite value of `Self`, widened losslessly to `f64`.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Float;
    ///
    /// assert_eq!(<f64 as Float>::FINITE_MAX, f64::MAX);
    /// assert_eq!(<f32 as Float>::FINITE_MAX, f64::from(f32::MAX));
    /// ```
    const FINITE_MAX: f64;

    /// Exact IEEE-754 `u64` bit pattern of [`Self::FINITE_MAX`].
    const FINITE_MAX_BITS: u64;

    /// Exact IEEE-754 `u64` bit pattern of `-Self::FINITE_MAX`.
    const NEG_FINITE_MAX_BITS: u64;

    /// Specification: lossless widening of `raw` (`Self::M`) into IEEE-754
    /// `f64` bits.
    spec fn spec_into_f64_bits(raw: Self::M) -> u64;

    /// Specification: IEEE-754 `f64` bit pattern of `Self::from_ratio(num, den)`.
    spec fn spec_ratio_f64_bits(num: i64, den: i64) -> u64;

    /// Connects `SchemaValue::to_schema_val` to [`Self::spec_into_f64_bits`].
    proof fn lemma_schema_val(v: Self::M)
        ensures
            Self::to_schema_val(v) == SpecSchemaValue::Float(Self::spec_into_f64_bits(v)),
    ;

    /// Proves `FINITE_MAX_BITS` and `NEG_FINITE_MAX_BITS` are canonical non-NaN
    /// and properly ordered.
    proof fn lemma_finite_max_bits_valid()
        ensures
            spec_is_canonical_non_nan_bits(Self::NEG_FINITE_MAX_BITS),
            spec_is_canonical_non_nan_bits(Self::FINITE_MAX_BITS),
            spec_total_order_key(Self::NEG_FINITE_MAX_BITS) <= spec_total_order_key(
                Self::FINITE_MAX_BITS,
            ),
    ;

    /// Proves that `spec_is_finite_bits` agrees with the carrier's closed
    /// `[-FINITE_MAX, +FINITE_MAX]` float schema interval.
    proof fn lemma_finite_iff_in_finite_max_interval(v: Self::M)
        ensures
            spec_is_finite_bits(Self::spec_into_f64_bits(v)) <==> (spec_is_non_nan_bits(
                Self::spec_into_f64_bits(v),
            ) && spec_total_order_key(Self::NEG_FINITE_MAX_BITS) <= spec_total_order_key(
                spec_canonicalize_bits(Self::spec_into_f64_bits(v)),
            ) && spec_total_order_key(spec_canonicalize_bits(Self::spec_into_f64_bits(v)))
                <= spec_total_order_key(Self::FINITE_MAX_BITS)),
    ;

    /// Proves that positive-denominator ordered rationals lift to finite,
    /// non-inverted `f64` bit patterns.
    proof fn lemma_ratio_bounds_ordered(n1: i64, d1: i64, n2: i64, d2: i64)
        requires
            d1 > 0,
            d2 > 0,
            (n1 as int) * (d2 as int) <= (n2 as int) * (d1 as int),
        ensures
            spec_is_finite_bits(Self::spec_ratio_f64_bits(n1, d1)),
            spec_is_finite_bits(Self::spec_ratio_f64_bits(n2, d2)),
            spec_is_non_nan_bits(Self::spec_ratio_f64_bits(n1, d1)),
            spec_is_non_nan_bits(Self::spec_ratio_f64_bits(n2, d2)),
            spec_total_order_key(spec_canonicalize_bits(Self::spec_ratio_f64_bits(n1, d1)))
                <= spec_total_order_key(spec_canonicalize_bits(Self::spec_ratio_f64_bits(n2, d2))),
    ;

    /// Widen `self` losslessly into `f64`.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Float;
    ///
    /// assert_eq!(<f64 as Float>::into_f64(1.5_f64), 1.5_f64);
    /// assert_eq!(<f32 as Float>::into_f64(0.25_f32), 0.25_f64);
    /// ```
    fn into_f64(self) -> (out: f64)
        ensures
            out.model() == Self::spec_into_f64_bits(self.model()),
    ;

    /// `true` iff `self` is IEEE-754 `NaN`.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Float;
    ///
    /// assert!(<f64 as Float>::float_is_nan(f64::NAN));
    /// assert!(!<f64 as Float>::float_is_nan(0.0_f64));
    /// assert!(!<f32 as Float>::float_is_nan(f32::INFINITY));
    /// ```
    #[inline]
    fn float_is_nan(self) -> (nan: bool)
        ensures
            nan == !spec_is_non_nan_bits(Self::spec_into_f64_bits(self.model())),
    {
        !is_non_nan_bits(f64_to_bits_exec(self.into_f64()))
    }

    /// `true` iff `self` is IEEE-754 `+inf` or `-inf`.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Float;
    ///
    /// assert!(<f64 as Float>::float_is_infinite(f64::INFINITY));
    /// assert!(<f64 as Float>::float_is_infinite(f64::NEG_INFINITY));
    /// assert!(!<f64 as Float>::float_is_infinite(0.0_f64));
    /// ```
    #[inline]
    fn float_is_infinite(self) -> (inf: bool)
        ensures
            inf == spec_is_infinite_bits(Self::spec_into_f64_bits(self.model())),
    {
        is_infinite_bits(f64_to_bits_exec(self.into_f64()))
    }

    /// Lift `(num, den)` (`den > 0`) into `Self` via IEEE-754 division.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Float;
    ///
    /// assert_eq!(<f64 as Float>::from_ratio(1, 2), 0.5_f64);
    /// assert_eq!(<f32 as Float>::from_ratio(-1, 4), -0.25_f32);
    /// ```
    fn from_ratio(num: i64, den: i64) -> (out: Self)
        requires
            den > 0,
        ensures
            Self::spec_into_f64_bits(out.model()) == Self::spec_ratio_f64_bits(num, den),
    ;
}

impl Float for f32 {
    #[verifier::external_body]
    const FINITE_MAX: f64 = f64_from_bits_exec(POS_F32_MAX_F64_BITS);

    const FINITE_MAX_BITS: u64 = POS_F32_MAX_F64_BITS;

    const NEG_FINITE_MAX_BITS: u64 = NEG_F32_MAX_F64_BITS;

    open spec fn spec_into_f64_bits(raw: u32) -> u64 {
        spec_f32_into_f64_bits(raw)
    }

    open spec fn spec_ratio_f64_bits(num: i64, den: i64) -> u64 {
        spec_f32_ratio_f64_bits(num, den)
    }

    proof fn lemma_schema_val(_v: u32) {
    }

    proof fn lemma_finite_max_bits_valid() {
        lemma_f32_max_bits_valid();
    }

    proof fn lemma_finite_iff_in_finite_max_interval(v: u32) {
        lemma_f32_finite_range(v);
    }

    proof fn lemma_ratio_bounds_ordered(n1: i64, d1: i64, n2: i64, d2: i64) {
        lemma_f32_ratio_ordered(n1, d1, n2, d2);
    }

    #[inline]
    fn into_f64(self) -> (out: f64) {
        f32_into_f64_exec(self)
    }

    #[inline]
    fn from_ratio(num: i64, den: i64) -> (out: Self) {
        f32_from_ratio_exec(num, den)
    }
}

impl Float for f64 {
    #[verifier::external_body]
    const FINITE_MAX: Self = f64_from_bits_exec(POS_F64_MAX_BITS);

    const FINITE_MAX_BITS: u64 = POS_F64_MAX_BITS;

    const NEG_FINITE_MAX_BITS: u64 = NEG_F64_MAX_BITS;

    open spec fn spec_into_f64_bits(raw: u64) -> u64 {
        raw
    }

    open spec fn spec_ratio_f64_bits(num: i64, den: i64) -> u64 {
        spec_f64_ratio_bits(num, den)
    }

    proof fn lemma_schema_val(_v: u64) {
    }

    proof fn lemma_finite_max_bits_valid() {
        lemma_f64_finite_iff_in_max_interval(POS_F64_MAX_BITS);
    }

    proof fn lemma_finite_iff_in_finite_max_interval(v: u64) {
        lemma_f64_finite_iff_in_max_interval(v);
    }

    proof fn lemma_ratio_bounds_ordered(n1: i64, d1: i64, n2: i64, d2: i64) {
        lemma_f64_ratio_ordered(n1, d1, n2, d2);
    }

    #[inline]
    fn into_f64(self) -> (out: f64) {
        self
    }

    #[inline]
    fn from_ratio(num: i64, den: i64) -> (out: Self) {
        f64_from_ratio_exec(num, den)
    }
}

// ─── Structured Error and Injective Error Model (`VS-CORE-05`) ───────────────
/// Injective Verus specification model of [`FloatError`], preserving exact
/// variant identity and IEEE-754 `u64` bit patterns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FloatErrorModel {
    /// Input was `NaN`.
    IsNan,
    /// Input was `+inf` or `-inf`.
    IsInfinite,
    /// Input fell outside the admissible closed range (`f64` bit pattern).
    OutOfRange {
        /// Exact IEEE-754 `u64` bit pattern of the offending widened `f64`.
        value_bits: u64,
    },
}

/// Structured rejection error shared by all float rules (`VS-CORE-05`,
/// `ARC-L4-02`).
///
/// [`InClosedRange`] configuration errors (non-positive denominator, inverted
/// bounds) are rejected at compile time by [`FloatRangeGate`], so no runtime
/// configuration-error variant exists.
///
/// Only `PartialEq` (not `Eq`) is derived because [`Self::OutOfRange`] carries
/// `f64`. `InClosedRange` rejects `NaN` with [`Self::IsNan`] before checking
/// range bounds, so `OutOfRange.value` is always non-NaN in practice.
#[derive(Debug, Clone, Copy, PartialEq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum FloatError {
    /// Value was IEEE-754 `NaN`.
    IsNan,
    /// Value was IEEE-754 `+inf` or `-inf`.
    IsInfinite,
    /// Value fell outside the admissible closed range.
    ///
    /// Carries the offending value widened losslessly to `f64` (guaranteed
    /// non-NaN because `NaN` surfaces as [`Self::IsNan`] first).
    OutOfRange {
        /// Offending value widened losslessly to `f64` (never `NaN`).
        value: f64,
    },
}

impl Model for FloatError {
    type M = FloatErrorModel;

    open spec fn model(&self) -> FloatErrorModel {
        match *self {
            Self::IsNan => FloatErrorModel::IsNan,
            Self::IsInfinite => FloatErrorModel::IsInfinite,
            Self::OutOfRange { value } => FloatErrorModel::OutOfRange { value_bits: value.model() },
        }
    }
}

impl StableModel for FloatError {

}

impl VerifiedClone for FloatError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

// ─── Sealed Compile-Time Gates for `InClosedRange` ───────────────────────────
/// Sealed compile-time [`Gate`] for [`InClosedRange`] bounds (`ARC-L4-02`,
/// `VS-PRIM-02`).
///
/// Enforces positive denominators and non-inverted rational bounds
/// (`MIN_NUMERATOR / MIN_DENOMINATOR <= MAX_NUMERATOR / MAX_DENOMINATOR`) via
/// overflow-free `i128` cross-multiplication.
pub struct FloatRangeGate<
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
>;

impl<
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> GateSealed for FloatRangeGate<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {

}

impl<
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> Gate for FloatRangeGate<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(MIN_DENOMINATOR > 0, "InClosedRange requires MIN_DENOMINATOR > 0");
        assert!(MAX_DENOMINATOR > 0, "InClosedRange requires MAX_DENOMINATOR > 0");
        // Exact overflow-free cross-multiplication in `i128`:
        // `|i64::MIN| * i64::MAX = 2^126 - 2^63 < 2^127 - 1 = i128::MAX`.
        #[expect(
            clippy::as_conversions,
            reason = "widening i64 -> i128 is lossless and |i64::MIN| * i64::MAX < i128::MAX cannot overflow"
        )]
        let ordered = (MIN_NUMERATOR as i128) * (MAX_DENOMINATOR as i128) <= (MAX_NUMERATOR as i128)
            * (MIN_DENOMINATOR as i128);
        assert!(
            ordered,
            "InClosedRange requires MIN_NUMERATOR/MIN_DENOMINATOR <= MAX_NUMERATOR/MAX_DENOMINATOR",
        );
    };

    open spec fn gate_wf() -> bool {
        MIN_DENOMINATOR > 0 && MAX_DENOMINATOR > 0 && (MIN_NUMERATOR as int) * (
        MAX_DENOMINATOR as int) <= (MAX_NUMERATOR as int) * (MIN_DENOMINATOR as int)
    }
}

/// Sealed compile-time [`Gate`] enforcing rational containment for
/// `InClosedRange<N1, D1, N2, D2> -> InClosedRange<M1, E1, M2, E2>` weakening.
pub struct FloatRangeNarrowGate<
    const N1: i64,
    const D1: i64,
    const N2: i64,
    const D2: i64,
    const M1: i64,
    const E1: i64,
    const M2: i64,
    const E2: i64,
>;

impl<
    const N1: i64,
    const D1: i64,
    const N2: i64,
    const D2: i64,
    const M1: i64,
    const E1: i64,
    const M2: i64,
    const E2: i64,
> GateSealed for FloatRangeNarrowGate<N1, D1, N2, D2, M1, E1, M2, E2> {

}

impl<
    const N1: i64,
    const D1: i64,
    const N2: i64,
    const D2: i64,
    const M1: i64,
    const E1: i64,
    const M2: i64,
    const E2: i64,
> Gate for FloatRangeNarrowGate<N1, D1, N2, D2, M1, E1, M2, E2> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(D1 > 0 && D2 > 0 && E1 > 0 && E2 > 0, "InClosedRange requires denominators > 0");
        #[expect(
            clippy::as_conversions,
            reason = "widening i64 -> i128 is lossless and |i64::MIN| * i64::MAX < i128::MAX cannot overflow"
        )]
        let valid = (N1 as i128) * (D2 as i128) <= (N2 as i128) * (D1 as i128) && (M1 as i128) * (
        E2 as i128) <= (M2 as i128) * (E1 as i128) && (M1 as i128) * (D1 as i128) <= (N1 as i128)
            * (E1 as i128) && (N2 as i128) * (E2 as i128) <= (M2 as i128) * (D2 as i128);
        assert!(
            valid,
            "InClosedRange weaken requires target range [M1/E1, M2/E2] to contain source range [N1/D1, N2/D2]",
        );
    };

    open spec fn gate_wf() -> bool {
        D1 > 0 && D2 > 0 && E1 > 0 && E2 > 0 && (N1 as int) * (D2 as int) <= (N2 as int) * (
        D1 as int) && (M1 as int) * (E2 as int) <= (M2 as int) * (E1 as int) && (M1 as int) * (
        D1 as int) <= (N1 as int) * (E1 as int) && (N2 as int) * (E2 as int) <= (M2 as int) * (
        D2 as int)
    }
}

// ─── Pure-Filter Rules: `NotNan`, `NotInfinite`, `Finite`, `InClosedRange` ───
/// Reject `NaN`; admit every other IEEE-754 float (including `±inf`)
/// (`ARC-L4-02`, `VS-PRIM-02`).
///
/// # Serialization formats without non-finite values (`VS-CORE-06`)
///
/// The admitted set includes `±inf`, which JSON cannot represent: `serde_json`
/// serializes `±inf` as `null`, and this rule's deserializer then rejects
/// `null`. The JSON round-trip law holds only on the finite subset; use
/// [`Finite`] for JSON-facing types.
///
/// # Examples
///
/// ```
/// use vs_core::{FloatError, NotNan, Refined};
///
/// let ok: Refined<f64, NotNan> = Refined::try_new(1.5_f64).unwrap();
/// assert_eq!(*ok.as_inner(), 1.5_f64);
///
/// let inf: Refined<f64, NotNan> = Refined::try_new(f64::INFINITY).unwrap();
/// assert!(inf.as_inner().is_infinite());
///
/// assert_eq!(
///     Refined::<f64, NotNan>::try_new(f64::NAN),
///     Err(FloatError::IsNan),
/// );
/// ```
pub struct NotNan;

impl<F: Float> SpecRule<F> for NotNan {
    type Error = FloatError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: F::M) -> bool {
        spec_is_non_nan_bits(F::spec_into_f64_bits(raw))
    }

    open spec fn spec_canon(raw: F::M) -> F::M {
        raw
    }

    open spec fn spec_carried(val: F::M) -> bool {
        <Self as SpecRule<F>>::spec_admits(val)
    }

    open spec fn spec_error(_raw: F::M) -> FloatErrorModel {
        FloatErrorModel::IsNan
    }

    proof fn lemma_canon_carried(_raw: F::M) {
    }

    proof fn lemma_carried_admits(_val: F::M) {
    }

    proof fn lemma_carried_idempotent(_val: F::M) {
    }
}

impl<F: Float> Rule<F> for NotNan {
    #[inline]
    fn refine(raw: F) -> (res: Result<F, FloatError>) {
        if raw.float_is_nan() {
            return Err(FloatError::IsNan);
        }
        Ok(raw)
    }
}

impl<F: Float> PureSealed<F> for NotNan {

}

impl<F: Float> PureFilter<F> for NotNan {
    proof fn lemma_pure_filter(_x: F::M) {
    }
}

/// Reject `±inf`; admit `NaN` and every finite IEEE-754 float (`ARC-L4-02`,
/// `VS-PRIM-02`).
///
/// # Serialization and Round-Trip Equivalence (`VS-CORE-06`)
///
/// The admitted set includes `NaN`, which JSON cannot represent (`serde_json`
/// serializes `NaN` as `null`, which this rule's deserializer rejects). Over
/// formats capable of encoding IEEE-754 `NaN` (such as binary IEEE-754 codecs),
/// round-trip equivalence is defined via `f64::total_cmp` / `f32::total_cmp`
/// or exact bit equality (`to_bits()`) because `NaN != NaN` under `PartialEq`.
/// For JSON-facing types use [`Finite`].
///
/// `NotInfinite` intentionally does not implement [`SchemaRule`]: its admitted
/// set (finite values plus `NaN`, excluding only `±inf`) cannot be represented
/// as a non-NaN [`crate::FloatInterval`].
///
/// # Examples
///
/// ```
/// use vs_core::{FloatError, NotInfinite, Refined};
///
/// let ok: Refined<f64, NotInfinite> = Refined::try_new(2.5_f64).unwrap();
/// assert_eq!(*ok.as_inner(), 2.5_f64);
///
/// let nan: Refined<f64, NotInfinite> = Refined::try_new(f64::NAN).unwrap();
/// assert!(nan.as_inner().is_nan());
///
/// assert_eq!(
///     Refined::<f64, NotInfinite>::try_new(f64::INFINITY),
///     Err(FloatError::IsInfinite),
/// );
/// ```
pub struct NotInfinite;

impl<F: Float> SpecRule<F> for NotInfinite {
    type Error = FloatError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: F::M) -> bool {
        !spec_is_infinite_bits(F::spec_into_f64_bits(raw))
    }

    open spec fn spec_canon(raw: F::M) -> F::M {
        raw
    }

    open spec fn spec_carried(val: F::M) -> bool {
        <Self as SpecRule<F>>::spec_admits(val)
    }

    open spec fn spec_error(_raw: F::M) -> FloatErrorModel {
        FloatErrorModel::IsInfinite
    }

    proof fn lemma_canon_carried(_raw: F::M) {
    }

    proof fn lemma_carried_admits(_val: F::M) {
    }

    proof fn lemma_carried_idempotent(_val: F::M) {
    }
}

impl<F: Float> Rule<F> for NotInfinite {
    #[inline]
    fn refine(raw: F) -> (res: Result<F, FloatError>) {
        if raw.float_is_infinite() {
            return Err(FloatError::IsInfinite);
        }
        Ok(raw)
    }
}

impl<F: Float> PureSealed<F> for NotInfinite {

}

impl<F: Float> PureFilter<F> for NotInfinite {
    proof fn lemma_pure_filter(_x: F::M) {
    }
}

/// Reject `NaN` and `±inf`; admit every finite IEEE-754 float (`ARC-L4-02`,
/// `VS-PRIM-02`).
///
/// Internally composes `And<NotNan, NotInfinite>` so callers receive a flat
/// [`FloatError`] distinguishing [`FloatError::IsNan`] from
/// [`FloatError::IsInfinite`].
///
/// # JSON Round-Trip (`VS-CORE-06`)
///
/// `Finite`'s carried set matches the JSON-representable IEEE-754 subset. For
/// bit-exact `f64` round-trips through `serde_json` on precision-sensitive
/// values (such as `1e23`, `f64::MIN_POSITIVE`, or subnormals), enable
/// `serde_json`'s `float_roundtrip` feature.
///
/// # Examples
///
/// ```
/// use vs_core::{Finite, FloatError, Refined};
///
/// let ok: Refined<f64, Finite> = Refined::try_new(2.5_f64).unwrap();
/// assert_eq!(*ok.as_inner(), 2.5_f64);
///
/// assert_eq!(
///     Refined::<f64, Finite>::try_new(f64::NAN),
///     Err(FloatError::IsNan),
/// );
/// assert_eq!(
///     Refined::<f64, Finite>::try_new(f64::NEG_INFINITY),
///     Err(FloatError::IsInfinite),
/// );
/// ```
pub struct Finite;

impl<F: Float> SpecRule<F> for Finite {
    type Error = FloatError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: F::M) -> bool {
        spec_is_finite_bits(F::spec_into_f64_bits(raw))
    }

    open spec fn spec_canon(raw: F::M) -> F::M {
        raw
    }

    open spec fn spec_carried(val: F::M) -> bool {
        <Self as SpecRule<F>>::spec_admits(val)
    }

    open spec fn spec_error(raw: F::M) -> FloatErrorModel {
        if !spec_is_non_nan_bits(F::spec_into_f64_bits(raw)) {
            FloatErrorModel::IsNan
        } else {
            FloatErrorModel::IsInfinite
        }
    }

    proof fn lemma_canon_carried(_raw: F::M) {
    }

    proof fn lemma_carried_admits(_val: F::M) {
    }

    proof fn lemma_carried_idempotent(_val: F::M) {
    }
}

impl<F: Float> Rule<F> for Finite {
    #[inline]
    fn refine(raw: F) -> (res: Result<F, FloatError>) {
        proof {
            lemma_finite_iff_non_nan_and_not_infinite(F::spec_into_f64_bits(raw.model()));
        }
        <And<NotNan, NotInfinite> as Rule<F>>::refine(raw)
    }
}

impl<F: Float> PureSealed<F> for Finite {

}

impl<F: Float> PureFilter<F> for Finite {
    proof fn lemma_pure_filter(_x: F::M) {
    }
}

/// Inclusive closed floating-point range
/// `MIN_NUMERATOR/MIN_DENOMINATOR <= raw <= MAX_NUMERATOR/MAX_DENOMINATOR`
/// (`ARC-L4-02`, `ARC-L3-03`, `VS-PRIM-02`).
///
/// Endpoints are encoded as `i64` rationals (typically via `float_range!` when
/// the `literals` feature is enabled). Non-positive denominators and inverted
/// bounds (`MIN > MAX`) fail at compile time via [`FloatRangeGate`]. `NaN`
/// inputs fail with [`FloatError::IsNan`] before the bound check; values
/// outside `[lo, hi]` (including `±inf`) fail with [`FloatError::OutOfRange`].
///
/// When an exact rational is not representable in `F`, each bound rounds to the
/// nearest representable `F` value via IEEE-754 round-to-nearest-even (which is
/// monotone, so a validly ordered rational range never becomes empty).
///
/// # Examples
///
/// ```
/// use vs_core::{FloatError, InClosedRange, Refined};
///
/// type UnitInterval = InClosedRange<0, 1, 1, 1>;
///
/// let ok: Refined<f64, UnitInterval> = Refined::try_new(0.5_f64).unwrap();
/// assert_eq!(*ok.as_inner(), 0.5_f64);
///
/// assert_eq!(
///     Refined::<f64, UnitInterval>::try_new(1.5_f64),
///     Err(FloatError::OutOfRange { value: 1.5_f64 }),
/// );
/// assert_eq!(
///     Refined::<f64, UnitInterval>::try_new(f64::NAN),
///     Err(FloatError::IsNan),
/// );
/// ```
pub struct InClosedRange<
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
>;

impl<
    F: Float,
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> SpecRule<F> for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {
    type Error = FloatError;

    open spec fn rule_wf() -> bool {
        FloatRangeGate::<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>::gate_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: F::M) -> bool {
        let bits = F::spec_into_f64_bits(raw);
        let lo_bits = spec_canonicalize_bits(
            F::spec_ratio_f64_bits(MIN_NUMERATOR, MIN_DENOMINATOR),
        );
        let hi_bits = spec_canonicalize_bits(
            F::spec_ratio_f64_bits(MAX_NUMERATOR, MAX_DENOMINATOR),
        );
        spec_is_non_nan_bits(bits) && spec_total_order_key(lo_bits) <= spec_total_order_key(
            spec_canonicalize_bits(bits),
        ) && spec_total_order_key(spec_canonicalize_bits(bits)) <= spec_total_order_key(hi_bits)
    }

    open spec fn spec_canon(raw: F::M) -> F::M {
        raw
    }

    open spec fn spec_carried(val: F::M) -> bool {
        <Self as SpecRule<F>>::spec_admits(val)
    }

    open spec fn spec_error(raw: F::M) -> FloatErrorModel {
        let bits = F::spec_into_f64_bits(raw);
        if !spec_is_non_nan_bits(bits) {
            FloatErrorModel::IsNan
        } else {
            FloatErrorModel::OutOfRange { value_bits: bits }
        }
    }

    proof fn lemma_canon_carried(_raw: F::M) {
    }

    proof fn lemma_carried_admits(_val: F::M) {
    }

    proof fn lemma_carried_idempotent(_val: F::M) {
    }
}

impl<
    F: Float,
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> Rule<F> for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {
    #[inline]
    fn refine(raw: F) -> (res: Result<F, FloatError>) {
        force_gate::<
            FloatRangeGate<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>,
        >();
        let raw_f64 = raw.into_f64();
        let raw_bits = f64_to_bits_exec(raw_f64);
        if !is_non_nan_bits(raw_bits) {
            return Err(FloatError::IsNan);
        }
        let lo_bits = canonicalize_bits(
            f64_to_bits_exec(F::from_ratio(MIN_NUMERATOR, MIN_DENOMINATOR).into_f64()),
        );
        let hi_bits = canonicalize_bits(
            f64_to_bits_exec(F::from_ratio(MAX_NUMERATOR, MAX_DENOMINATOR).into_f64()),
        );
        let raw_key = total_order_key(canonicalize_bits(raw_bits));
        if raw_key < total_order_key(lo_bits) || raw_key > total_order_key(hi_bits) {
            return Err(FloatError::OutOfRange { value: raw_f64 });
        }
        Ok(raw)
    }
}

impl<
    F: Float,
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> PureSealed<F> for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {

}

impl<
    F: Float,
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> PureFilter<F> for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {
    proof fn lemma_pure_filter(_x: F::M) {
    }
}

// ─── Sealed `Implies` Edges for Float Rules ──────────────────────────────────
impl<F: Float> EdgeSealed<F, NotNan> for Finite {

}

impl<F: Float> Implies<F, NotNan> for Finite {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: F::M) {
        lemma_finite_iff_non_nan_and_not_infinite(F::spec_into_f64_bits(x));
    }

    proof fn lemma_implies_carried(x: F::M) {
        lemma_finite_iff_non_nan_and_not_infinite(F::spec_into_f64_bits(x));
    }
}

impl<F: Float> EdgeSealed<F, NotInfinite> for Finite {

}

impl<F: Float> Implies<F, NotInfinite> for Finite {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: F::M) {
        lemma_finite_iff_non_nan_and_not_infinite(F::spec_into_f64_bits(x));
    }

    proof fn lemma_implies_carried(x: F::M) {
        lemma_finite_iff_non_nan_and_not_infinite(F::spec_into_f64_bits(x));
    }
}

impl<F: Float, const N1: i64, const D1: i64, const N2: i64, const D2: i64> EdgeSealed<
    F,
    Finite,
> for InClosedRange<N1, D1, N2, D2> {

}

impl<F: Float, const N1: i64, const D1: i64, const N2: i64, const D2: i64> Implies<
    F,
    Finite,
> for InClosedRange<N1, D1, N2, D2> {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: F::M) {
        F::lemma_ratio_bounds_ordered(N1, D1, N2, D2);
        lemma_closed_range_implies_finite(
            F::spec_ratio_f64_bits(N1, D1),
            F::spec_ratio_f64_bits(N2, D2),
            F::spec_into_f64_bits(x),
        );
    }

    proof fn lemma_implies_carried(x: F::M) {
        <Self as Implies<F, Finite>>::lemma_implies_admits(x);
    }
}

impl<F: Float, const N1: i64, const D1: i64, const N2: i64, const D2: i64> EdgeSealed<
    F,
    NotNan,
> for InClosedRange<N1, D1, N2, D2> {

}

impl<F: Float, const N1: i64, const D1: i64, const N2: i64, const D2: i64> Implies<
    F,
    NotNan,
> for InClosedRange<N1, D1, N2, D2> {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: F::M) {
    }

    proof fn lemma_implies_carried(_x: F::M) {
    }
}

impl<F: Float, const N1: i64, const D1: i64, const N2: i64, const D2: i64> EdgeSealed<
    F,
    NotInfinite,
> for InClosedRange<N1, D1, N2, D2> {

}

impl<F: Float, const N1: i64, const D1: i64, const N2: i64, const D2: i64> Implies<
    F,
    NotInfinite,
> for InClosedRange<N1, D1, N2, D2> {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: F::M) {
        F::lemma_ratio_bounds_ordered(N1, D1, N2, D2);
        lemma_closed_range_implies_finite(
            F::spec_ratio_f64_bits(N1, D1),
            F::spec_ratio_f64_bits(N2, D2),
            F::spec_into_f64_bits(x),
        );
    }

    proof fn lemma_implies_carried(x: F::M) {
        <Self as Implies<F, NotInfinite>>::lemma_implies_admits(x);
    }
}

impl<
    F: Float,
    const N1: i64,
    const D1: i64,
    const N2: i64,
    const D2: i64,
    const M1: i64,
    const E1: i64,
    const M2: i64,
    const E2: i64,
> EdgeSealed<F, InClosedRange<M1, E1, M2, E2>> for InClosedRange<N1, D1, N2, D2> {

}

impl<
    F: Float,
    const N1: i64,
    const D1: i64,
    const N2: i64,
    const D2: i64,
    const M1: i64,
    const E1: i64,
    const M2: i64,
    const E2: i64,
> Implies<F, InClosedRange<M1, E1, M2, E2>> for InClosedRange<N1, D1, N2, D2> {
    type EdgeGate = FloatRangeNarrowGate<N1, D1, N2, D2, M1, E1, M2, E2>;

    open spec fn edge_valid() -> bool {
        FloatRangeNarrowGate::<N1, D1, N2, D2, M1, E1, M2, E2>::gate_wf()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: F::M) {
        F::lemma_ratio_bounds_ordered(M1, E1, N1, D1);
        F::lemma_ratio_bounds_ordered(N2, D2, M2, E2);
    }

    proof fn lemma_implies_carried(x: F::M) {
        <Self as Implies<F, InClosedRange<M1, E1, M2, E2>>>::lemma_implies_admits(x);
    }
}

// ─── `SchemaRule` Implementations (`VS-SCH-01`, `ARC-L4-02`) ─────────────────
/// Build a canonical float interval [`Schema`] from two statically proved
/// non-NaN, ordered `f64` bit patterns through Layer 2's single audited
/// `Schema::try_float_canonical_interval` constructor.
fn float_schema_from_proved_bits(lo_bits: u64, hi_bits: u64) -> (s: Schema)
    requires
        spec_is_non_nan_bits(lo_bits),
        spec_is_non_nan_bits(hi_bits),
        spec_total_order_key(spec_canonicalize_bits(lo_bits)) <= spec_total_order_key(
            spec_canonicalize_bits(hi_bits),
        ),
    ensures
        s.model() == SpecSchema::Interval(
            SpecScalarInterval::Float(
                SpecFloatInterval {
                    lo: Some(spec_canonicalize_bits(lo_bits)),
                    hi: Some(spec_canonicalize_bits(hi_bits)),
                },
            ),
        ),
{
    let lo = unwrap_proved_some(NonNanCanonicalF64::from_bits(lo_bits).ok());
    let hi = unwrap_proved_some(NonNanCanonicalF64::from_bits(hi_bits).ok());
    unwrap_proved_some(Schema::try_float_canonical_interval(Some(lo), Some(hi)).ok())
}

impl<F: Float> SchemaRule<F> for NotNan {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Float(
                SpecFloatInterval { lo: Some(NEG_INF_BITS), hi: Some(POS_INF_BITS) },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        proof {
            lemma_not_nan_iff_in_inf_interval(NEG_INF_BITS);
        }
        float_schema_from_proved_bits(NEG_INF_BITS, POS_INF_BITS)
    }

    proof fn lemma_schema_exact(v: F::M) {
        F::lemma_schema_val(v);
        lemma_not_nan_iff_in_inf_interval(F::spec_into_f64_bits(v));
    }
}

impl<F: Float> SchemaRule<F> for Finite {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Float(
                SpecFloatInterval {
                    lo: Some(F::NEG_FINITE_MAX_BITS),
                    hi: Some(F::FINITE_MAX_BITS),
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        proof {
            F::lemma_finite_max_bits_valid();
        }
        float_schema_from_proved_bits(F::NEG_FINITE_MAX_BITS, F::FINITE_MAX_BITS)
    }

    proof fn lemma_schema_exact(v: F::M) {
        F::lemma_schema_val(v);
        F::lemma_finite_iff_in_finite_max_interval(v);
    }
}

impl<
    F: Float,
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
> SchemaRule<F> for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Float(
                SpecFloatInterval {
                    lo: Some(
                        spec_canonicalize_bits(
                            F::spec_ratio_f64_bits(MIN_NUMERATOR, MIN_DENOMINATOR),
                        ),
                    ),
                    hi: Some(
                        spec_canonicalize_bits(
                            F::spec_ratio_f64_bits(MAX_NUMERATOR, MAX_DENOMINATOR),
                        ),
                    ),
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<
            FloatRangeGate<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>,
        >();
        proof {
            F::lemma_ratio_bounds_ordered(
                MIN_NUMERATOR,
                MIN_DENOMINATOR,
                MAX_NUMERATOR,
                MAX_DENOMINATOR,
            );
        }
        let lo_bits = f64_to_bits_exec(F::from_ratio(MIN_NUMERATOR, MIN_DENOMINATOR).into_f64());
        let hi_bits = f64_to_bits_exec(F::from_ratio(MAX_NUMERATOR, MAX_DENOMINATOR).into_f64());
        float_schema_from_proved_bits(lo_bits, hi_bits)
    }

    proof fn lemma_schema_exact(v: F::M) {
        F::lemma_schema_val(v);
    }
}

} // verus!

// ─── Formatting & Error impls ────────────────────────────────────────────────

impl Display for FloatError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::IsNan => f.write_str("value is NaN"),
            Self::IsInfinite => f.write_str("value is infinite"),
            Self::OutOfRange { value } => write!(f, "value {value} out of admissible range"),
        }
    }
}

impl Error for FloatError {}

// ─── Quarantined `serde` Deserialization Gating (`VS-CORE-06`) ───────────────

#[cfg(feature = "serde")]
mod serde_impls {
    use super::{Finite, Float, InClosedRange, NotInfinite, NotNan};
    use crate::boundary::serde::{DeserializeRule, parse_then_refine};
    use crate::kernel::carrier::Refined;

    impl<'de, F> DeserializeRule<'de, F> for NotNan
    where
        F: Float + serde::Deserialize<'de>,
    {
        #[inline]
        fn deserialize_refined<D>(deserializer: D) -> Result<Refined<F, Self>, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            parse_then_refine(deserializer)
        }
    }

    impl<'de, F> DeserializeRule<'de, F> for NotInfinite
    where
        F: Float + serde::Deserialize<'de>,
    {
        #[inline]
        fn deserialize_refined<D>(deserializer: D) -> Result<Refined<F, Self>, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            parse_then_refine(deserializer)
        }
    }

    impl<'de, F> DeserializeRule<'de, F> for Finite
    where
        F: Float + serde::Deserialize<'de>,
    {
        #[inline]
        fn deserialize_refined<D>(deserializer: D) -> Result<Refined<F, Self>, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            parse_then_refine(deserializer)
        }
    }

    impl<
        'de,
        F,
        const MIN_NUMERATOR: i64,
        const MIN_DENOMINATOR: i64,
        const MAX_NUMERATOR: i64,
        const MAX_DENOMINATOR: i64,
    > DeserializeRule<'de, F>
        for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>
    where
        F: Float + serde::Deserialize<'de>,
    {
        #[inline]
        fn deserialize_refined<D>(deserializer: D) -> Result<Refined<F, Self>, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            parse_then_refine(deserializer)
        }
    }
}

// ─── Quarantined `proptest` Constructive Generators (`VS-SCH-02`) ────────────

#[cfg(feature = "proptest")]
mod proptest_impls {
    use super::{Finite, Float, FloatRangeGate, InClosedRange, NotInfinite, NotNan};
    use crate::algebra::schema::{ScalarInterval, Schema, SchemaRule, SchemaView};
    use crate::algebra::size_profile::SizeProfile;
    use crate::boundary::proptest::ArbitraryRule;
    use crate::primitive::float_bits::NonNanCanonicalF64;
    use crate::trusted_std::force_gate;
    use core::cmp::Ordering;
    use core::fmt;
    use proptest::prop_oneof;
    use proptest::strategy::{BoxedStrategy, Just, Strategy};

    /// Constructive `proptest` strategy hooks for [`Float`] carriers (`f32` and
    /// `f64`) (`ARC-L4-02`, `VS-SCH-02`).
    ///
    /// Every strategy in this trait is admissible by construction without
    /// rejection filtering:
    ///
    /// - [`Self::arbitrary_not_nan`] emits normals, subnormals, `±0.0`, and `±inf`.
    /// - [`Self::arbitrary_not_infinite`] emits normals, subnormals, `±0.0`, and `qNaN`.
    /// - [`Self::arbitrary_finite`] emits normals, subnormals, and `±0.0`.
    /// - [`Self::arbitrary_in_closed_range`] emits both endpoints and interior values
    ///   (or `Just(lo)` when `lo == hi`).
    pub trait ArbitraryFloat: Float + fmt::Debug {
        /// Strategy emitting any IEEE-754 value (finite, `±inf`, or quiet `NaN`).
        type AnyStrategy: Strategy<Value = Self> + 'static;

        /// Strategy emitting every non-NaN IEEE-754 class (finite and `±inf`).
        type NotNanStrategy: Strategy<Value = Self> + 'static;

        /// Strategy emitting every non-infinite IEEE-754 class (finite and quiet `NaN`).
        type NotInfiniteStrategy: Strategy<Value = Self> + 'static;

        /// Strategy emitting every finite IEEE-754 class (normal, subnormal, `±0.0`).
        type FiniteStrategy: Strategy<Value = Self> + 'static;

        /// Strategy emitting values in a closed finite `[lo, hi]` interval.
        type ClosedRangeStrategy: Strategy<Value = Self> + 'static;

        /// Strategy emitting any IEEE-754 value.
        ///
        /// # Examples
        ///
        /// ```
        /// # #[cfg(feature = "proptest")] {
        /// use proptest::strategy::{Strategy as _, ValueTree as _};
        /// use proptest::test_runner::TestRunner;
        /// use vs_core::ArbitraryFloat;
        ///
        /// let strategy = f32::arbitrary_any();
        /// let mut runner = TestRunner::deterministic();
        /// let value = strategy.new_tree(&mut runner).unwrap().current();
        /// assert!(value.is_finite() || value.is_infinite() || value.is_nan());
        /// # }
        /// ```
        fn arbitrary_any() -> Self::AnyStrategy;

        /// Strategy emitting non-NaN values constructively.
        ///
        /// # Examples
        ///
        /// ```
        /// # #[cfg(feature = "proptest")] {
        /// use proptest::strategy::{Strategy as _, ValueTree as _};
        /// use proptest::test_runner::TestRunner;
        /// use vs_core::ArbitraryFloat;
        ///
        /// let strategy = f64::arbitrary_not_nan();
        /// let mut runner = TestRunner::deterministic();
        /// let value = strategy.new_tree(&mut runner).unwrap().current();
        /// assert!(!value.is_nan());
        /// # }
        /// ```
        fn arbitrary_not_nan() -> Self::NotNanStrategy;

        /// Strategy emitting non-infinite values constructively.
        ///
        /// # Examples
        ///
        /// ```
        /// # #[cfg(feature = "proptest")] {
        /// use proptest::strategy::{Strategy as _, ValueTree as _};
        /// use proptest::test_runner::TestRunner;
        /// use vs_core::ArbitraryFloat;
        ///
        /// let strategy = f64::arbitrary_not_infinite();
        /// let mut runner = TestRunner::deterministic();
        /// let value = strategy.new_tree(&mut runner).unwrap().current();
        /// assert!(!value.is_infinite());
        /// # }
        /// ```
        fn arbitrary_not_infinite() -> Self::NotInfiniteStrategy;

        /// Strategy emitting finite values constructively.
        ///
        /// # Examples
        ///
        /// ```
        /// # #[cfg(feature = "proptest")] {
        /// use proptest::strategy::{Strategy as _, ValueTree as _};
        /// use proptest::test_runner::TestRunner;
        /// use vs_core::ArbitraryFloat;
        ///
        /// let strategy = f32::arbitrary_finite();
        /// let mut runner = TestRunner::deterministic();
        /// let value = strategy.new_tree(&mut runner).unwrap().current();
        /// assert!(value.is_finite());
        /// # }
        /// ```
        fn arbitrary_finite() -> Self::FiniteStrategy;

        /// Strategy emitting values within closed finite `[lo, hi]`.
        ///
        /// # Examples
        ///
        /// ```
        /// # #[cfg(feature = "proptest")] {
        /// use proptest::strategy::{Strategy as _, ValueTree as _};
        /// use proptest::test_runner::TestRunner;
        /// use vs_core::ArbitraryFloat;
        ///
        /// let strategy = f32::arbitrary_in_closed_range(-1.0, 1.0);
        /// let mut runner = TestRunner::deterministic();
        /// let value = strategy.new_tree(&mut runner).unwrap().current();
        /// assert!((-1.0..=1.0).contains(&value));
        /// # }
        /// ```
        fn arbitrary_in_closed_range(lo: Self, hi: Self) -> Self::ClosedRangeStrategy;

        /// Narrow a finite `f64` schema endpoint back into `Self` when lossless.
        fn try_narrow_f64(value: f64) -> Option<Self>;

        /// Construct a closed-range strategy from finite `f64` schema endpoints
        /// when both endpoints narrow losslessly into `Self` and `hi - lo` is
        /// finite in `Self`.
        fn strategy_from_finite_bounds(lo: f64, hi: f64) -> Option<BoxedStrategy<Self>>;
    }

    impl ArbitraryFloat for f32 {
        type AnyStrategy = BoxedStrategy<Self>;
        type NotNanStrategy = BoxedStrategy<Self>;
        type NotInfiniteStrategy = BoxedStrategy<Self>;
        type FiniteStrategy = BoxedStrategy<Self>;
        type ClosedRangeStrategy = BoxedStrategy<Self>;

        #[inline]
        fn arbitrary_any() -> Self::AnyStrategy {
            proptest::num::f32::ANY.boxed()
        }

        #[inline]
        fn arbitrary_not_nan() -> Self::NotNanStrategy {
            (proptest::num::f32::POSITIVE
                | proptest::num::f32::NEGATIVE
                | proptest::num::f32::NORMAL
                | proptest::num::f32::SUBNORMAL
                | proptest::num::f32::ZERO
                | proptest::num::f32::INFINITE)
                .boxed()
        }

        #[inline]
        fn arbitrary_not_infinite() -> Self::NotInfiniteStrategy {
            (proptest::num::f32::POSITIVE
                | proptest::num::f32::NEGATIVE
                | proptest::num::f32::NORMAL
                | proptest::num::f32::SUBNORMAL
                | proptest::num::f32::ZERO
                | proptest::num::f32::QUIET_NAN)
                .boxed()
        }

        #[inline]
        fn arbitrary_finite() -> Self::FiniteStrategy {
            (proptest::num::f32::POSITIVE
                | proptest::num::f32::NEGATIVE
                | proptest::num::f32::NORMAL
                | proptest::num::f32::SUBNORMAL
                | proptest::num::f32::ZERO)
                .boxed()
        }

        #[inline]
        #[expect(
            clippy::float_cmp,
            reason = "exact equality detects the degenerate singleton interval [lo, lo]"
        )]
        fn arbitrary_in_closed_range(lo: Self, hi: Self) -> Self::ClosedRangeStrategy {
            if lo == hi {
                Just(lo).boxed()
            } else {
                prop_oneof![
                    1 => Just(lo),
                    1 => Just(hi),
                    8 => lo..hi,
                ]
                .boxed()
            }
        }

        #[inline]
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "narrowing check verifies lossless total_cmp round-trip back to f64"
        )]
        fn try_narrow_f64(value: f64) -> Option<Self> {
            let narrow = value as Self;
            (f64::from(narrow).total_cmp(&value) == Ordering::Equal).then_some(narrow)
        }

        #[inline]
        fn strategy_from_finite_bounds(lo: f64, hi: f64) -> Option<BoxedStrategy<Self>> {
            let lo_f = Self::try_narrow_f64(lo)?;
            let hi_f = Self::try_narrow_f64(hi)?;
            (hi_f - lo_f)
                .is_finite()
                .then(|| Self::arbitrary_in_closed_range(lo_f, hi_f))
        }
    }

    impl ArbitraryFloat for f64 {
        type AnyStrategy = BoxedStrategy<Self>;
        type NotNanStrategy = BoxedStrategy<Self>;
        type NotInfiniteStrategy = BoxedStrategy<Self>;
        type FiniteStrategy = BoxedStrategy<Self>;
        type ClosedRangeStrategy = BoxedStrategy<Self>;

        #[inline]
        fn arbitrary_any() -> Self::AnyStrategy {
            proptest::num::f64::ANY.boxed()
        }

        #[inline]
        fn arbitrary_not_nan() -> Self::NotNanStrategy {
            (proptest::num::f64::POSITIVE
                | proptest::num::f64::NEGATIVE
                | proptest::num::f64::NORMAL
                | proptest::num::f64::SUBNORMAL
                | proptest::num::f64::ZERO
                | proptest::num::f64::INFINITE)
                .boxed()
        }

        #[inline]
        fn arbitrary_not_infinite() -> Self::NotInfiniteStrategy {
            (proptest::num::f64::POSITIVE
                | proptest::num::f64::NEGATIVE
                | proptest::num::f64::NORMAL
                | proptest::num::f64::SUBNORMAL
                | proptest::num::f64::ZERO
                | proptest::num::f64::QUIET_NAN)
                .boxed()
        }

        #[inline]
        fn arbitrary_finite() -> Self::FiniteStrategy {
            (proptest::num::f64::POSITIVE
                | proptest::num::f64::NEGATIVE
                | proptest::num::f64::NORMAL
                | proptest::num::f64::SUBNORMAL
                | proptest::num::f64::ZERO)
                .boxed()
        }

        #[inline]
        #[expect(
            clippy::float_cmp,
            reason = "exact equality detects the degenerate singleton interval [lo, lo]"
        )]
        fn arbitrary_in_closed_range(lo: Self, hi: Self) -> Self::ClosedRangeStrategy {
            if lo == hi {
                Just(lo).boxed()
            } else {
                prop_oneof![
                    1 => Just(lo),
                    1 => Just(hi),
                    8 => lo..hi,
                ]
                .boxed()
            }
        }

        #[inline]
        fn try_narrow_f64(value: f64) -> Option<Self> {
            Some(value)
        }

        #[inline]
        fn strategy_from_finite_bounds(lo: f64, hi: f64) -> Option<BoxedStrategy<Self>> {
            (hi - lo)
                .is_finite()
                .then(|| Self::arbitrary_in_closed_range(lo, hi))
        }
    }

    #[expect(
        clippy::float_cmp,
        reason = "exact checks detect canonical [-inf, +inf] and [-FINITE_MAX, +FINITE_MAX] schemas"
    )]
    pub(super) fn strategy_from_float_schema<F: ArbitraryFloat>(
        schema: &Schema,
    ) -> Option<BoxedStrategy<F>> {
        let SchemaView::Interval(ScalarInterval::Float(iv)) = schema.view() else {
            return None;
        };
        let lo = iv
            .lo()
            .map_or(f64::NEG_INFINITY, NonNanCanonicalF64::as_f64);
        let hi = iv.hi().map_or(f64::INFINITY, NonNanCanonicalF64::as_f64);
        if lo == f64::NEG_INFINITY && hi == f64::INFINITY {
            return Some(F::arbitrary_not_nan().boxed());
        }
        if lo == -F::FINITE_MAX && hi == F::FINITE_MAX {
            return Some(F::arbitrary_finite().boxed());
        }
        F::strategy_from_finite_bounds(lo, hi)
    }

    impl<F: ArbitraryFloat> ArbitraryRule<F> for NotNan {
        type Strategy = F::NotNanStrategy;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            F::arbitrary_not_nan()
        }

        fn schema_hint() -> Option<Schema> {
            Some(<Self as SchemaRule<F>>::schema())
        }

        fn strategy_from_fused_schema(
            schema: &Schema,
            _profile: SizeProfile,
        ) -> Option<BoxedStrategy<F>> {
            strategy_from_float_schema::<F>(schema)
        }
    }

    impl<F: ArbitraryFloat> ArbitraryRule<F> for NotInfinite {
        type Strategy = F::NotInfiniteStrategy;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            F::arbitrary_not_infinite()
        }
    }

    impl<F: ArbitraryFloat> ArbitraryRule<F> for Finite {
        type Strategy = F::FiniteStrategy;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            F::arbitrary_finite()
        }

        fn schema_hint() -> Option<Schema> {
            Some(<Self as SchemaRule<F>>::schema())
        }

        fn strategy_from_fused_schema(
            schema: &Schema,
            _profile: SizeProfile,
        ) -> Option<BoxedStrategy<F>> {
            strategy_from_float_schema::<F>(schema)
        }
    }

    impl<
        F: ArbitraryFloat,
        const MIN_NUMERATOR: i64,
        const MIN_DENOMINATOR: i64,
        const MAX_NUMERATOR: i64,
        const MAX_DENOMINATOR: i64,
    > ArbitraryRule<F>
        for InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>
    {
        type Strategy = F::ClosedRangeStrategy;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            force_gate::<
                FloatRangeGate<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>,
            >();
            let lo = F::from_ratio(MIN_NUMERATOR, MIN_DENOMINATOR);
            let hi = F::from_ratio(MAX_NUMERATOR, MAX_DENOMINATOR);
            F::arbitrary_in_closed_range(lo, hi)
        }

        fn schema_hint() -> Option<Schema> {
            Some(<Self as SchemaRule<F>>::schema())
        }

        fn strategy_from_fused_schema(
            schema: &Schema,
            _profile: SizeProfile,
        ) -> Option<BoxedStrategy<F>> {
            strategy_from_float_schema::<F>(schema)
        }
    }
}

#[cfg(feature = "proptest")]
pub use proptest_impls::ArbitraryFloat;

#[cfg(test)]
#[path = "float_tests.rs"]
mod tests;
