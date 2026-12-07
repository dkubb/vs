//! Layer 2 sealed regime-typed canonical schema engine, `BranchList`, and
//! `LabelSet` (`ARC-L2-02`, `ARC-MIG-01`, `VS-SELF-02`, `VS-SCH-01`,
//! `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Every schema representation in this module eliminates invalid states
//! structurally (`I_repr = ∅`):
//!
//! - **Sealed regime-typed intervals**: [`IntInterval`] (private `kind`, `lo`,
//!   `hi` with `lo <= hi`), [`FloatInterval`] (private `lo`, `hi` over Layer 1
//!   [`NonNanCanonicalF64`] with `lo <= hi`), and [`DecimalInterval`] (private
//!   per-endpoint canonically reduced [`DecimalBound`] endpoints with
//!   `lo <= hi`) are wrapped inside [`ScalarInterval`]. Cross-regime mixing,
//!   `NaN` endpoints, `-0.0` non-canonical endpoints, non-reduced decimal
//!   endpoints, and inverted bounds are structurally unrepresentable.
//! - **Explicit [`Schema::empty`] (`∅`)**: total, panic-free algebraic
//!   operations ([`Schema::union`], [`Schema::intersect`],
//!   [`Schema::intersect_nonempty`]) represent empty intersections explicitly
//!   instead of panicking.
//! - **Opaque recursive [`BranchList`]**: enforces `len >= 2`, no `Empty`
//!   children, flatness with respect to [`BranchKind`], and strict canonical
//!   ordering (`spec_schema_lt`).
//! - **Opaque [`LabelSet`]**: enforces `len >= 1` and strict canonical
//!   lexicographical ordering (`spec_str_lt`, guaranteeing duplicate-free
//!   distinct wire labels).
//! - **Borrowed read surface ([`SchemaView`])**: full `match`-ability over
//!   canonical trees with zero construction path back into [`Schema`].
//! - **Verified reflection contracts**: [`SchemaValue`], [`SchemaRule`]
//!   (carrying machine-checked denotational exactness `lemma_schema_exact`),
//!   [`SchemaInterval`], [`SchemaChar`], and [`crate::admitted_set!`] residual
//!   reporting.
#[cfg(verus_only)]
use crate::algebra::char_range::{CharRange, lemma_char_succ_exact, spec_char_succ};
use crate::algebra::char_set::CharSet;
#[cfg(verus_only)]
use crate::algebra::char_set::{
    lemma_canonical_unique, spec_canonical_ranges, spec_ranges_contains, spec_ranges_lt,
    spec_scalar_ordinal, spec_strictly_separated, spec_strictly_separated_ranges,
};
use crate::algebra::len_bound::LenBound;
use crate::kernel::carrier::Refined;
use crate::kernel::traits::{Model, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
use crate::primitive::float_bits::{FloatBitsError, NonNanCanonicalF64, total_order_key};
#[cfg(verus_only)]
use crate::primitive::float_bits::{
    lemma_total_order_key_injective, spec_canonicalize_bits, spec_is_canonical_non_nan_bits,
    spec_is_non_nan_bits, spec_total_order_key,
};
use crate::primitive::pure_engines::{ScaledDecimal, TICKS_PER_SECOND};
#[cfg(verus_only)]
use crate::primitive::pure_engines::{
    spec_decimal_eq as engine_decimal_eq, spec_decimal_lt as engine_decimal_lt,
    spec_pow10 as engine_pow10,
};
use crate::primitive::string::{CharPredicate, str_cmp};
#[cfg(verus_only)]
use crate::primitive::string::{
    lemma_str_lt_irreflexive, lemma_str_lt_total, lemma_str_lt_transitive, spec_str_lt,
};
#[cfg(verus_only)]
use crate::transform::{spec_is_ascii_lowercase, spec_is_ascii_uppercase, spec_is_trimmed};
use crate::trusted_std::RuleMarker;
use alloc::borrow::{Cow, ToOwned as _};
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString as _};
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Debug, Display, Formatter};
use core::hash::{Hash, Hasher};
use core::num::NonZeroUsize;
use core::time::Duration;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{char_is_scalar, encode_scalar, encode_utf8, encode_utf8_push, is_scalar};

/// Ticks per second in [`IntScalarKind::DateTime`] (`2_000_000_000`),
/// preserving full sub-second and leap-second instant order (`ARC-MIG-01`).
pub const DATETIME_TICKS_PER_SECOND: i128 = TICKS_PER_SECOND;

verus! {

// ═════════════════════════════════════════════════════════════════════════════
// 1. Supporting Domain Enums and Structured Error (`VS-CORE-05`, `ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════
/// Structured error returned by fallible schema constructors (`VS-CORE-05`,
/// `ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SchemaError {
    /// Lower interval bound strictly exceeds upper interval bound (`lo > hi`).
    InvertedInterval,
    /// Float interval endpoint was an IEEE-754 `NaN`.
    NanEndpoint,
    /// Branch list contained fewer than two branches.
    TooFewBranches {
        /// Observed branch count (`0` or `1`).
        actual: usize,
    },
    /// Branch list contained a disallowed child (`Schema::empty()` or a nested
    /// combinator of the same [`BranchKind`]).
    DisallowedBranch {
        /// Zero-based index of the first disallowed child.
        index: usize,
    },
    /// Branch list was not strictly ascending in canonical [`Schema`] order.
    UnsortedBranch {
        /// Zero-based index of the first branch not strictly greater than its
        /// predecessor.
        index: usize,
    },
    /// Enumerated label set was empty (at least one label is required).
    EmptyLabelSet,
    /// Enumerated label set was not strictly ascending in lexicographical order
    /// (duplicate or out-of-order adjacent labels).
    UnsortedLabel {
        /// Zero-based index of the first label not strictly greater than its
        /// predecessor.
        index: usize,
    },
}

impl Model for SchemaError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for SchemaError {

}

impl VerifiedClone for SchemaError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for SchemaError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::InvertedInterval, Self::InvertedInterval)
            | (Self::NanEndpoint, Self::NanEndpoint)
            | (Self::EmptyLabelSet, Self::EmptyLabelSet) => true,
            (Self::TooFewBranches { actual: a }, Self::TooFewBranches { actual: b })
            | (Self::DisallowedBranch { index: a }, Self::DisallowedBranch { index: b })
            | (Self::UnsortedBranch { index: a }, Self::UnsortedBranch { index: b })
            | (Self::UnsortedLabel { index: a }, Self::UnsortedLabel { index: b }) => a == b,
            _ => false,
        }
    }
}

/// Integer-regime carrier domain carried by [`IntInterval`] (`ARC-L2-02`).
///
/// Separating uniform-unit integer-regime kinds from IEEE-754 [`FloatInterval`]
/// and per-endpoint scaled [`DecimalInterval`] eliminates cross-regime mixing
/// structurally (`I_repr = ∅`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntScalarKind {
    /// Plain signed/unsigned integers widened into `i128`.
    Integer,
    /// Durations encoded in whole nanoseconds (`core::time::Duration`).
    Duration,
    /// Calendar dates encoded as proleptic Gregorian days from CE.
    Date,
    /// UTC datetimes encoded at `2_000_000_000` ticks per second.
    DateTime,
}

/// Discriminant rank for [`IntScalarKind`] ordering.
pub open spec fn spec_int_scalar_kind_rank(kind: IntScalarKind) -> nat {
    match kind {
        IntScalarKind::Integer => 0,
        IntScalarKind::Duration => 1,
        IntScalarKind::Date => 2,
        IntScalarKind::DateTime => 3,
    }
}

/// Strict canonical ordering on [`IntScalarKind`].
pub open spec fn spec_int_scalar_kind_lt(a: IntScalarKind, b: IntScalarKind) -> bool {
    spec_int_scalar_kind_rank(a) < spec_int_scalar_kind_rank(b)
}

/// Compare two [`IntScalarKind`] values with zero dead arms.
const fn cmp_int_scalar_kind(a: IntScalarKind, b: IntScalarKind) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_int_scalar_kind_lt(a, b),
        (ord == Ordering::Equal) <==> (a == b),
        (ord == Ordering::Greater) <==> spec_int_scalar_kind_lt(b, a),
{
    match a {
        IntScalarKind::Integer => match b {
            IntScalarKind::Integer => Ordering::Equal,
            IntScalarKind::Duration | IntScalarKind::Date | IntScalarKind::DateTime => {
                Ordering::Less
            },
        },
        IntScalarKind::Duration => match b {
            IntScalarKind::Integer => Ordering::Greater,
            IntScalarKind::Duration => Ordering::Equal,
            IntScalarKind::Date | IntScalarKind::DateTime => Ordering::Less,
        },
        IntScalarKind::Date => match b {
            IntScalarKind::Integer | IntScalarKind::Duration => Ordering::Greater,
            IntScalarKind::Date => Ordering::Equal,
            IntScalarKind::DateTime => Ordering::Less,
        },
        IntScalarKind::DateTime => match b {
            IntScalarKind::Integer | IntScalarKind::Duration | IntScalarKind::Date => {
                Ordering::Greater
            },
            IntScalarKind::DateTime => Ordering::Equal,
        },
    }
}

/// Length unit for [`SchemaView::Str`] bounds (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LenUnit {
    /// Unicode scalar values (`str::chars().count()`).
    Chars,
    /// UTF-8 encoded bytes (`str::len()`).
    Bytes,
}

/// Strict canonical ordering on [`LenUnit`] (`Chars < Bytes`).
pub open spec fn spec_len_unit_lt(a: LenUnit, b: LenUnit) -> bool {
    matches!((a, b), (LenUnit::Chars, LenUnit::Bytes))
}

const fn cmp_len_unit(a: LenUnit, b: LenUnit) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_len_unit_lt(a, b),
        (ord == Ordering::Equal) <==> (a == b),
        (ord == Ordering::Greater) <==> spec_len_unit_lt(b, a),
{
    match (a, b) {
        (LenUnit::Chars, LenUnit::Chars) | (LenUnit::Bytes, LenUnit::Bytes) => Ordering::Equal,
        (LenUnit::Chars, LenUnit::Bytes) => Ordering::Less,
        (LenUnit::Bytes, LenUnit::Chars) => Ordering::Greater,
    }
}

/// Canonicalising string morphism recorded by [`SchemaView::Canonicalized`]
/// (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Morphism {
    /// Leading and trailing Unicode `White_Space` removal ([`crate::Trim`]).
    Trim,
    /// ASCII lowercasing ([`crate::transform::AsciiLowercase`]).
    AsciiLowercase,
    /// ASCII uppercasing ([`crate::transform::AsciiUppercase`]).
    AsciiUppercase,
}

/// Discriminant rank for [`Morphism`] ordering.
pub open spec fn spec_morphism_rank(m: Morphism) -> nat {
    match m {
        Morphism::Trim => 0,
        Morphism::AsciiLowercase => 1,
        Morphism::AsciiUppercase => 2,
    }
}

/// Strict canonical ordering on [`Morphism`].
pub open spec fn spec_morphism_lt(a: Morphism, b: Morphism) -> bool {
    spec_morphism_rank(a) < spec_morphism_rank(b)
}

const fn cmp_morphism(a: Morphism, b: Morphism) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_morphism_lt(a, b),
        (ord == Ordering::Equal) <==> (a == b),
        (ord == Ordering::Greater) <==> spec_morphism_lt(b, a),
{
    match a {
        Morphism::Trim => match b {
            Morphism::Trim => Ordering::Equal,
            Morphism::AsciiLowercase | Morphism::AsciiUppercase => Ordering::Less,
        },
        Morphism::AsciiLowercase => match b {
            Morphism::Trim => Ordering::Greater,
            Morphism::AsciiLowercase => Ordering::Equal,
            Morphism::AsciiUppercase => Ordering::Less,
        },
        Morphism::AsciiUppercase => match b {
            Morphism::Trim | Morphism::AsciiLowercase => Ordering::Greater,
            Morphism::AsciiUppercase => Ordering::Equal,
        },
    }
}

/// Exact fixed-point predicate for [`Morphism`] on a Unicode scalar sequence.
pub open spec fn spec_morphism_fixed_point(morphism: Morphism, chars: Seq<char>) -> bool {
    match morphism {
        Morphism::Trim => spec_is_trimmed(chars),
        Morphism::AsciiLowercase => spec_is_ascii_lowercase(chars),
        Morphism::AsciiUppercase => spec_is_ascii_uppercase(chars),
    }
}

/// Combinator kind carried by [`BranchList`] (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BranchKind {
    /// Disjunction of `>= 2` canonical non-`Empty`, non-`Union` schemas.
    Union,
    /// Conjunction of `>= 2` canonical non-`Empty`, non-`Intersection` schemas.
    Intersection,
}

/// Strict canonical ordering on [`BranchKind`] (`Union < Intersection`).
pub open spec fn spec_branch_kind_lt(a: BranchKind, b: BranchKind) -> bool {
    matches!((a, b), (BranchKind::Union, BranchKind::Intersection))
}

const fn cmp_branch_kind(a: BranchKind, b: BranchKind) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_branch_kind_lt(a, b),
        (ord == Ordering::Equal) <==> (a == b),
        (ord == Ordering::Greater) <==> spec_branch_kind_lt(b, a),
{
    match (a, b) {
        (BranchKind::Union, BranchKind::Union)
        | (BranchKind::Intersection, BranchKind::Intersection) => Ordering::Equal,
        (BranchKind::Union, BranchKind::Intersection) => Ordering::Less,
        (BranchKind::Intersection, BranchKind::Union) => Ordering::Greater,
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 2. Sealed Regime-Typed Intervals (`IntInterval`, `FloatInterval`,
//    `DecimalInterval`, `ScalarInterval`) — `I_repr = ∅` (`VS-SELF-02`, `ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════
/// Mathematical power of 10 (`10^n`) for exact cross-scale decimal denotation.
pub open spec fn spec_pow10(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * spec_pow10((n - 1) as nat)
    }
}

/// `10^n` is always strictly positive (`>= 1`).
pub proof fn lemma_pow10_pos(n: nat)
    ensures
        spec_pow10(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_pow10_pos((n - 1) as nat);
    }
}

/// Exponential addition law: `10^(a + b) == 10^a * 10^b`.
pub proof fn lemma_pow10_add(a: nat, b: nat)
    ensures
        spec_pow10(a + b) == spec_pow10(a) * spec_pow10(b),
    decreases a,
{
    if a > 0 {
        lemma_pow10_add((a - 1) as nat, b);
        assert(((a + b) - 1) as nat == (a - 1) as nat + b);
        assert(spec_pow10(a + b) == 10 * spec_pow10((a - 1) as nat + b));
        assert(spec_pow10(a) == 10 * spec_pow10((a - 1) as nat));
        assert(10 * (spec_pow10((a - 1) as nat) * spec_pow10(b)) == (10 * spec_pow10(
            (a - 1) as nat,
        )) * spec_pow10(b)) by (nonlinear_arith);
    }
}

/// Proves that `schema::spec_pow10` and `pure_engines::spec_pow10` agree for all `n`.
proof fn lemma_schema_engine_pow10_eq(n: nat)
    ensures
        spec_pow10(n) == engine_pow10(n),
    decreases n,
{
    if n > 0 {
        lemma_schema_engine_pow10_eq((n - 1) as nat);
    }
}

/// Exact decimal endpoint comparison: `lhs_m / 10^lhs_s <= rhs_m / 10^rhs_s`.
pub open spec fn spec_decimal_le(lhs_m: int, lhs_s: nat, rhs_m: int, rhs_s: nat) -> bool {
    lhs_m * spec_pow10(rhs_s) <= rhs_m * spec_pow10(lhs_s)
}

/// Transitivity of exact cross-scale decimal `<=`.
proof fn lemma_decimal_le_trans(a_m: int, a_s: nat, b_m: int, b_s: nat, c_m: int, c_s: nat)
    requires
        spec_decimal_le(a_m, a_s, b_m, b_s),
        spec_decimal_le(b_m, b_s, c_m, c_s),
    ensures
        spec_decimal_le(a_m, a_s, c_m, c_s),
{
    lemma_pow10_pos(a_s);
    lemma_pow10_pos(b_s);
    lemma_pow10_pos(c_s);
    let pa = spec_pow10(a_s);
    let pb = spec_pow10(b_s);
    let pc = spec_pow10(c_s);
    assert(a_m * pc <= c_m * pa) by (nonlinear_arith)
        requires
            pa >= 1,
            pb >= 1,
            pc >= 1,
            a_m * pb <= b_m * pa,
            b_m * pc <= c_m * pb,
    ;
}

/// Contradiction helper: if `b < a` rationally, no decimal value `v` can satisfy `a <= v <= b`.
proof fn lemma_decimal_lt_le_contradict(
    lo_m: int,
    lo_s: nat,
    hi_m: int,
    hi_s: nat,
    v_m: int,
    v_s: nat,
)
    requires
        hi_m * spec_pow10(lo_s) < lo_m * spec_pow10(hi_s),
        spec_decimal_le(lo_m, lo_s, v_m, v_s),
        spec_decimal_le(v_m, v_s, hi_m, hi_s),
    ensures
        false,
{
    lemma_decimal_le_trans(lo_m, lo_s, v_m, v_s, hi_m, hi_s);
}

/// Single step of decimal reduction preserves exact cross-scale rational comparison.
proof fn lemma_div10_step_preserves(scale: u8, m: int, val_m: int, val_s: nat)
    requires
        scale > 0,
        m % 10 == 0,
    ensures
        spec_decimal_le(m, scale as nat, val_m, val_s) <==> spec_decimal_le(
            m / 10,
            (scale - 1) as nat,
            val_m,
            val_s,
        ),
        spec_decimal_le(val_m, val_s, m, scale as nat) <==> spec_decimal_le(
            val_m,
            val_s,
            m / 10,
            (scale - 1) as nat,
        ),
{
    let q = m / 10;
    assert(m == 10 * q);
    let p_prev = spec_pow10((scale - 1) as nat);
    let p_val = spec_pow10(val_s);
    assert(spec_pow10(scale as nat) == 10 * p_prev);
    assert(m * p_val == 10 * (q * p_val)) by (nonlinear_arith)
        requires
            m == 10 * q,
    ;
    assert(val_m * (10 * p_prev) == 10 * (val_m * p_prev)) by (nonlinear_arith);
}

/// Exact Rust `i128` division by `10` equals mathematical `/` whenever `x % 10 == 0`.
proof fn lemma_i128_exact_div10(x: i128)
    requires
        (x as int) % 10 == 0,
    ensures
        (x / 10i128) as int == (x as int) / 10,
{
    assert(x % 10i128 == 0i128) by (nonlinear_arith)
        requires
            (x as int) % 10 == 0,
    ;
    assert((x / 10i128) as int == (x as int) / 10) by (nonlinear_arith)
        requires
            (x as int) % 10 == 0,
    ;
}

/// Exact Rust `i128` remainder mod `10 == 0` matches mathematical `(x as int) % 10 == 0`.
proof fn lemma_i128_rem10_zero(x: i128)
    ensures
        (x % 10i128 == 0i128) <==> ((x as int) % 10 == 0),
{
    assert((x % 10i128 == 0i128) <==> ((x as int) % 10 == 0)) by (nonlinear_arith);
}

/// Abstract model of an integer-regime interval endpoint (`Option<i128>` -> `Option<int>`).
pub open spec fn spec_opt_i128_model(opt: Option<i128>) -> Option<int> {
    match opt {
        Some(v) => Some(v as int),
        None => None,
    }
}

/// Valid canonical [`IntInterval`] model predicate (`lo <= hi`).
pub open spec fn spec_int_interval_valid(lo: Option<int>, hi: Option<int>) -> bool {
    match (lo, hi) {
        (Some(l), Some(h)) => l <= h,
        _ => true,
    }
}

/// Abstract model for [`IntInterval`].
pub struct SpecIntInterval {
    /// Integer-regime scalar domain.
    pub kind: IntScalarKind,
    /// Optional inclusive lower bound (`None` = unbounded below).
    pub lo: Option<int>,
    /// Optional inclusive upper bound (`None` = unbounded above).
    pub hi: Option<int>,
}

/// Strict canonical ordering on `Option<int>` (`None < Some(_)`).
pub open spec fn spec_opt_int_lt(a: Option<int>, b: Option<int>) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => x < y,
        _ => false,
    }
}

const fn cmp_opt_i128(a: Option<i128>, b: Option<i128>) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_opt_int_lt(
            spec_opt_i128_model(a),
            spec_opt_i128_model(b),
        ),
        (ord == Ordering::Equal) <==> (spec_opt_i128_model(a) == spec_opt_i128_model(b)),
        (ord == Ordering::Greater) <==> spec_opt_int_lt(
            spec_opt_i128_model(b),
            spec_opt_i128_model(a),
        ),
{
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(x), Some(y)) => {
            if x < y {
                Ordering::Less
            } else if x > y {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        },
    }
}

/// Concrete strict canonical ordering on [`SpecIntInterval`].
pub open spec fn spec_int_interval_lt(a: SpecIntInterval, b: SpecIntInterval) -> bool {
    if a.kind != b.kind {
        spec_int_scalar_kind_lt(a.kind, b.kind)
    } else if a.lo != b.lo {
        spec_opt_int_lt(a.lo, b.lo)
    } else {
        spec_opt_int_lt(a.hi, b.hi)
    }
}

/// Sealed integer-regime interval carrying `lo <= hi` (`I_repr = ∅`,
/// `VS-SELF-02`, `ARC-L2-02`).
///
/// External callers cannot bypass [`IntInterval::try_new`] via struct literals:
///
/// ```compile_fail
/// use vs_core::{IntInterval, IntScalarKind};
///
/// let _bypass = IntInterval { kind: IntScalarKind::Integer, lo: Some(5), hi: Some(1) };
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct IntInterval {
    kind: IntScalarKind,
    lo: Option<i128>,
    hi: Option<i128>,
}

impl Model for IntInterval {
    type M = SpecIntInterval;

    closed spec fn model(&self) -> SpecIntInterval {
        SpecIntInterval {
            kind: self.kind,
            lo: spec_opt_i128_model(self.lo),
            hi: spec_opt_i128_model(self.hi),
        }
    }
}

impl StableModel for IntInterval {

}

impl VerifiedClone for IntInterval {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for IntInterval {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

impl VerifiedOrd for IntInterval {
    open spec fn spec_lt(a: SpecIntInterval, b: SpecIntInterval) -> bool {
        spec_int_interval_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecIntInterval) {
    }

    proof fn lemma_ord_transitive(a: SpecIntInterval, b: SpecIntInterval, c: SpecIntInterval) {
    }

    proof fn lemma_ord_total(a: SpecIntInterval, b: SpecIntInterval) {
    }

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let k_ord = cmp_int_scalar_kind(self.kind, other.kind);
        if !matches!(k_ord, Ordering::Equal) {
            return k_ord;
        }
        let lo_ord = cmp_opt_i128(self.lo, other.lo);
        if !matches!(lo_ord, Ordering::Equal) {
            return lo_ord;
        }
        cmp_opt_i128(self.hi, other.hi)
    }
}

/// Spec helper: exact membership of a `SpecSchemaValue` in a [`SpecIntInterval`].
pub open spec fn spec_int_interval_denotes(iv: SpecIntInterval, val: SpecSchemaValue) -> bool {
    match (iv.kind, val) {
        (IntScalarKind::Integer, SpecSchemaValue::Int(n))
        | (IntScalarKind::Duration, SpecSchemaValue::Duration(n))
        | (IntScalarKind::Date, SpecSchemaValue::Date(n))
        | (IntScalarKind::DateTime, SpecSchemaValue::DateTime(n)) => {
            (match iv.lo {
                Some(l) => l <= n,
                None => true,
            }) && (match iv.hi {
                Some(h) => n <= h,
                None => true,
            })
        },
        _ => false,
    }
}

/// Spec helper: exact intersection of two [`SpecIntInterval`]s of the same
/// [`IntScalarKind`].
pub open spec fn spec_int_interval_intersect_same_kind(
    a: SpecIntInterval,
    b: SpecIntInterval,
) -> Option<SpecIntInterval> {
    let lo = match (a.lo, b.lo) {
        (Some(x), Some(y)) => Some(
            if x >= y {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    };
    let hi = match (a.hi, b.hi) {
        (Some(x), Some(y)) => Some(
            if x <= y {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    };
    match (lo, hi) {
        (Some(l), Some(h)) if l > h => None,
        _ => Some(SpecIntInterval { kind: a.kind, lo, hi }),
    }
}

/// Spec helper: total intersection of two [`SpecIntInterval`]s (returning `None`
/// when their kinds differ or their bounds are disjoint).
pub open spec fn spec_int_interval_intersect(a: SpecIntInterval, b: SpecIntInterval) -> Option<
    SpecIntInterval,
> {
    if a.kind == b.kind {
        spec_int_interval_intersect_same_kind(a, b)
    } else {
        None
    }
}

/// Checked helper for intersecting two integer intervals of the exact same
/// [`IntScalarKind`].
const fn max_opt_i128(a: Option<i128>, b: Option<i128>) -> (out: Option<i128>)
    ensures
        spec_opt_i128_model(out) == match (spec_opt_i128_model(a), spec_opt_i128_model(b)) {
            (Some(x), Some(y)) => Some(
                if x >= y {
                    x
                } else {
                    y
                },
            ),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        },
{
    match (a, b) {
        (Some(x), Some(y)) => Some(
            if x >= y {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

const fn min_opt_i128(a: Option<i128>, b: Option<i128>) -> (out: Option<i128>)
    ensures
        spec_opt_i128_model(out) == match (spec_opt_i128_model(a), spec_opt_i128_model(b)) {
            (Some(x), Some(y)) => Some(
                if x <= y {
                    x
                } else {
                    y
                },
            ),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        },
{
    match (a, b) {
        (Some(x), Some(y)) => Some(
            if x <= y {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

impl IntInterval {
    /// Type invariant: non-inverted bounds (`lo <= hi`).
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_int_interval_valid(spec_opt_i128_model(self.lo), spec_opt_i128_model(self.hi))
    }

    /// Expose the carried validity invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_int_interval_valid(self.model().lo, self.model().hi),
    {
        use_type_invariant(self);
    }

    /// Checked constructor enforcing `lo <= hi` (`VS-SELF-02`, `ARC-L2-02`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when both bounds are `Some`
    /// and `lo > hi`.
    #[expect(
        clippy::collapsible_if,
        reason = "Verus does not support Rust 2024 let-chains in if conditions"
    )]
    pub const fn try_new(kind: IntScalarKind, lo: Option<i128>, hi: Option<i128>) -> (res: Result<
        Self,
        SchemaError,
    >)
        ensures
            res.is_ok() <==> match (lo, hi) {
                (Some(l), Some(h)) => l <= h,
                _ => true,
            },
            match res {
                Ok(iv) => iv.model() == (SpecIntInterval {
                    kind,
                    lo: spec_opt_i128_model(lo),
                    hi: spec_opt_i128_model(hi),
                }),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        if let (Some(l), Some(h)) = (lo, hi) {
            if l > h {
                return Err(SchemaError::InvertedInterval);
            }
        }
        Ok(Self { kind, lo, hi })
    }

    /// Return the integer-regime scalar kind.
    #[inline]
    #[must_use]
    pub const fn kind(&self) -> (k: IntScalarKind)
        ensures
            k == self.model().kind,
    {
        self.kind
    }

    /// Return the optional inclusive lower endpoint.
    #[inline]
    #[must_use]
    pub const fn lo(&self) -> (lo: Option<i128>)
        ensures
            spec_opt_i128_model(lo) == self.model().lo,
    {
        self.lo
    }

    /// Return the optional inclusive upper endpoint.
    #[inline]
    #[must_use]
    pub const fn hi(&self) -> (hi: Option<i128>)
        ensures
            spec_opt_i128_model(hi) == self.model().hi,
    {
        self.hi
    }

    /// Return `(lo, hi)` while proving non-inversion (`lo <= hi` when both `Some`).
    #[inline]
    #[must_use]
    pub const fn bounds(&self) -> (b: (Option<i128>, Option<i128>))
        ensures
            spec_opt_i128_model(b.0) == self.model().lo,
            spec_opt_i128_model(b.1) == self.model().hi,
            match (b.0, b.1) {
                (Some(l), Some(h)) => l <= h,
                _ => true,
            },
    {
        proof {
            use_type_invariant(self);
        }
        (self.lo, self.hi)
    }

    /// Exact integer-domain membership test at `self`'s stored unit.
    #[inline]
    #[must_use]
    pub const fn contains_raw(&self, value: i128) -> (ok: bool)
        ensures
            ok <==> ((match self.model().lo {
                Some(l) => l <= value as int,
                None => true,
            }) && (match self.model().hi {
                Some(h) => value as int <= h,
                None => true,
            })),
    {
        let lo_ok = match self.lo {
            Some(l) => l <= value,
            None => true,
        };
        let hi_ok = match self.hi {
            Some(h) => value <= h,
            None => true,
        };
        lo_ok && hi_ok
    }

    /// Crate-internal intersection of two [`IntInterval`]s of the exact same
    /// [`IntScalarKind`], returning `None` when disjoint.
    ///
    /// External callers must use total [`IntInterval::intersect`].
    #[must_use]
    pub(crate) const fn intersect_same_kind(&self, other: &Self) -> (out: Option<Self>)
        requires
            self.model().kind == other.model().kind,
        ensures
            match out {
                Some(iv) => Some(iv.model()) == spec_int_interval_intersect_same_kind(
                    self.model(),
                    other.model(),
                ) && forall|v: SpecSchemaValue| #[trigger]
                    spec_int_interval_denotes(iv.model(), v) <==> (spec_int_interval_denotes(
                        self.model(),
                        v,
                    ) && spec_int_interval_denotes(other.model(), v)),
                None => spec_int_interval_intersect_same_kind(self.model(), other.model()).is_none()
                    && forall|v: SpecSchemaValue|
                    !(spec_int_interval_denotes(self.model(), v) && spec_int_interval_denotes(
                        other.model(),
                        v,
                    )),
            },
    {
        let lo = max_opt_i128(self.lo, other.lo);
        let hi = min_opt_i128(self.hi, other.hi);
        match Self::try_new(self.kind, lo, hi) {
            Ok(iv) => Some(iv),
            Err(_) => None,
        }
    }

    /// Total, exact intersection of two [`IntInterval`]s, returning `None`
    /// when their kinds differ or their bounds are disjoint.
    #[must_use]
    pub const fn intersect(&self, other: &Self) -> (out: Option<Self>)
        ensures
            out.model() == spec_int_interval_intersect(self.model(), other.model()),
            match out {
                Some(iv) => forall|v: SpecSchemaValue| #[trigger]
                    spec_int_interval_denotes(iv.model(), v) <==> (spec_int_interval_denotes(
                        self.model(),
                        v,
                    ) && spec_int_interval_denotes(other.model(), v)),
                None => forall|v: SpecSchemaValue|
                    !(spec_int_interval_denotes(self.model(), v) && spec_int_interval_denotes(
                        other.model(),
                        v,
                    )),
            },
    {
        if matches!(cmp_int_scalar_kind(self.kind, other.kind), Ordering::Equal) {
            self.intersect_same_kind(other)
        } else {
            None
        }
    }
}

/// Abstract model for [`FloatInterval`].
pub struct SpecFloatInterval {
    /// Optional inclusive canonical non-NaN lower bound bits.
    pub lo: Option<u64>,
    /// Optional inclusive canonical non-NaN upper bound bits.
    pub hi: Option<u64>,
}

/// Map `Option<NonNanCanonicalF64>` to its abstract `Option<u64>` bit model.
pub open spec fn spec_opt_f64_model(opt: Option<NonNanCanonicalF64>) -> Option<u64> {
    match opt {
        Some(v) => Some(v.model()),
        None => None,
    }
}

/// Valid canonical [`FloatInterval`] model predicate: endpoints are canonical
/// non-NaN bit patterns and non-inverted under [`spec_total_order_key`].
pub open spec fn spec_float_interval_valid(lo: Option<u64>, hi: Option<u64>) -> bool {
    (match lo {
        Some(l) => spec_is_canonical_non_nan_bits(l),
        None => true,
    }) && (match hi {
        Some(h) => spec_is_canonical_non_nan_bits(h),
        None => true,
    }) && (match (lo, hi) {
        (Some(l), Some(h)) => spec_total_order_key(l) <= spec_total_order_key(h),
        _ => true,
    })
}

/// Strict canonical ordering on `Option<u64>` float bit patterns (`None < Some(_)`).
pub open spec fn spec_opt_f64_lt(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => spec_total_order_key(x) < spec_total_order_key(y),
        _ => false,
    }
}

fn cmp_opt_canonical_f64(a: Option<NonNanCanonicalF64>, b: Option<NonNanCanonicalF64>) -> (ord:
    Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_opt_f64_lt(spec_opt_f64_model(a), spec_opt_f64_model(b)),
        (ord == Ordering::Equal) <==> (spec_opt_f64_model(a) == spec_opt_f64_model(b)),
        (ord == Ordering::Greater) <==> spec_opt_f64_lt(
            spec_opt_f64_model(b),
            spec_opt_f64_model(a),
        ),
{
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(x), Some(y)) => x.verified_cmp(&y),
    }
}

/// Concrete strict canonical ordering on [`SpecFloatInterval`].
pub open spec fn spec_float_interval_lt(a: SpecFloatInterval, b: SpecFloatInterval) -> bool {
    if a.lo != b.lo {
        spec_opt_f64_lt(a.lo, b.lo)
    } else {
        spec_opt_f64_lt(a.hi, b.hi)
    }
}

/// Exact membership of a `SpecSchemaValue` in a [`SpecFloatInterval`].
///
/// Rejects `NaN` bit patterns and canonicalises `-0.0` to `+0.0` before comparing
/// against the inclusive bounds via [`spec_total_order_key`].
pub open spec fn spec_float_interval_denotes(iv: SpecFloatInterval, val: SpecSchemaValue) -> bool {
    match val {
        SpecSchemaValue::Float(bits) => {
            if !spec_is_non_nan_bits(bits) {
                false
            } else {
                let canon = spec_canonicalize_bits(bits);
                (match iv.lo {
                    Some(l) => spec_total_order_key(l) <= spec_total_order_key(canon),
                    None => true,
                }) && (match iv.hi {
                    Some(h) => spec_total_order_key(canon) <= spec_total_order_key(h),
                    None => true,
                })
            }
        },
        _ => false,
    }
}

/// Sealed IEEE-754 non-NaN canonical float interval (`I_repr = ∅`,
/// `VS-SELF-02`, `ARC-L2-02`).
///
/// Built over Layer 1 [`NonNanCanonicalF64`] so `NaN` endpoints, `-0.0`
/// non-canonical endpoints, cross-regime integers, and inverted bounds are
/// unrepresentable by construction.
///
/// External callers cannot bypass [`FloatInterval::try_new`] via struct literals:
///
/// ```compile_fail
/// use vs_core::{FloatInterval, NonNanCanonicalF64};
///
/// let hi = NonNanCanonicalF64::try_new(1.0).unwrap();
/// let lo = NonNanCanonicalF64::try_new(2.0).unwrap();
/// let _bypass = FloatInterval { lo: Some(lo), hi: Some(hi) };
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct FloatInterval {
    lo: Option<NonNanCanonicalF64>,
    hi: Option<NonNanCanonicalF64>,
}

impl Model for FloatInterval {
    type M = SpecFloatInterval;

    closed spec fn model(&self) -> SpecFloatInterval {
        SpecFloatInterval { lo: spec_opt_f64_model(self.lo), hi: spec_opt_f64_model(self.hi) }
    }
}

impl StableModel for FloatInterval {

}

impl VerifiedClone for FloatInterval {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for FloatInterval {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

impl VerifiedOrd for FloatInterval {
    open spec fn spec_lt(a: SpecFloatInterval, b: SpecFloatInterval) -> bool {
        spec_float_interval_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecFloatInterval) {
    }

    proof fn lemma_ord_transitive(
        a: SpecFloatInterval,
        b: SpecFloatInterval,
        c: SpecFloatInterval,
    ) {
    }

    proof fn lemma_ord_total(a: SpecFloatInterval, b: SpecFloatInterval) {
        if a.lo != b.lo {
            if let (Some(x), Some(y)) = (a.lo, b.lo) {
                if !spec_opt_f64_lt(a.lo, b.lo) && !spec_opt_f64_lt(b.lo, a.lo) {
                    lemma_total_order_key_injective(x, y);
                }
            }
        } else if a.hi != b.hi {
            if let (Some(x), Some(y)) = (a.hi, b.hi) {
                if !spec_opt_f64_lt(a.hi, b.hi) && !spec_opt_f64_lt(b.hi, a.hi) {
                    lemma_total_order_key_injective(x, y);
                }
            }
        }
    }

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let lo_ord = cmp_opt_canonical_f64(self.lo, other.lo);
        if !matches!(lo_ord, Ordering::Equal) {
            return lo_ord;
        }
        cmp_opt_canonical_f64(self.hi, other.hi)
    }
}

const fn max_opt_f64(a: Option<NonNanCanonicalF64>, b: Option<NonNanCanonicalF64>) -> (out: Option<
    NonNanCanonicalF64,
>)
    ensures
        spec_opt_f64_model(out) == match (spec_opt_f64_model(a), spec_opt_f64_model(b)) {
            (Some(x), Some(y)) => Some(
                if spec_total_order_key(x) >= spec_total_order_key(y) {
                    x
                } else {
                    y
                },
            ),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        },
{
    match (a, b) {
        (Some(x), Some(y)) => Some(
            if total_order_key(x.to_bits()) >= total_order_key(y.to_bits()) {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

const fn min_opt_f64(a: Option<NonNanCanonicalF64>, b: Option<NonNanCanonicalF64>) -> (out: Option<
    NonNanCanonicalF64,
>)
    ensures
        spec_opt_f64_model(out) == match (spec_opt_f64_model(a), spec_opt_f64_model(b)) {
            (Some(x), Some(y)) => Some(
                if spec_total_order_key(x) <= spec_total_order_key(y) {
                    x
                } else {
                    y
                },
            ),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        },
{
    match (a, b) {
        (Some(x), Some(y)) => Some(
            if total_order_key(x.to_bits()) <= total_order_key(y.to_bits()) {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

/// Specification of [`FloatInterval::intersect`].
pub open spec fn spec_float_interval_intersect(
    a: SpecFloatInterval,
    b: SpecFloatInterval,
) -> Option<SpecFloatInterval> {
    let lo = match (a.lo, b.lo) {
        (Some(x), Some(y)) => Some(
            if spec_total_order_key(x) >= spec_total_order_key(y) {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    };
    let hi = match (a.hi, b.hi) {
        (Some(x), Some(y)) => Some(
            if spec_total_order_key(x) <= spec_total_order_key(y) {
                x
            } else {
                y
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    };
    match (lo, hi) {
        (Some(l), Some(h)) if spec_total_order_key(l) > spec_total_order_key(h) => None,
        _ => Some(SpecFloatInterval { lo, hi }),
    }
}

impl FloatInterval {
    /// Type invariant: canonical non-NaN endpoints and `lo <= hi`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_float_interval_valid(spec_opt_f64_model(self.lo), spec_opt_f64_model(self.hi))
    }

    /// Expose the carried validity invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_float_interval_valid(self.model().lo, self.model().hi),
    {
        use_type_invariant(self);
    }

    /// Checked constructor over [`NonNanCanonicalF64`] endpoints rejecting
    /// inverted bounds (`lo > hi`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when both bounds are `Some`
    /// and `lo > hi`.
    #[expect(
        clippy::collapsible_if,
        reason = "Verus does not support Rust 2024 let-chains in if conditions"
    )]
    pub const fn try_new(lo: Option<NonNanCanonicalF64>, hi: Option<NonNanCanonicalF64>) -> (res:
        Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> match (spec_opt_f64_model(lo), spec_opt_f64_model(hi)) {
                (Some(l), Some(h)) => spec_total_order_key(l) <= spec_total_order_key(h),
                _ => true,
            },
            match res {
                Ok(iv) => iv.model() == (SpecFloatInterval {
                    lo: spec_opt_f64_model(lo),
                    hi: spec_opt_f64_model(hi),
                }),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        proof {
            if let Some(ref l) = lo {
                l.lemma_model_canonical();
            }
            if let Some(ref h) = hi {
                h.lemma_model_canonical();
            }
        }
        if let (Some(l), Some(h)) = (lo, hi) {
            if total_order_key(l.to_bits()) > total_order_key(h.to_bits()) {
                return Err(SchemaError::InvertedInterval);
            }
        }
        Ok(Self { lo, hi })
    }

    /// Checked constructor from raw `f64` endpoints, rejecting `NaN` with
    /// [`SchemaError::NanEndpoint`], canonicalising `-0.0` to `+0.0`, and
    /// rejecting inverted bounds with [`SchemaError::InvertedInterval`].
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::NanEndpoint`] if either endpoint is `NaN`, or
    /// [`SchemaError::InvertedInterval`] if `lo > hi`.
    pub const fn try_from_f64(lo: Option<f64>, hi: Option<f64>) -> (res: Result<Self, SchemaError>)
        ensures
            match res {
                Ok(iv) => {
                    let lo_ok = match lo {
                        Some(x) => spec_is_non_nan_bits(x.model()),
                        None => true,
                    };
                    let hi_ok = match hi {
                        Some(x) => spec_is_non_nan_bits(x.model()),
                        None => true,
                    };
                    let c_lo = match lo {
                        Some(x) => Some(spec_canonicalize_bits(x.model())),
                        None => None,
                    };
                    let c_hi = match hi {
                        Some(x) => Some(spec_canonicalize_bits(x.model())),
                        None => None,
                    };
                    lo_ok && hi_ok && iv.model() == (SpecFloatInterval { lo: c_lo, hi: c_hi })
                },
                Err(SchemaError::NanEndpoint) => match (lo, hi) {
                    (Some(x), _) if !spec_is_non_nan_bits(x.model()) => true,
                    (_, Some(y)) if !spec_is_non_nan_bits(y.model()) => true,
                    _ => false,
                },
                Err(SchemaError::InvertedInterval) => match (lo, hi) {
                    (Some(x), Some(y)) => spec_is_non_nan_bits(x.model()) && spec_is_non_nan_bits(
                        y.model(),
                    ) && spec_total_order_key(spec_canonicalize_bits(x.model()))
                        > spec_total_order_key(spec_canonicalize_bits(y.model())),
                    _ => false,
                },
                Err(_) => false,
            },
    {
        let c_lo = match lo {
            Some(v) => match NonNanCanonicalF64::try_new(v) {
                Ok(c) => Some(c),
                Err(FloatBitsError::Nan) => return Err(SchemaError::NanEndpoint),
            },
            None => None,
        };
        let c_hi = match hi {
            Some(v) => match NonNanCanonicalF64::try_new(v) {
                Ok(c) => Some(c),
                Err(FloatBitsError::Nan) => return Err(SchemaError::NanEndpoint),
            },
            None => None,
        };
        Self::try_new(c_lo, c_hi)
    }

    /// Return the optional inclusive canonical lower endpoint.
    #[inline]
    #[must_use]
    pub const fn lo(&self) -> (lo: Option<NonNanCanonicalF64>)
        ensures
            spec_opt_f64_model(lo) == self.model().lo,
    {
        self.lo
    }

    /// Return the optional inclusive canonical upper endpoint.
    #[inline]
    #[must_use]
    pub const fn hi(&self) -> (hi: Option<NonNanCanonicalF64>)
        ensures
            spec_opt_f64_model(hi) == self.model().hi,
    {
        self.hi
    }

    /// Return `(lo, hi)` while proving non-inversion (`lo <= hi` when both `Some`).
    #[inline]
    #[must_use]
    pub const fn bounds(&self) -> (b: (Option<NonNanCanonicalF64>, Option<NonNanCanonicalF64>))
        ensures
            spec_opt_f64_model(b.0) == self.model().lo,
            spec_opt_f64_model(b.1) == self.model().hi,
            match (spec_opt_f64_model(b.0), spec_opt_f64_model(b.1)) {
                (Some(l), Some(h)) => spec_total_order_key(l) <= spec_total_order_key(h),
                _ => true,
            },
    {
        proof {
            use_type_invariant(self);
        }
        (self.lo, self.hi)
    }

    /// Exact membership test for a [`NonNanCanonicalF64`].
    #[inline]
    #[must_use]
    pub const fn contains(&self, value: NonNanCanonicalF64) -> (ok: bool)
        ensures
            ok <==> spec_float_interval_denotes(
                self.model(),
                SpecSchemaValue::Float(value.model()),
            ),
    {
        let key = total_order_key(value.to_bits());
        let lo_ok = match self.lo {
            Some(l) => total_order_key(l.to_bits()) <= key,
            None => true,
        };
        let hi_ok = match self.hi {
            Some(h) => key <= total_order_key(h.to_bits()),
            None => true,
        };
        lo_ok && hi_ok
    }

    /// Total, exact intersection of two [`FloatInterval`]s, returning `None`
    /// when disjoint.
    #[must_use]
    pub const fn intersect(&self, other: &Self) -> (out: Option<Self>)
        ensures
            out.model() == spec_float_interval_intersect(self.model(), other.model()),
            match out {
                Some(iv) => forall|v: SpecSchemaValue| #[trigger]
                    spec_float_interval_denotes(iv.model(), v) <==> (spec_float_interval_denotes(
                        self.model(),
                        v,
                    ) && spec_float_interval_denotes(other.model(), v)),
                None => forall|v: SpecSchemaValue|
                    !(spec_float_interval_denotes(self.model(), v) && spec_float_interval_denotes(
                        other.model(),
                        v,
                    )),
            },
    {
        let lo = max_opt_f64(self.lo, other.lo);
        let hi = min_opt_f64(self.hi, other.hi);
        match Self::try_new(lo, hi) {
            Ok(iv) => Some(iv),
            Err(_) => None,
        }
    }
}

/// Abstract model for a canonically reduced decimal endpoint [`DecimalBound`].
pub struct SpecDecimalBound {
    /// Signed unscaled decimal mantissa.
    pub mantissa: int,
    /// Non-negative fractional scale (digits after the decimal point).
    pub scale: u8,
}

/// Canonical decimal-endpoint invariant: `scale == 0 || mantissa % 10 != 0`.
///
/// Notice `mantissa == 0` forces `scale == 0` (since `0 % 10 == 0`), giving a
/// unique canonical zero `(0, 0)` and stripping all trailing fractional zeros.
pub open spec fn spec_decimal_bound_canonical(b: SpecDecimalBound) -> bool {
    b.scale == 0 || b.mantissa % 10 != 0
}

/// Canonical per-endpoint decimal reduction: strips trailing decimal zeros
/// from `mantissa` while `scale > 0`.
pub open spec fn spec_reduce_decimal_bound(mantissa: int, scale: u8) -> SpecDecimalBound
    decreases scale,
{
    if scale > 0 && mantissa % 10 == 0 {
        spec_reduce_decimal_bound(mantissa / 10, (scale - 1) as u8)
    } else {
        SpecDecimalBound { mantissa, scale }
    }
}

/// Exact rational `<` on [`SpecDecimalBound`] (`a.mantissa / 10^a.scale < b.mantissa / 10^b.scale`).
pub open spec fn spec_decimal_val_lt(a: SpecDecimalBound, b: SpecDecimalBound) -> bool {
    a.mantissa * spec_pow10(b.scale as nat) < b.mantissa * spec_pow10(a.scale as nat)
}

/// Exact rational `==` on [`SpecDecimalBound`].
pub open spec fn spec_decimal_val_eq(a: SpecDecimalBound, b: SpecDecimalBound) -> bool {
    a.mantissa * spec_pow10(b.scale as nat) == b.mantissa * spec_pow10(a.scale as nat)
}

/// Exact rational `<=` on [`SpecDecimalBound`].
pub open spec fn spec_decimal_val_le(a: SpecDecimalBound, b: SpecDecimalBound) -> bool {
    a.mantissa * spec_pow10(b.scale as nat) <= b.mantissa * spec_pow10(a.scale as nat)
}

/// Strict total canonical ordering on [`SpecDecimalBound`]: orders by exact
/// rational value first, breaking ties on non-canonical models by `scale`.
///
/// On canonical [`DecimalBound`] values, [`lemma_canonical_decimal_bound_unique`]
/// guarantees rational equality implies structural equality, so this coincides
/// identically with [`spec_decimal_val_lt`].
pub open spec fn spec_decimal_bound_lt(a: SpecDecimalBound, b: SpecDecimalBound) -> bool {
    spec_decimal_val_lt(a, b) || (spec_decimal_val_eq(a, b) && a.scale < b.scale)
}

/// Proves [`spec_reduce_decimal_bound`] produces a canonical bound preserving
/// exact rational value and all cross-scale comparisons.
pub proof fn lemma_reduce_decimal_bound_props(mantissa: int, scale: u8)
    ensures
        ({
            let r = spec_reduce_decimal_bound(mantissa, scale);
            &&& spec_decimal_bound_canonical(r)
            &&& spec_decimal_val_eq(r, SpecDecimalBound { mantissa, scale })
            &&& forall|val_m: int, val_s: nat| #[trigger]
                spec_decimal_le(r.mantissa, r.scale as nat, val_m, val_s) <==> spec_decimal_le(
                    mantissa,
                    scale as nat,
                    val_m,
                    val_s,
                )
            &&& forall|val_m: int, val_s: nat| #[trigger]
                spec_decimal_le(val_m, val_s, r.mantissa, r.scale as nat) <==> spec_decimal_le(
                    val_m,
                    val_s,
                    mantissa,
                    scale as nat,
                )
        }),
    decreases scale,
{
    if scale > 0 && mantissa % 10 == 0 {
        let q = mantissa / 10;
        let prev_s = (scale - 1) as u8;
        lemma_reduce_decimal_bound_props(q, prev_s);
        let r = spec_reduce_decimal_bound(q, prev_s);
        let p_prev = spec_pow10(prev_s as nat);
        let p_r = spec_pow10(r.scale as nat);
        assert(mantissa == 10 * q);
        assert(spec_pow10(scale as nat) == 10 * p_prev);
        assert(r.mantissa * (10 * p_prev) == mantissa * p_r) by (nonlinear_arith)
            requires
                r.mantissa * p_prev == q * p_r,
                mantissa == 10 * q,
        ;
        assert forall|val_m: int, val_s: nat| #[trigger]
            spec_decimal_le(r.mantissa, r.scale as nat, val_m, val_s) <==> spec_decimal_le(
                mantissa,
                scale as nat,
                val_m,
                val_s,
            ) by {
            lemma_div10_step_preserves(scale, mantissa, val_m, val_s);
        };
        assert forall|val_m: int, val_s: nat| #[trigger]
            spec_decimal_le(val_m, val_s, r.mantissa, r.scale as nat) <==> spec_decimal_le(
                val_m,
                val_s,
                mantissa,
                scale as nat,
            ) by {
            lemma_div10_step_preserves(scale, mantissa, val_m, val_s);
        };
    }
}

/// Proves [`spec_reduce_decimal_bound`] is idempotent on canonical bounds.
pub proof fn lemma_reduce_decimal_bound_canonical_idempotent(b: SpecDecimalBound)
    requires
        spec_decimal_bound_canonical(b),
    ensures
        spec_reduce_decimal_bound(b.mantissa, b.scale) == b,
{
}

/// Uniqueness theorem: two canonical [`SpecDecimalBound`] values with equal
/// rational values are structurally identical (`a == b`).
pub proof fn lemma_canonical_decimal_bound_unique(a: SpecDecimalBound, b: SpecDecimalBound)
    requires
        spec_decimal_bound_canonical(a),
        spec_decimal_bound_canonical(b),
        spec_decimal_val_eq(a, b),
    ensures
        a == b,
{
    if a.scale == b.scale {
        lemma_pow10_pos(a.scale as nat);
        let p = spec_pow10(a.scale as nat);
        assert(a.mantissa == b.mantissa) by (nonlinear_arith)
            requires
                p >= 1,
                a.mantissa * p == b.mantissa * p,
        ;
    } else if a.scale < b.scale {
        let d = (b.scale - a.scale) as nat;
        lemma_pow10_pos(a.scale as nat);
        lemma_pow10_add(a.scale as nat, d);
        let pa = spec_pow10(a.scale as nat);
        let pd = spec_pow10(d);
        let pd_prev = spec_pow10((d - 1) as nat);
        assert(pd == 10 * pd_prev);
        assert(spec_pow10(b.scale as nat) == pa * pd);
        assert(b.mantissa == a.mantissa * pd) by (nonlinear_arith)
            requires
                pa >= 1,
                a.mantissa * (pa * pd) == b.mantissa * pa,
        ;
        assert(b.mantissa == 10 * (a.mantissa * pd_prev)) by (nonlinear_arith)
            requires
                b.mantissa == a.mantissa * pd,
                pd == 10 * pd_prev,
        ;
        assert(b.mantissa % 10 == 0);
    } else {
        let d = (a.scale - b.scale) as nat;
        lemma_pow10_pos(b.scale as nat);
        lemma_pow10_add(b.scale as nat, d);
        let pb = spec_pow10(b.scale as nat);
        let pd = spec_pow10(d);
        let pd_prev = spec_pow10((d - 1) as nat);
        assert(pd == 10 * pd_prev);
        assert(spec_pow10(a.scale as nat) == pb * pd);
        assert(a.mantissa == b.mantissa * pd) by (nonlinear_arith)
            requires
                pb >= 1,
                a.mantissa * pb == b.mantissa * (pb * pd),
        ;
        assert(a.mantissa == 10 * (b.mantissa * pd_prev)) by (nonlinear_arith)
            requires
                a.mantissa == b.mantissa * pd,
                pd == 10 * pd_prev,
        ;
        assert(a.mantissa % 10 == 0);
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::integer_division_remainder_used,
    reason = "Verus proves cur_s > 0 before decrement and divisor is nonzero constant 10"
)]
const fn reduce_decimal_bound_exec(mantissa: i128, scale: u8) -> (out: (i128, u8))
    ensures
        (SpecDecimalBound { mantissa: out.0 as int, scale: out.1 }) == spec_reduce_decimal_bound(
            mantissa as int,
            scale,
        ),
{
    let mut cur_m = mantissa;
    let mut cur_s = scale;
    while cur_s > 0
        invariant
            spec_reduce_decimal_bound(cur_m as int, cur_s) == spec_reduce_decimal_bound(
                mantissa as int,
                scale,
            ),
        decreases cur_s,
    {
        proof {
            lemma_i128_rem10_zero(cur_m);
        }
        if cur_m % 10 == 0 {
            proof {
                lemma_i128_exact_div10(cur_m);
            }
            cur_m /= 10;
            cur_s -= 1;
        } else {
            return (cur_m, cur_s);
        }
    }
    (cur_m, 0)
}

/// Sealed canonically reduced decimal endpoint `mantissa / 10^scale`
/// (`I_repr = ∅`, `VS-SELF-02`, `ARC-L2-02`).
///
/// Enforces `scale == 0 || mantissa % 10 != 0`, guaranteeing a unique canonical
/// zero `(0, 0)` and stripping all trailing fractional zeros so rationally equal
/// endpoints are structurally identical (`1.0 == 1.00 == 1`).
///
/// External callers cannot bypass [`DecimalBound::new`] via struct literals:
///
/// ```compile_fail
/// use vs_core::DecimalBound;
///
/// let _bypass = DecimalBound { mantissa: 10, scale: 1 };
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct DecimalBound {
    mantissa: i128,
    scale: u8,
}

impl Model for DecimalBound {
    type M = SpecDecimalBound;

    closed spec fn model(&self) -> SpecDecimalBound {
        SpecDecimalBound { mantissa: self.mantissa as int, scale: self.scale }
    }
}

impl StableModel for DecimalBound {

}

impl VerifiedClone for DecimalBound {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DecimalBound {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

impl VerifiedOrd for DecimalBound {
    open spec fn spec_lt(a: SpecDecimalBound, b: SpecDecimalBound) -> bool {
        spec_decimal_bound_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecDecimalBound) {
    }

    proof fn lemma_ord_transitive(a: SpecDecimalBound, b: SpecDecimalBound, c: SpecDecimalBound) {
        lemma_pow10_pos(a.scale as nat);
        lemma_pow10_pos(b.scale as nat);
        lemma_pow10_pos(c.scale as nat);
        let pa = spec_pow10(a.scale as nat);
        let pb = spec_pow10(b.scale as nat);
        let pc = spec_pow10(c.scale as nat);
        if spec_decimal_val_lt(a, b) && spec_decimal_val_lt(b, c) {
            assert(a.mantissa * pc < c.mantissa * pa) by (nonlinear_arith)
                requires
                    pa >= 1,
                    pb >= 1,
                    pc >= 1,
                    a.mantissa * pb < b.mantissa * pa,
                    b.mantissa * pc < c.mantissa * pb,
            ;
        } else if spec_decimal_val_lt(a, b) && spec_decimal_val_eq(b, c) {
            assert(a.mantissa * pc < c.mantissa * pa) by (nonlinear_arith)
                requires
                    pa >= 1,
                    pb >= 1,
                    pc >= 1,
                    a.mantissa * pb < b.mantissa * pa,
                    b.mantissa * pc == c.mantissa * pb,
            ;
        } else if spec_decimal_val_eq(a, b) && spec_decimal_val_lt(b, c) {
            assert(a.mantissa * pc < c.mantissa * pa) by (nonlinear_arith)
                requires
                    pa >= 1,
                    pb >= 1,
                    pc >= 1,
                    a.mantissa * pb == b.mantissa * pa,
                    b.mantissa * pc < c.mantissa * pb,
            ;
        } else {
            assert(a.mantissa * pc == c.mantissa * pa) by (nonlinear_arith)
                requires
                    pa >= 1,
                    pb >= 1,
                    pc >= 1,
                    a.mantissa * pb == b.mantissa * pa,
                    b.mantissa * pc == c.mantissa * pb,
            ;
        }
    }

    proof fn lemma_ord_total(a: SpecDecimalBound, b: SpecDecimalBound) {
        if spec_decimal_val_eq(a, b) && a.scale == b.scale {
            lemma_pow10_pos(a.scale as nat);
            let p = spec_pow10(a.scale as nat);
            assert(a.mantissa == b.mantissa) by (nonlinear_arith)
                requires
                    p >= 1,
                    a.mantissa * p == b.mantissa * p,
            ;
        }
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let ord = self.cmp_value(*other);
        proof {
            if matches!(ord, Ordering::Equal) {
                lemma_canonical_decimal_bound_unique(self.model(), other.model());
            } else if matches!(ord, Ordering::Greater) {
                assert(!spec_decimal_bound_lt(self.model(), other.model()));
            }
        }
        ord
    }
}

impl DecimalBound {
    /// Type invariant: canonical reduced form (`scale == 0 || mantissa % 10 != 0`).
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_decimal_bound_canonical(self.model())
    }

    /// Expose canonicality of this decimal endpoint in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_decimal_bound_canonical(self.model()),
    {
        use_type_invariant(self);
    }

    /// Total constructor reducing `(mantissa, scale)` to its unique canonical form.
    #[inline]
    #[must_use]
    pub const fn new(mantissa: i128, scale: u8) -> (out: Self)
        ensures
            out.model() == spec_reduce_decimal_bound(mantissa as int, scale),
            spec_decimal_bound_canonical(out.model()),
            spec_decimal_val_eq(out.model(), SpecDecimalBound { mantissa: mantissa as int, scale }),
    {
        let (m, s) = reduce_decimal_bound_exec(mantissa, scale);
        proof {
            lemma_reduce_decimal_bound_props(mantissa as int, scale);
        }
        Self { mantissa: m, scale: s }
    }

    /// Return the canonically reduced signed mantissa.
    #[inline]
    #[must_use]
    pub const fn mantissa(self) -> (m: i128)
        ensures
            m as int == self.model().mantissa,
    {
        self.mantissa
    }

    /// Return the canonically reduced fractional scale.
    #[inline]
    #[must_use]
    pub const fn scale(self) -> (s: u8)
        ensures
            s == self.model().scale,
    {
        self.scale
    }

    /// Total, exact, overflow-free rational comparison between two
    /// [`DecimalBound`] endpoints across arbitrary `(i128, u8)` pairs.
    #[expect(
        clippy::as_conversions,
        reason = "u8 -> u32 widening is lossless and required inside const fn"
    )]
    #[inline]
    #[must_use]
    pub const fn cmp_value(self, other: Self) -> (ord: Ordering)
        ensures
            (ord == Ordering::Less) <==> spec_decimal_val_lt(self.model(), other.model()),
            (ord == Ordering::Equal) <==> spec_decimal_val_eq(self.model(), other.model()),
            (ord == Ordering::Greater) <==> spec_decimal_val_lt(other.model(), self.model()),
    {
        let lhs = ScaledDecimal::new(self.mantissa, self.scale as u32);
        let rhs = ScaledDecimal::new(other.mantissa, other.scale as u32);
        let ord = lhs.cmp_value(rhs);
        proof {
            lemma_schema_engine_pow10_eq(self.scale as nat);
            lemma_schema_engine_pow10_eq(other.scale as nat);
            assert(engine_decimal_lt(lhs.model(), rhs.model()) <==> spec_decimal_val_lt(
                self.model(),
                other.model(),
            ));
            assert(engine_decimal_eq(lhs.model(), rhs.model()) <==> spec_decimal_val_eq(
                self.model(),
                other.model(),
            ));
            assert(engine_decimal_lt(rhs.model(), lhs.model()) <==> spec_decimal_val_lt(
                other.model(),
                self.model(),
            ));
        }
        ord
    }
}

/// Abstract model for [`DecimalInterval`].
pub struct SpecDecimalInterval {
    /// Optional inclusive canonically reduced lower bound.
    pub lo: Option<SpecDecimalBound>,
    /// Optional inclusive canonically reduced upper bound.
    pub hi: Option<SpecDecimalBound>,
}

/// Map `Option<DecimalBound>` to its abstract `Option<SpecDecimalBound>` model.
pub open spec fn spec_opt_decimal_bound_model(opt: Option<DecimalBound>) -> Option<
    SpecDecimalBound,
> {
    match opt {
        Some(b) => Some(b.model()),
        None => None,
    }
}

/// Valid canonical [`DecimalInterval`] model predicate: endpoints are canonical
/// reduced decimal bounds and non-inverted (`lo <= hi` rationally).
pub open spec fn spec_decimal_interval_valid(
    lo: Option<SpecDecimalBound>,
    hi: Option<SpecDecimalBound>,
) -> bool {
    (match lo {
        Some(l) => spec_decimal_bound_canonical(l),
        None => true,
    }) && (match hi {
        Some(h) => spec_decimal_bound_canonical(h),
        None => true,
    }) && (match (lo, hi) {
        (Some(l), Some(h)) => spec_decimal_val_le(l, h),
        _ => true,
    })
}

/// Strict canonical ordering on `Option<SpecDecimalBound>` (`None < Some(_)`).
pub open spec fn spec_opt_decimal_bound_lt(
    a: Option<SpecDecimalBound>,
    b: Option<SpecDecimalBound>,
) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => spec_decimal_bound_lt(x, y),
        _ => false,
    }
}

fn cmp_opt_decimal_bound(a: Option<DecimalBound>, b: Option<DecimalBound>) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_opt_decimal_bound_lt(
            spec_opt_decimal_bound_model(a),
            spec_opt_decimal_bound_model(b),
        ),
        (ord == Ordering::Equal) <==> (spec_opt_decimal_bound_model(a)
            == spec_opt_decimal_bound_model(b)),
        (ord == Ordering::Greater) <==> spec_opt_decimal_bound_lt(
            spec_opt_decimal_bound_model(b),
            spec_opt_decimal_bound_model(a),
        ),
{
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(x), Some(y)) => x.verified_cmp(&y),
    }
}

/// Concrete strict canonical ordering on [`SpecDecimalInterval`].
pub open spec fn spec_decimal_interval_lt(a: SpecDecimalInterval, b: SpecDecimalInterval) -> bool {
    if a.lo != b.lo {
        spec_opt_decimal_bound_lt(a.lo, b.lo)
    } else {
        spec_opt_decimal_bound_lt(a.hi, b.hi)
    }
}

/// Exact membership of a `SpecSchemaValue` in a [`SpecDecimalInterval`].
pub open spec fn spec_decimal_interval_denotes(
    iv: SpecDecimalInterval,
    val: SpecSchemaValue,
) -> bool {
    match val {
        SpecSchemaValue::Decimal { mantissa, scale } => {
            (match iv.lo {
                Some(l) => spec_decimal_le(l.mantissa, l.scale as nat, mantissa, scale),
                None => true,
            }) && (match iv.hi {
                Some(h) => spec_decimal_le(mantissa, scale, h.mantissa, h.scale as nat),
                None => true,
            })
        },
        _ => false,
    }
}

/// Tightest (greatest) optional lower bound on [`SpecDecimalBound`].
pub open spec fn spec_max_opt_decimal_bound(
    a: Option<SpecDecimalBound>,
    b: Option<SpecDecimalBound>,
) -> Option<SpecDecimalBound> {
    match (a, b) {
        (Some(x), Some(y)) => Some(
            if spec_decimal_val_lt(x, y) {
                y
            } else {
                x
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

/// Tightest (least) optional upper bound on [`SpecDecimalBound`].
pub open spec fn spec_min_opt_decimal_bound(
    a: Option<SpecDecimalBound>,
    b: Option<SpecDecimalBound>,
) -> Option<SpecDecimalBound> {
    match (a, b) {
        (Some(x), Some(y)) => Some(
            if spec_decimal_val_lt(y, x) {
                y
            } else {
                x
            },
        ),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

/// Total, exact, overflow-free intersection of two [`SpecDecimalInterval`]s.
#[verifier::opaque]
pub open spec fn spec_decimal_interval_intersect(
    a: SpecDecimalInterval,
    b: SpecDecimalInterval,
) -> Option<SpecDecimalInterval> {
    let lo = spec_max_opt_decimal_bound(a.lo, b.lo);
    let hi = spec_min_opt_decimal_bound(a.hi, b.hi);
    match (lo, hi) {
        (Some(l), Some(h)) if spec_decimal_val_lt(h, l) => None,
        _ => Some(SpecDecimalInterval { lo, hi }),
    }
}

/// Canonical validity preservation of [`spec_decimal_interval_intersect`].
pub proof fn lemma_spec_decimal_interval_intersect_valid(
    a: SpecDecimalInterval,
    b: SpecDecimalInterval,
)
    requires
        spec_decimal_interval_valid(a.lo, a.hi),
        spec_decimal_interval_valid(b.lo, b.hi),
    ensures
        match spec_decimal_interval_intersect(a, b) {
            Some(iv) => spec_decimal_interval_valid(iv.lo, iv.hi),
            None => true,
        },
{
    reveal(spec_decimal_interval_intersect);
}

/// Denotational soundness of [`spec_decimal_interval_intersect`].
pub proof fn lemma_spec_decimal_interval_intersect_denotes(
    a: SpecDecimalInterval,
    b: SpecDecimalInterval,
    v: SpecSchemaValue,
)
    ensures
        match spec_decimal_interval_intersect(a, b) {
            Some(iv) => spec_decimal_interval_denotes(iv, v) <==> (spec_decimal_interval_denotes(
                a,
                v,
            ) && spec_decimal_interval_denotes(b, v)),
            None => !(spec_decimal_interval_denotes(a, v) && spec_decimal_interval_denotes(b, v)),
        },
{
    reveal(spec_decimal_interval_intersect);
    if let SpecSchemaValue::Decimal { mantissa, scale } = v {
        let lo = spec_max_opt_decimal_bound(a.lo, b.lo);
        let hi = spec_min_opt_decimal_bound(a.hi, b.hi);
        if let (Some(x), Some(y)) = (a.lo, b.lo) {
            if spec_decimal_val_lt(x, y) {
                if spec_decimal_le(y.mantissa, y.scale as nat, mantissa, scale) {
                    lemma_decimal_le_trans(
                        x.mantissa,
                        x.scale as nat,
                        y.mantissa,
                        y.scale as nat,
                        mantissa,
                        scale,
                    );
                }
            } else {
                if spec_decimal_le(x.mantissa, x.scale as nat, mantissa, scale) {
                    lemma_decimal_le_trans(
                        y.mantissa,
                        y.scale as nat,
                        x.mantissa,
                        x.scale as nat,
                        mantissa,
                        scale,
                    );
                }
            }
        }
        if let (Some(x), Some(y)) = (a.hi, b.hi) {
            if spec_decimal_val_lt(y, x) {
                if spec_decimal_le(mantissa, scale, y.mantissa, y.scale as nat) {
                    lemma_decimal_le_trans(
                        mantissa,
                        scale,
                        y.mantissa,
                        y.scale as nat,
                        x.mantissa,
                        x.scale as nat,
                    );
                }
            } else {
                if spec_decimal_le(mantissa, scale, x.mantissa, x.scale as nat) {
                    lemma_decimal_le_trans(
                        mantissa,
                        scale,
                        x.mantissa,
                        x.scale as nat,
                        y.mantissa,
                        y.scale as nat,
                    );
                }
            }
        }
        if let (Some(l), Some(h)) = (lo, hi) {
            if spec_decimal_val_lt(h, l) {
                if spec_decimal_interval_denotes(a, v) && spec_decimal_interval_denotes(b, v) {
                    lemma_decimal_lt_le_contradict(
                        l.mantissa,
                        l.scale as nat,
                        h.mantissa,
                        h.scale as nat,
                        mantissa,
                        scale,
                    );
                }
            }
        }
    }
}

/// Idempotence of [`spec_decimal_interval_intersect`] on canonical intervals.
pub proof fn lemma_decimal_interval_intersect_self(a: SpecDecimalInterval)
    requires
        spec_decimal_interval_valid(a.lo, a.hi),
    ensures
        spec_decimal_interval_intersect(a, a) == Some(a),
{
    reveal(spec_decimal_interval_intersect);
}

/// Commutativity of [`spec_decimal_interval_intersect`] on canonical intervals.
pub proof fn lemma_decimal_interval_intersect_comm(a: SpecDecimalInterval, b: SpecDecimalInterval)
    requires
        spec_decimal_interval_valid(a.lo, a.hi),
        spec_decimal_interval_valid(b.lo, b.hi),
    ensures
        spec_decimal_interval_intersect(a, b) == spec_decimal_interval_intersect(b, a),
{
    reveal(spec_decimal_interval_intersect);
    if let (Some(x), Some(y)) = (a.lo, b.lo) {
        if spec_decimal_val_eq(x, y) {
            lemma_canonical_decimal_bound_unique(x, y);
        }
    }
    if let (Some(x), Some(y)) = (a.hi, b.hi) {
        if spec_decimal_val_eq(x, y) {
            lemma_canonical_decimal_bound_unique(x, y);
        }
    }
}

proof fn lemma_decimal_val_lt_trans(x: SpecDecimalBound, y: SpecDecimalBound, z: SpecDecimalBound)
    requires
        spec_decimal_val_lt(x, y),
        spec_decimal_val_lt(y, z),
    ensures
        spec_decimal_val_lt(x, z),
{
    lemma_pow10_pos(x.scale as nat);
    lemma_pow10_pos(y.scale as nat);
    lemma_pow10_pos(z.scale as nat);
    let px = spec_pow10(x.scale as nat);
    let py = spec_pow10(y.scale as nat);
    let pz = spec_pow10(z.scale as nat);
    assert(x.mantissa * pz < z.mantissa * px) by (nonlinear_arith)
        requires
            px >= 1,
            py >= 1,
            pz >= 1,
            x.mantissa * py < y.mantissa * px,
            y.mantissa * pz < z.mantissa * py,
    ;
}

proof fn lemma_max_opt_decimal_bound_assoc(
    a: Option<SpecDecimalBound>,
    b: Option<SpecDecimalBound>,
    c: Option<SpecDecimalBound>,
)
    requires
        match a {
            Some(x) => spec_decimal_bound_canonical(x),
            None => true,
        },
        match b {
            Some(x) => spec_decimal_bound_canonical(x),
            None => true,
        },
        match c {
            Some(x) => spec_decimal_bound_canonical(x),
            None => true,
        },
    ensures
        spec_max_opt_decimal_bound(spec_max_opt_decimal_bound(a, b), c)
            == spec_max_opt_decimal_bound(a, spec_max_opt_decimal_bound(b, c)),
{
    if let (Some(x), Some(y), Some(z)) = (a, b, c) {
        if spec_decimal_val_lt(x, y) && spec_decimal_val_lt(y, z) {
            lemma_decimal_val_lt_trans(x, y, z);
        }
        if spec_decimal_val_lt(x, z) && spec_decimal_val_lt(z, y) {
            lemma_decimal_val_lt_trans(x, z, y);
        }
        if spec_decimal_val_lt(y, x) && spec_decimal_val_lt(x, z) {
            lemma_decimal_val_lt_trans(y, x, z);
        }
        if spec_decimal_val_lt(y, z) && spec_decimal_val_lt(z, x) {
            lemma_decimal_val_lt_trans(y, z, x);
        }
        if spec_decimal_val_lt(z, x) && spec_decimal_val_lt(x, y) {
            lemma_decimal_val_lt_trans(z, x, y);
        }
        if spec_decimal_val_lt(z, y) && spec_decimal_val_lt(y, x) {
            lemma_decimal_val_lt_trans(z, y, x);
        }
        if spec_decimal_val_eq(x, y) {
            lemma_canonical_decimal_bound_unique(x, y);
        }
        if spec_decimal_val_eq(y, z) {
            lemma_canonical_decimal_bound_unique(y, z);
        }
        if spec_decimal_val_eq(x, z) {
            lemma_canonical_decimal_bound_unique(x, z);
        }
    }
}

proof fn lemma_min_opt_decimal_bound_assoc(
    a: Option<SpecDecimalBound>,
    b: Option<SpecDecimalBound>,
    c: Option<SpecDecimalBound>,
)
    requires
        match a {
            Some(x) => spec_decimal_bound_canonical(x),
            None => true,
        },
        match b {
            Some(x) => spec_decimal_bound_canonical(x),
            None => true,
        },
        match c {
            Some(x) => spec_decimal_bound_canonical(x),
            None => true,
        },
    ensures
        spec_min_opt_decimal_bound(spec_min_opt_decimal_bound(a, b), c)
            == spec_min_opt_decimal_bound(a, spec_min_opt_decimal_bound(b, c)),
{
    if let (Some(x), Some(y), Some(z)) = (a, b, c) {
        if spec_decimal_val_lt(x, y) && spec_decimal_val_lt(y, z) {
            lemma_decimal_val_lt_trans(x, y, z);
        }
        if spec_decimal_val_lt(x, z) && spec_decimal_val_lt(z, y) {
            lemma_decimal_val_lt_trans(x, z, y);
        }
        if spec_decimal_val_lt(y, x) && spec_decimal_val_lt(x, z) {
            lemma_decimal_val_lt_trans(y, x, z);
        }
        if spec_decimal_val_lt(y, z) && spec_decimal_val_lt(z, x) {
            lemma_decimal_val_lt_trans(y, z, x);
        }
        if spec_decimal_val_lt(z, x) && spec_decimal_val_lt(x, y) {
            lemma_decimal_val_lt_trans(z, x, y);
        }
        if spec_decimal_val_lt(z, y) && spec_decimal_val_lt(y, x) {
            lemma_decimal_val_lt_trans(z, y, x);
        }
        if spec_decimal_val_eq(x, y) {
            lemma_canonical_decimal_bound_unique(x, y);
        }
        if spec_decimal_val_eq(y, z) {
            lemma_canonical_decimal_bound_unique(y, z);
        }
        if spec_decimal_val_eq(x, z) {
            lemma_canonical_decimal_bound_unique(x, z);
        }
    }
}

/// Structural associativity of [`spec_decimal_interval_intersect`] across ALL
/// valid per-endpoint reduced decimal intervals (zero overflow, zero exceptions).
pub proof fn lemma_decimal_interval_intersect_assoc(
    a: SpecDecimalInterval,
    b: SpecDecimalInterval,
    c: SpecDecimalInterval,
)
    requires
        spec_decimal_interval_valid(a.lo, a.hi),
        spec_decimal_interval_valid(b.lo, b.hi),
        spec_decimal_interval_valid(c.lo, c.hi),
    ensures
        ({
            let lhs = match spec_decimal_interval_intersect(a, b) {
                Some(ab) => spec_decimal_interval_intersect(ab, c),
                None => None,
            };
            let rhs = match spec_decimal_interval_intersect(b, c) {
                Some(bc) => spec_decimal_interval_intersect(a, bc),
                None => None,
            };
            lhs == rhs
        }),
{
    reveal(spec_decimal_interval_intersect);
    lemma_max_opt_decimal_bound_assoc(a.lo, b.lo, c.lo);
    lemma_min_opt_decimal_bound_assoc(a.hi, b.hi, c.hi);
    let lo_ab = spec_max_opt_decimal_bound(a.lo, b.lo);
    let lo_bc = spec_max_opt_decimal_bound(b.lo, c.lo);
    let lo_l = spec_max_opt_decimal_bound(lo_ab, c.lo);
    let lo_r = spec_max_opt_decimal_bound(a.lo, lo_bc);
    let hi_ab = spec_min_opt_decimal_bound(a.hi, b.hi);
    let hi_bc = spec_min_opt_decimal_bound(b.hi, c.hi);
    let hi_l = spec_min_opt_decimal_bound(hi_ab, c.hi);
    let hi_r = spec_min_opt_decimal_bound(a.hi, hi_bc);
    if let (Some(l_ab), Some(h_ab)) = (lo_ab, hi_ab) {
        if spec_decimal_val_lt(h_ab, l_ab) {
            if let (Some(l), Some(h)) = (lo_r, hi_r) {
                if spec_decimal_val_le(l, h) {
                    lemma_decimal_le_trans(
                        l_ab.mantissa,
                        l_ab.scale as nat,
                        l.mantissa,
                        l.scale as nat,
                        h.mantissa,
                        h.scale as nat,
                    );
                    lemma_decimal_le_trans(
                        l_ab.mantissa,
                        l_ab.scale as nat,
                        h.mantissa,
                        h.scale as nat,
                        h_ab.mantissa,
                        h_ab.scale as nat,
                    );
                    assert(false);
                }
            }
        }
    }
    if let (Some(l_bc), Some(h_bc)) = (lo_bc, hi_bc) {
        if spec_decimal_val_lt(h_bc, l_bc) {
            if let (Some(l), Some(h)) = (lo_l, hi_l) {
                if spec_decimal_val_le(l, h) {
                    lemma_decimal_le_trans(
                        l_bc.mantissa,
                        l_bc.scale as nat,
                        l.mantissa,
                        l.scale as nat,
                        h.mantissa,
                        h.scale as nat,
                    );
                    lemma_decimal_le_trans(
                        l_bc.mantissa,
                        l_bc.scale as nat,
                        h.mantissa,
                        h.scale as nat,
                        h_bc.mantissa,
                        h_bc.scale as nat,
                    );
                    assert(false);
                }
            }
        }
    }
}

const fn max_opt_decimal_bound(a: Option<DecimalBound>, b: Option<DecimalBound>) -> (out: Option<
    DecimalBound,
>)
    ensures
        spec_opt_decimal_bound_model(out) == spec_max_opt_decimal_bound(
            spec_opt_decimal_bound_model(a),
            spec_opt_decimal_bound_model(b),
        ),
{
    match (a, b) {
        (Some(x), Some(y)) => match x.cmp_value(y) {
            Ordering::Less => Some(y),
            Ordering::Equal | Ordering::Greater => Some(x),
        },
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

const fn min_opt_decimal_bound(a: Option<DecimalBound>, b: Option<DecimalBound>) -> (out: Option<
    DecimalBound,
>)
    ensures
        spec_opt_decimal_bound_model(out) == spec_min_opt_decimal_bound(
            spec_opt_decimal_bound_model(a),
            spec_opt_decimal_bound_model(b),
        ),
{
    match (a, b) {
        (Some(x), Some(y)) => match x.cmp_value(y) {
            Ordering::Greater => Some(y),
            Ordering::Less | Ordering::Equal => Some(x),
        },
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

/// Sealed fixed-point decimal interval with independent canonically reduced
/// per-endpoint scales (`I_repr = ∅`, `VS-SELF-02`, `ARC-L2-02`).
///
/// Storing each endpoint as a canonically reduced [`DecimalBound`] makes
/// intersection total, overflow-free, commutative, idempotent, and structurally
/// associative across arbitrary `i128` mantissas and `u8` scales (`0..=255`).
///
/// External callers cannot bypass [`DecimalInterval::try_new`] via struct literals:
///
/// ```compile_fail
/// use vs_core::DecimalInterval;
///
/// let _bypass = DecimalInterval { lo: None, hi: None };
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct DecimalInterval {
    lo: Option<DecimalBound>,
    hi: Option<DecimalBound>,
}

impl Model for DecimalInterval {
    type M = SpecDecimalInterval;

    closed spec fn model(&self) -> SpecDecimalInterval {
        SpecDecimalInterval {
            lo: spec_opt_decimal_bound_model(self.lo),
            hi: spec_opt_decimal_bound_model(self.hi),
        }
    }
}

impl StableModel for DecimalInterval {

}

impl VerifiedClone for DecimalInterval {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DecimalInterval {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

impl VerifiedOrd for DecimalInterval {
    open spec fn spec_lt(a: SpecDecimalInterval, b: SpecDecimalInterval) -> bool {
        spec_decimal_interval_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecDecimalInterval) {
        if let Some(x) = a.lo {
            <DecimalBound as VerifiedOrd>::lemma_ord_irreflexive(x);
        }
        if let Some(x) = a.hi {
            <DecimalBound as VerifiedOrd>::lemma_ord_irreflexive(x);
        }
    }

    proof fn lemma_ord_transitive(
        a: SpecDecimalInterval,
        b: SpecDecimalInterval,
        c: SpecDecimalInterval,
    ) {
        if a.lo != b.lo && b.lo != c.lo {
            if let (Some(x), Some(y), Some(z)) = (a.lo, b.lo, c.lo) {
                <DecimalBound as VerifiedOrd>::lemma_ord_transitive(x, y, z);
            }
        } else if a.lo == b.lo && b.lo == c.lo {
            if let (Some(x), Some(y), Some(z)) = (a.hi, b.hi, c.hi) {
                <DecimalBound as VerifiedOrd>::lemma_ord_transitive(x, y, z);
            }
        }
    }

    proof fn lemma_ord_total(a: SpecDecimalInterval, b: SpecDecimalInterval) {
        if a.lo != b.lo {
            if let (Some(x), Some(y)) = (a.lo, b.lo) {
                <DecimalBound as VerifiedOrd>::lemma_ord_total(x, y);
            }
        } else if a.hi != b.hi {
            if let (Some(x), Some(y)) = (a.hi, b.hi) {
                <DecimalBound as VerifiedOrd>::lemma_ord_total(x, y);
            }
        }
    }

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let lo_ord = cmp_opt_decimal_bound(self.lo, other.lo);
        if !matches!(lo_ord, Ordering::Equal) {
            return lo_ord;
        }
        cmp_opt_decimal_bound(self.hi, other.hi)
    }
}

impl DecimalInterval {
    /// Type invariant: canonical reduced endpoints and `lo <= hi`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_decimal_interval_valid(
            spec_opt_decimal_bound_model(self.lo),
            spec_opt_decimal_bound_model(self.hi),
        )
    }

    /// Expose the carried validity invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_decimal_interval_valid(self.model().lo, self.model().hi),
    {
        use_type_invariant(self);
    }

    /// Checked constructor over canonically reduced [`DecimalBound`] endpoints
    /// rejecting inverted bounds (`lo > hi`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when both bounds are `Some`
    /// and `lo > hi` rationally.
    #[expect(
        clippy::collapsible_if,
        reason = "Verus does not support Rust 2024 let-chains in if conditions"
    )]
    pub const fn try_new(lo: Option<DecimalBound>, hi: Option<DecimalBound>) -> (res: Result<
        Self,
        SchemaError,
    >)
        ensures
            res.is_ok() <==> match (
                spec_opt_decimal_bound_model(lo),
                spec_opt_decimal_bound_model(hi),
            ) {
                (Some(l), Some(h)) => spec_decimal_val_le(l, h),
                _ => true,
            },
            match res {
                Ok(iv) => iv.model() == (SpecDecimalInterval {
                    lo: spec_opt_decimal_bound_model(lo),
                    hi: spec_opt_decimal_bound_model(hi),
                }),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        proof {
            if let Some(ref l) = lo {
                l.lemma_wf();
            }
            if let Some(ref h) = hi {
                h.lemma_wf();
            }
        }
        if let (Some(l), Some(h)) = (lo, hi) {
            if matches!(l.cmp_value(h), Ordering::Greater) {
                return Err(SchemaError::InvertedInterval);
            }
        }
        Ok(Self { lo, hi })
    }

    /// Convenience constructor from shared-scale optional `(lo, hi)` mantissas,
    /// reducing each endpoint independently to its canonical [`DecimalBound`].
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when both bounds are `Some`
    /// and `lo > hi`.
    pub const fn try_from_scaled(scale: u8, lo: Option<i128>, hi: Option<i128>) -> (res: Result<
        Self,
        SchemaError,
    >)
        ensures
            res.is_ok() <==> match (lo, hi) {
                (Some(l), Some(h)) => l <= h,
                _ => true,
            },
            match res {
                Ok(iv) => iv.model() == (SpecDecimalInterval {
                    lo: match lo {
                        Some(l) => Some(spec_reduce_decimal_bound(l as int, scale)),
                        None => None,
                    },
                    hi: match hi {
                        Some(h) => Some(spec_reduce_decimal_bound(h as int, scale)),
                        None => None,
                    },
                }),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        let c_lo = match lo {
            Some(l) => Some(DecimalBound::new(l, scale)),
            None => None,
        };
        let c_hi = match hi {
            Some(h) => Some(DecimalBound::new(h, scale)),
            None => None,
        };
        proof {
            if let (Some(l), Some(h)) = (lo, hi) {
                let rl = spec_reduce_decimal_bound(l as int, scale);
                let rh = spec_reduce_decimal_bound(h as int, scale);
                lemma_reduce_decimal_bound_props(l as int, scale);
                lemma_reduce_decimal_bound_props(h as int, scale);
                lemma_pow10_pos(scale as nat);
                lemma_pow10_pos(rl.scale as nat);
                lemma_pow10_pos(rh.scale as nat);
                let ps = spec_pow10(scale as nat);
                let pl = spec_pow10(rl.scale as nat);
                let ph = spec_pow10(rh.scale as nat);
                assert((rl.mantissa * ph <= rh.mantissa * pl) <==> (l <= h)) by (nonlinear_arith)
                    requires
                        ps >= 1,
                        pl >= 1,
                        ph >= 1,
                        rl.mantissa * ps == (l as int) * pl,
                        rh.mantissa * ps == (h as int) * ph,
                ;
            }
        }
        Self::try_new(c_lo, c_hi)
    }

    /// Return the optional inclusive canonically reduced lower endpoint.
    #[inline]
    #[must_use]
    pub const fn lo(&self) -> (lo: Option<DecimalBound>)
        ensures
            spec_opt_decimal_bound_model(lo) == self.model().lo,
    {
        self.lo
    }

    /// Return the optional inclusive canonically reduced upper endpoint.
    #[inline]
    #[must_use]
    pub const fn hi(&self) -> (hi: Option<DecimalBound>)
        ensures
            spec_opt_decimal_bound_model(hi) == self.model().hi,
    {
        self.hi
    }

    /// Return `(lo, hi)` while proving non-inversion (`lo <= hi` rationally).
    #[inline]
    #[must_use]
    pub const fn bounds(&self) -> (b: (Option<DecimalBound>, Option<DecimalBound>))
        ensures
            spec_opt_decimal_bound_model(b.0) == self.model().lo,
            spec_opt_decimal_bound_model(b.1) == self.model().hi,
            match (spec_opt_decimal_bound_model(b.0), spec_opt_decimal_bound_model(b.1)) {
                (Some(l), Some(h)) => spec_decimal_val_le(l, h),
                _ => true,
            },
    {
        proof {
            use_type_invariant(self);
        }
        (self.lo, self.hi)
    }

    /// Exact cross-scale membership test for a `(mantissa, scale)` decimal value.
    #[expect(
        clippy::as_conversions,
        reason = "u8 -> u32 widening is lossless and required inside const fn"
    )]
    #[inline]
    #[must_use]
    pub const fn contains_scaled(&self, mantissa: i128, scale: u8) -> (ok: bool)
        ensures
            ok <==> spec_decimal_interval_denotes(
                self.model(),
                SpecSchemaValue::Decimal { mantissa: mantissa as int, scale: scale as nat },
            ),
    {
        let sample = ScaledDecimal::new(mantissa, scale as u32);
        let lo_ok = match self.lo {
            Some(
                l,
            ) => !matches!(
                sample.cmp_value(ScaledDecimal::new(l.mantissa, l.scale as u32)),
                Ordering::Less
            ),
            None => true,
        };
        let hi_ok = match self.hi {
            Some(
                h,
            ) => !matches!(
                sample.cmp_value(ScaledDecimal::new(h.mantissa, h.scale as u32)),
                Ordering::Greater
            ),
            None => true,
        };
        proof {
            lemma_schema_engine_pow10_eq(scale as nat);
            if let Some(l) = self.lo {
                lemma_schema_engine_pow10_eq(l.scale as nat);
            }
            if let Some(h) = self.hi {
                lemma_schema_engine_pow10_eq(h.scale as nat);
            }
        }
        lo_ok && hi_ok
    }

    /// Total, exact, overflow-free intersection of two [`DecimalInterval`]s,
    /// returning `None` when disjoint.
    #[must_use]
    pub const fn intersect(&self, other: &Self) -> (out: Option<Self>)
        ensures
            out.model() == spec_decimal_interval_intersect(self.model(), other.model()),
            match out {
                Some(iv) => forall|v: SpecSchemaValue| #[trigger]
                    spec_decimal_interval_denotes(iv.model(), v) <==> (
                    spec_decimal_interval_denotes(self.model(), v) && spec_decimal_interval_denotes(
                        other.model(),
                        v,
                    )),
                None => forall|v: SpecSchemaValue|
                    !(spec_decimal_interval_denotes(self.model(), v)
                        && spec_decimal_interval_denotes(other.model(), v)),
            },
    {
        let lo = max_opt_decimal_bound(self.lo, other.lo);
        let hi = min_opt_decimal_bound(self.hi, other.hi);
        let out = match Self::try_new(lo, hi) {
            Ok(iv) => Some(iv),
            Err(_) => None,
        };
        proof {
            reveal(spec_decimal_interval_intersect);
            assert forall|v: SpecSchemaValue|
                match out {
                    Some(iv) => spec_decimal_interval_denotes(iv.model(), v) <==> (
                    spec_decimal_interval_denotes(self.model(), v) && spec_decimal_interval_denotes(
                        other.model(),
                        v,
                    )),
                    None => !(spec_decimal_interval_denotes(self.model(), v)
                        && spec_decimal_interval_denotes(other.model(), v)),
                } by {
                lemma_spec_decimal_interval_intersect_denotes(self.model(), other.model(), v);
            };
        }
        out
    }
}

/// Abstract model for [`ScalarInterval`].
pub enum SpecScalarInterval {
    /// Integer-regime interval (`Integer`, `Duration`, `Date`, `DateTime`).
    Int(SpecIntInterval),
    /// IEEE-754 non-NaN canonical float interval.
    Float(SpecFloatInterval),
    /// Per-endpoint canonically reduced fixed-point decimal interval.
    Decimal(SpecDecimalInterval),
}

/// Discriminant rank for [`SpecScalarInterval`] ordering (`Int < Float < Decimal`).
pub open spec fn spec_scalar_interval_rank(iv: SpecScalarInterval) -> nat {
    match iv {
        SpecScalarInterval::Int(_) => 0,
        SpecScalarInterval::Float(_) => 1,
        SpecScalarInterval::Decimal(_) => 2,
    }
}

/// Strict canonical ordering on [`SpecScalarInterval`] (`Int < Float < Decimal`).
pub open spec fn spec_scalar_interval_lt(a: SpecScalarInterval, b: SpecScalarInterval) -> bool {
    if spec_scalar_interval_rank(a) != spec_scalar_interval_rank(b) {
        spec_scalar_interval_rank(a) < spec_scalar_interval_rank(b)
    } else {
        match (a, b) {
            (SpecScalarInterval::Int(x), SpecScalarInterval::Int(y)) => spec_int_interval_lt(x, y),
            (SpecScalarInterval::Float(x), SpecScalarInterval::Float(y)) => {
                spec_float_interval_lt(x, y)
            },
            (SpecScalarInterval::Decimal(x), SpecScalarInterval::Decimal(y)) => {
                spec_decimal_interval_lt(x, y)
            },
            _ => false,
        }
    }
}

/// Exact denotation of [`SpecScalarInterval`].
pub open spec fn spec_scalar_interval_denotes(
    iv: SpecScalarInterval,
    val: SpecSchemaValue,
) -> bool {
    match iv {
        SpecScalarInterval::Int(i) => spec_int_interval_denotes(i, val),
        SpecScalarInterval::Float(f) => spec_float_interval_denotes(f, val),
        SpecScalarInterval::Decimal(d) => spec_decimal_interval_denotes(d, val),
    }
}

/// Regime-typed scalar interval sum (`I_repr = ∅`, `VS-SELF-02`, `ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum ScalarInterval {
    /// Sealed integer-regime interval (`Integer`, `Duration`, `Date`, `DateTime`).
    Int(IntInterval),
    /// Sealed IEEE-754 non-NaN canonical float interval.
    Float(FloatInterval),
    /// Sealed per-endpoint canonically reduced fixed-point decimal interval.
    Decimal(DecimalInterval),
}

impl Model for ScalarInterval {
    type M = SpecScalarInterval;

    open spec fn model(&self) -> SpecScalarInterval {
        match self {
            Self::Int(iv) => SpecScalarInterval::Int(iv.model()),
            Self::Float(iv) => SpecScalarInterval::Float(iv.model()),
            Self::Decimal(iv) => SpecScalarInterval::Decimal(iv.model()),
        }
    }
}

impl StableModel for ScalarInterval {

}

impl VerifiedClone for ScalarInterval {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for ScalarInterval {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

impl VerifiedOrd for ScalarInterval {
    open spec fn spec_lt(a: SpecScalarInterval, b: SpecScalarInterval) -> bool {
        spec_scalar_interval_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecScalarInterval) {
        match a {
            SpecScalarInterval::Int(x) => <IntInterval as VerifiedOrd>::lemma_ord_irreflexive(x),
            SpecScalarInterval::Float(x) => {
                <FloatInterval as VerifiedOrd>::lemma_ord_irreflexive(x)
            },
            SpecScalarInterval::Decimal(x) => {
                <DecimalInterval as VerifiedOrd>::lemma_ord_irreflexive(x)
            },
        }
    }

    proof fn lemma_ord_transitive(
        a: SpecScalarInterval,
        b: SpecScalarInterval,
        c: SpecScalarInterval,
    ) {
        match (a, b, c) {
            (
                SpecScalarInterval::Int(x),
                SpecScalarInterval::Int(y),
                SpecScalarInterval::Int(z),
            ) => {
                <IntInterval as VerifiedOrd>::lemma_ord_transitive(x, y, z);
            },
            (
                SpecScalarInterval::Float(x),
                SpecScalarInterval::Float(y),
                SpecScalarInterval::Float(z),
            ) => {
                <FloatInterval as VerifiedOrd>::lemma_ord_transitive(x, y, z);
            },
            (
                SpecScalarInterval::Decimal(x),
                SpecScalarInterval::Decimal(y),
                SpecScalarInterval::Decimal(z),
            ) => {
                <DecimalInterval as VerifiedOrd>::lemma_ord_transitive(x, y, z);
            },
            _ => {},
        }
    }

    proof fn lemma_ord_total(a: SpecScalarInterval, b: SpecScalarInterval) {
        match (a, b) {
            (SpecScalarInterval::Int(x), SpecScalarInterval::Int(y)) => {
                <IntInterval as VerifiedOrd>::lemma_ord_total(x, y);
            },
            (SpecScalarInterval::Float(x), SpecScalarInterval::Float(y)) => {
                <FloatInterval as VerifiedOrd>::lemma_ord_total(x, y);
            },
            (SpecScalarInterval::Decimal(x), SpecScalarInterval::Decimal(y)) => {
                <DecimalInterval as VerifiedOrd>::lemma_ord_total(x, y);
            },
            _ => {},
        }
    }

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a.verified_cmp(b),
            (Self::Int(_), Self::Float(_) | Self::Decimal(_))
            | (Self::Float(_), Self::Decimal(_)) => Ordering::Less,
            (Self::Float(_), Self::Int(_)) | (Self::Decimal(_), Self::Int(_) | Self::Float(_)) => {
                Ordering::Greater
            },
            (Self::Float(a), Self::Float(b)) => a.verified_cmp(b),
            (Self::Decimal(a), Self::Decimal(b)) => a.verified_cmp(b),
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 3. Opaque `LabelSet` (`len >= 1`, sorted, strictly distinct) (`ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════
/// Canonical [`LabelSet`] invariant: non-empty (`len >= 1`) and strictly
/// ascending under `spec_str_lt` (implying pairwise distinctness).
pub open spec fn spec_label_set_valid(labels: Seq<Seq<char>>) -> bool {
    labels.len() >= 1 && (forall|i: int|
        0 <= i < labels.len() - 1 ==> spec_str_lt(#[trigger] labels[i], labels[i + 1]))
}

/// Exact membership of `s` in a sequence of wire labels.
pub open spec fn spec_labels_contains(labels: Seq<Seq<char>>, s: Seq<char>) -> bool {
    exists|i: int| 0 <= i < labels.len() && (#[trigger] labels[i]) == s
}

/// Concrete strict lexicographical ordering on `Seq<Seq<char>>` (non-trait to
/// stay outside Verus trait-recursion SCCs).
pub open spec fn spec_label_seq_lt(a: Seq<Seq<char>>, b: Seq<Seq<char>>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] == b[0] {
        spec_label_seq_lt(a.skip(1), b.skip(1))
    } else {
        spec_str_lt(a[0], b[0])
    }
}

proof fn lemma_seq_head_tail_eq<T>(a: Seq<T>, b: Seq<T>)
    requires
        a.len() > 0,
        b.len() > 0,
        a[0] == b[0],
        a.skip(1) == b.skip(1),
    ensures
        a =~= b,
{
    assert(a =~= seq![a[0]] + a.skip(1));
    assert(b =~= seq![b[0]] + b.skip(1));
}

proof fn lemma_label_seq_lt_irreflexive(a: Seq<Seq<char>>)
    ensures
        !spec_label_seq_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_label_seq_lt_irreflexive(a.skip(1));
    }
}

proof fn lemma_label_seq_lt_transitive(a: Seq<Seq<char>>, b: Seq<Seq<char>>, c: Seq<Seq<char>>)
    requires
        spec_label_seq_lt(a, b),
        spec_label_seq_lt(b, c),
    ensures
        spec_label_seq_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        if a[0] == b[0] && b[0] == c[0] {
            lemma_label_seq_lt_transitive(a.skip(1), b.skip(1), c.skip(1));
        } else if a[0] != b[0] && b[0] != c[0] {
            lemma_str_lt_transitive(a[0], b[0], c[0]);
            lemma_str_lt_irreflexive(a[0]);
        }
    }
}

proof fn lemma_label_seq_lt_total(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    ensures
        spec_label_seq_lt(a, b) || a == b || spec_label_seq_lt(b, a),
    decreases a.len(),
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 {
        if a[0] == b[0] {
            lemma_label_seq_lt_total(a.skip(1), b.skip(1));
            if a.skip(1) == b.skip(1) {
                lemma_seq_head_tail_eq(a, b);
            }
        } else {
            lemma_str_lt_total(a[0], b[0]);
        }
    }
}

/// Strictly adjacent-sorted label sequence is pairwise strictly ordered and
/// duplicate-free.
pub proof fn lemma_labels_strictly_sorted_pairwise(labels: Seq<Seq<char>>, i: int, j: int)
    requires
        forall|k: int|
            0 <= k < labels.len() - 1 ==> spec_str_lt(#[trigger] labels[k], labels[k + 1]),
        0 <= i < j < labels.len(),
    ensures
        spec_str_lt(labels[i], labels[j]),
        labels[i] != labels[j],
    decreases j - i,
{
    if j == i + 1 {
        assert(spec_str_lt(labels[i], labels[i + 1]));
    } else {
        lemma_labels_strictly_sorted_pairwise(labels, i, j - 1);
        assert(spec_str_lt(labels[j - 1], labels[j]));
        lemma_str_lt_transitive(labels[i], labels[j - 1], labels[j]);
    }
    lemma_str_lt_irreflexive(labels[i]);
}

/// Specification of strictly sorted duplicate-free insertion into a label list.
pub open spec fn spec_insert_label(sorted: Seq<Seq<char>>, item: Seq<char>) -> Seq<Seq<char>>
    decreases sorted.len(),
{
    if sorted.len() == 0 {
        seq![item]
    } else if spec_str_lt(item, sorted[0]) {
        seq![item] + sorted
    } else if item == sorted[0] {
        sorted
    } else {
        seq![sorted[0]] + spec_insert_label(sorted.skip(1), item)
    }
}

proof fn lemma_insert_label_at_preserves(
    orig: Seq<Seq<char>>,
    new_m: Seq<Seq<char>>,
    item_m: Seq<char>,
    pos: int,
)
    requires
        0 <= pos <= orig.len(),
        new_m == orig.subrange(0, pos) + seq![item_m] + orig.subrange(pos, orig.len() as int),
        forall|k: int| 0 <= k < orig.len() - 1 ==> spec_str_lt(#[trigger] orig[k], orig[k + 1]),
        forall|k: int| 0 <= k < pos ==> spec_str_lt(#[trigger] orig[k], item_m),
        pos < orig.len() ==> spec_str_lt(item_m, orig[pos]),
    ensures
        new_m.len() >= 1,
        forall|k: int| 0 <= k < new_m.len() - 1 ==> spec_str_lt(#[trigger] new_m[k], new_m[k + 1]),
        forall|s: Seq<char>| #[trigger]
            spec_labels_contains(new_m, s) <==> (spec_labels_contains(orig, s) || s == item_m),
{
    assert(new_m.len() == orig.len() + 1);
    assert forall|k: int| 0 <= k < new_m.len() - 1 implies spec_str_lt(
        #[trigger] new_m[k],
        new_m[k + 1],
    ) by {
        if k + 1 < pos {
            assert(new_m[k] == orig[k] && new_m[k + 1] == orig[k + 1]);
        } else if k + 1 == pos {
            assert(new_m[k] == orig[k] && new_m[k + 1] == item_m);
        } else if k == pos {
            assert(new_m[k] == item_m && new_m[k + 1] == orig[pos]);
        } else {
            assert(new_m[k] == orig[k - 1] && new_m[k + 1] == orig[k]);
        }
    };
    assert forall|s: Seq<char>| #[trigger]
        spec_labels_contains(new_m, s) <==> (spec_labels_contains(orig, s) || s == item_m) by {
        if spec_labels_contains(new_m, s) {
            let idx = choose|i: int| 0 <= i < new_m.len() && (#[trigger] new_m[i]) == s;
            if idx < pos {
                assert(orig[idx] == s);
            } else if idx == pos {
                assert(s == item_m);
            } else {
                assert(orig[idx - 1] == s);
            }
        }
        if s == item_m {
            assert(new_m[pos] == s);
        } else if spec_labels_contains(orig, s) {
            let idx = choose|i: int| 0 <= i < orig.len() && (#[trigger] orig[i]) == s;
            if idx < pos {
                assert(new_m[idx] == s);
            } else {
                assert(new_m[idx + 1] == s);
            }
        }
    };
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::semicolon_if_nothing_returned,
    reason = "Verus loop invariant proves 0 <= pos <= sorted.len() before indexing and insert"
)]
fn insert_label_sorted(sorted: &mut Vec<String>, item: String)
    requires
        forall|k: int|
            0 <= k < old(sorted).model().len() - 1 ==> spec_str_lt(
                #[trigger] old(sorted).model()[k],
                old(sorted).model()[k + 1],
            ),
    ensures
        forall|k: int|
            0 <= k < final(sorted).model().len() - 1 ==> spec_str_lt(
                #[trigger] final(sorted).model()[k],
                final(sorted).model()[k + 1],
            ),
        final(sorted).model().len() >= 1,
        forall|s: Seq<char>| #[trigger]
            spec_labels_contains(final(sorted).model(), s) <==> (spec_labels_contains(
                old(sorted).model(),
                s,
            ) || s == item.model()),
{
    let len = sorted.len();
    let ghost orig = sorted.model();
    let ghost item_m = item.model();
    let mut pos: usize = 0;
    let mut found_gt = false;
    while pos < len && !found_gt
        invariant
            len == sorted@.len(),
            sorted.model() == orig,
            item_m == item.model(),
            0 <= pos <= len,
            found_gt ==> (pos < len && spec_str_lt(item_m, orig[pos as int])),
            forall|k: int| 0 <= k < orig.len() - 1 ==> spec_str_lt(#[trigger] orig[k], orig[k + 1]),
            forall|k: int| 0 <= k < pos ==> spec_str_lt(#[trigger] orig[k], item_m),
        decreases
                len - pos,
                if found_gt {
                    0nat
                } else {
                    1nat
                },
    {
        proof {
            assert(orig[pos as int] == sorted@[pos as int]@);
        }
        let ord = str_cmp(sorted[pos].as_str(), item.as_str());
        match ord {
            Ordering::Less => {
                pos += 1;
            },
            Ordering::Equal => {
                proof {
                    assert(orig[pos as int] == item_m);
                }
                return;
            },
            Ordering::Greater => {
                found_gt = true;
            },
        }
    }
    sorted.insert(pos, item);
    proof {
        let new_m = sorted.model();
        assert(new_m =~= orig.subrange(0, pos as int) + seq![item_m] + orig.subrange(
            pos as int,
            orig.len() as int,
        ));
        lemma_insert_label_at_preserves(orig, new_m, item_m, pos as int);
    }
}

/// Opaque non-empty, strictly sorted, duplicate-free set of enumerated wire
/// labels (`VS-SELF-02`, `ARC-L2-02`).
///
/// External callers cannot bypass [`LabelSet::try_new`] via struct literals:
///
/// ```compile_fail
/// use vs_core::LabelSet;
///
/// let _bypass = LabelSet { items: Vec::new() };
/// ```
#[derive(Debug)]
pub struct LabelSet {
    items: Vec<String>,
}

impl Model for LabelSet {
    type M = Seq<Seq<char>>;

    closed spec fn model(&self) -> Seq<Seq<char>> {
        self.items.model()
    }
}

impl StableModel for LabelSet {

}

impl VerifiedClone for LabelSet {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        proof {
            use_type_invariant(self);
        }
        let cloned = self.items.verified_clone();
        Self { items: cloned }
    }
}

impl VerifiedEq for LabelSet {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::comparison_chain,
    clippy::indexing_slicing,
    clippy::ptr_arg,
    reason = "Verus proves 0 <= i < a.len() and 0 <= i < b.len() before indexing and operates on &Vec<String>"
)]
fn cmp_string_vecs(a: &Vec<String>, b: &Vec<String>) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_label_seq_lt(a.model(), b.model()),
        (ord == Ordering::Equal) <==> (a.model() == b.model()),
        (ord == Ordering::Greater) <==> spec_label_seq_lt(b.model(), a.model()),
{
    let a_len = a.len();
    let b_len = b.len();
    let ghost am = a.model();
    let ghost bm = b.model();
    proof {
        assert(am.skip(0) =~= am);
        assert(bm.skip(0) =~= bm);
    }
    let mut i: usize = 0;
    while i < a_len && i < b_len
        invariant
            a_len == a@.len(),
            b_len == b@.len(),
            am == a.model(),
            bm == b.model(),
            0 <= i <= a_len,
            0 <= i <= b_len,
            forall|k: int| 0 <= k < i ==> am[k] == bm[k],
            spec_label_seq_lt(am, bm) <==> spec_label_seq_lt(am.skip(i as int), bm.skip(i as int)),
            spec_label_seq_lt(bm, am) <==> spec_label_seq_lt(bm.skip(i as int), am.skip(i as int)),
        decreases a_len - i,
    {
        let ghost sa = am.skip(i as int);
        let ghost sb = bm.skip(i as int);
        proof {
            assert(sa[0] == am[i as int]);
            assert(sb[0] == bm[i as int]);
        }
        let item_ord = str_cmp(a[i].as_str(), b[i].as_str());
        if !matches!(item_ord, Ordering::Equal) {
            return item_ord;
        }
        proof {
            assert(sa.skip(1) =~= am.skip(i + 1));
            assert(sb.skip(1) =~= bm.skip(i + 1));
        }
        i += 1;
    }
    proof {
        assert(am.skip(i as int).len() == a_len - i);
        assert(bm.skip(i as int).len() == b_len - i);
    }
    if a_len < b_len {
        Ordering::Less
    } else if a_len > b_len {
        Ordering::Greater
    } else {
        proof {
            assert(am =~= bm);
        }
        Ordering::Equal
    }
}

impl VerifiedOrd for LabelSet {
    open spec fn spec_lt(a: Seq<Seq<char>>, b: Seq<Seq<char>>) -> bool {
        spec_label_seq_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<Seq<char>>) {
        lemma_label_seq_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<Seq<char>>, b: Seq<Seq<char>>, c: Seq<Seq<char>>) {
        lemma_label_seq_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<Seq<char>>, b: Seq<Seq<char>>) {
        lemma_label_seq_lt_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        cmp_string_vecs(&self.items, &other.items)
    }
}

/// Strictly sorted filtered intersection of two wire-label sequences.
pub open spec fn spec_labelset_intersect_seq(a: Seq<Seq<char>>, b: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        let rest = spec_labelset_intersect_seq(a.skip(1), b);
        if spec_labels_contains(b, a[0]) {
            seq![a[0]] + rest
        } else {
            rest
        }
    }
}

/// Canonical intersection specification for [`LabelSet::intersect`].
pub open spec fn spec_labelset_intersect(a: Seq<Seq<char>>, b: Seq<Seq<char>>) -> Option<
    Seq<Seq<char>>,
> {
    let xs = spec_labelset_intersect_seq(a, b);
    if xs.len() == 0 {
        None
    } else {
        Some(xs)
    }
}

/// Extensionality for strictly sorted label sequences: identical membership
/// implies identical sequences.
proof fn lemma_labelset_extensional(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    requires
        forall|k: int| 0 <= k < a.len() - 1 ==> spec_str_lt(#[trigger] a[k], a[k + 1]),
        forall|k: int| 0 <= k < b.len() - 1 ==> spec_str_lt(#[trigger] b[k], b[k + 1]),
        forall|s: Seq<char>| spec_labels_contains(a, s) <==> spec_labels_contains(b, s),
    ensures
        a =~= b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(spec_labels_contains(b, b[0]));
            assert(spec_labels_contains(a, b[0]));
        }
        assert(a =~= b);
    } else {
        assert(spec_labels_contains(a, a[0]));
        assert(spec_labels_contains(b, a[0]));
        let jb = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]) == a[0];
        assert(b.len() > 0);
        assert(spec_labels_contains(b, b[0]));
        assert(spec_labels_contains(a, b[0]));
        let ia = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) == b[0];
        if jb > 0 {
            lemma_labels_strictly_sorted_pairwise(b, 0, jb);
            assert(spec_str_lt(b[0], a[0]));
            if ia == 0 {
                lemma_str_lt_irreflexive(a[0]);
            } else {
                lemma_labels_strictly_sorted_pairwise(a, 0, ia);
                lemma_str_lt_transitive(a[0], b[0], a[0]);
                lemma_str_lt_irreflexive(a[0]);
            }
        }
        assert(a[0] == b[0]);
        let ta = a.skip(1);
        let tb = b.skip(1);
        assert forall|k: int| 0 <= k < ta.len() - 1 implies spec_str_lt(
            #[trigger] ta[k],
            ta[k + 1],
        ) by {
            assert(ta[k] == a[k + 1] && ta[k + 1] == a[k + 2]);
        };
        assert forall|k: int| 0 <= k < tb.len() - 1 implies spec_str_lt(
            #[trigger] tb[k],
            tb[k + 1],
        ) by {
            assert(tb[k] == b[k + 1] && tb[k + 1] == b[k + 2]);
        };
        assert forall|s: Seq<char>|
            spec_labels_contains(ta, s) <==> spec_labels_contains(tb, s) by {
            if spec_labels_contains(ta, s) {
                let k = choose|k: int| 0 <= k < ta.len() && (#[trigger] ta[k]) == s;
                assert(a[k + 1] == s);
                lemma_labels_strictly_sorted_pairwise(a, 0, k + 1);
                assert(s != a[0]);
                assert(spec_labels_contains(b, s));
                let q = choose|q: int| 0 <= q < b.len() && (#[trigger] b[q]) == s;
                assert(q > 0);
                assert(tb[q - 1] == s);
            }
            if spec_labels_contains(tb, s) {
                let k = choose|k: int| 0 <= k < tb.len() && (#[trigger] tb[k]) == s;
                assert(b[k + 1] == s);
                lemma_labels_strictly_sorted_pairwise(b, 0, k + 1);
                assert(s != b[0]);
                assert(spec_labels_contains(a, s));
                let p = choose|p: int| 0 <= p < a.len() && (#[trigger] a[p]) == s;
                assert(p > 0);
                assert(ta[p - 1] == s);
            }
        };
        lemma_labelset_extensional(ta, tb);
        lemma_seq_head_tail_eq(a, b);
    }
}

proof fn lemma_spec_labelset_intersect_seq_props(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    requires
        forall|k: int| 0 <= k < a.len() - 1 ==> spec_str_lt(#[trigger] a[k], a[k + 1]),
    ensures
        ({
            let out = spec_labelset_intersect_seq(a, b);
            &&& forall|k: int| 0 <= k < out.len() - 1 ==> spec_str_lt(#[trigger] out[k], out[k + 1])
            &&& forall|s: Seq<char>|
                spec_labels_contains(out, s) <==> (spec_labels_contains(a, s)
                    && spec_labels_contains(b, s))
        }),
    decreases a.len(),
{
    let out = spec_labelset_intersect_seq(a, b);
    assert forall|s: Seq<char>|
        spec_labels_contains(out, s) <==> (spec_labels_contains(a, s) && spec_labels_contains(
            b,
            s,
        )) by {
        lemma_spec_labelset_intersect_seq_contains(a, b, s);
    };
    if a.len() > 0 {
        let tail = a.skip(1);
        assert forall|k: int| 0 <= k < tail.len() - 1 implies spec_str_lt(
            #[trigger] tail[k],
            tail[k + 1],
        ) by {
            assert(tail[k] == a[k + 1] && tail[k + 1] == a[k + 2]);
        };
        lemma_spec_labelset_intersect_seq_props(tail, b);
        let rest = spec_labelset_intersect_seq(tail, b);
        if spec_labels_contains(b, a[0]) {
            assert(out == seq![a[0]] + rest);
            assert forall|k: int| 0 <= k < out.len() - 1 implies spec_str_lt(
                #[trigger] out[k],
                out[k + 1],
            ) by {
                if k == 0 {
                    assert(out[0] == a[0] && out[1] == rest[0]);
                    assert(spec_labels_contains(rest, rest[0]));
                    let idx = choose|i: int| 0 <= i < tail.len() && (#[trigger] tail[i]) == rest[0];
                    assert(a[idx + 1] == rest[0]);
                    lemma_labels_strictly_sorted_pairwise(a, 0, idx + 1);
                } else {
                    assert(out[k] == rest[k - 1] && out[k + 1] == rest[k]);
                }
            };
        }
    }
}

/// Proof helper for [`LabelSet::contains`]: when binary search converges at
/// `lo == hi` with `m[lo - 1] < label < m[lo]`, `label` is absent from `m`.
proof fn lemma_label_binary_search_miss(m: Seq<Seq<char>>, label: Seq<char>, pos: int)
    requires
        spec_label_set_valid(m),
        0 <= pos <= m.len(),
        pos > 0 ==> spec_str_lt(m[pos - 1], label),
        pos < m.len() ==> spec_str_lt(label, m[pos]),
    ensures
        !spec_labels_contains(m, label),
{
    if spec_labels_contains(m, label) {
        let idx = choose|k: int| 0 <= k < m.len() && (#[trigger] m[k]) == label;
        if idx < pos {
            if idx < pos - 1 {
                lemma_labels_strictly_sorted_pairwise(m, idx, pos - 1);
                lemma_str_lt_transitive(m[idx], m[pos - 1], label);
            }
            assert(spec_str_lt(m[idx], label));
        } else {
            if pos < idx {
                lemma_labels_strictly_sorted_pairwise(m, pos, idx);
                lemma_str_lt_transitive(label, m[pos], m[idx]);
            }
            assert(spec_str_lt(label, m[idx]));
        }
        lemma_str_lt_irreflexive(label);
    }
}

/// Elementwise model projection of a slice of `String`s.
pub open spec fn spec_string_slice_model(s: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |i: int| s[i].model())
}

/// Elementwise model projection of a slice of `&str`s.
pub open spec fn spec_str_slice_model(s: Seq<&str>) -> Seq<Seq<char>> {
    Seq::new(s.len(), |i: int| s[i]@)
}

impl LabelSet {
    /// Type invariant: `items.len() >= 1` and strictly ascending under `spec_str_lt`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_label_set_valid(self.items.model())
    }

    /// Expose the carried validity invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_label_set_valid(self.model()),
    {
        use_type_invariant(self);
    }

    /// Strict canonical constructor requiring `items` to be non-empty,
    /// already sorted, and strictly distinct (`VS-SELF-02`, `ARC-L2-02`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::EmptyLabelSet`] when `items` is empty, or
    /// [`SchemaError::UnsortedLabel`] at the first adjacent pair violating
    /// strict lexicographical order.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves 1 <= i < len before indexing items[i - 1] and items[i]"
    )]
    pub fn try_new(items: Vec<String>) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> spec_label_set_valid(items.model()),
            match res {
                Ok(ls) => ls.model() == items.model(),
                Err(SchemaError::EmptyLabelSet) => items.model().len() == 0,
                Err(SchemaError::UnsortedLabel { index }) => 1 <= index < items.model().len()
                    && !spec_str_lt(items.model()[index - 1], items.model()[index as int])
                    && forall|k: int|
                    0 <= k < index - 1 ==> spec_str_lt(
                        #[trigger] items.model()[k],
                        items.model()[k + 1],
                    ),
                Err(_) => false,
            },
    {
        let len = items.len();
        if len == 0 {
            return Err(SchemaError::EmptyLabelSet);
        }
        let mut i: usize = 1;
        while i < len
            invariant
                len == items@.len(),
                len >= 1,
                1 <= i <= len,
                forall|k: int|
                    0 <= k < i - 1 ==> spec_str_lt(
                        #[trigger] items.model()[k],
                        items.model()[k + 1],
                    ),
            decreases len - i,
        {
            if !matches!(str_cmp(items[i - 1].as_str(), items[i].as_str()), Ordering::Less) {
                proof {
                    assert(!spec_str_lt(items.model()[i - 1], items.model()[i as int]));
                }
                return Err(SchemaError::UnsortedLabel { index: i });
            }
            i += 1;
        }
        Ok(Self { items })
    }

    /// Confluent canonicalising constructor sorting and deduplicating arbitrary
    /// non-empty label lists.
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::EmptyLabelSet`] when `items` is empty.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::needless_pass_by_value,
        reason = "Verus loop invariant proves 0 <= i < len and API owns Vec<String> matching try_new"
    )]
    pub fn from_unsorted(items: Vec<String>) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> items.model().len() >= 1,
            match res {
                Ok(ls) => forall|s: Seq<char>|
                    spec_labels_contains(ls.model(), s) <==> spec_labels_contains(items.model(), s),
                Err(e) => e == SchemaError::EmptyLabelSet && items.model().len() == 0,
            },
    {
        let len = items.len();
        if len == 0 {
            return Err(SchemaError::EmptyLabelSet);
        }
        let mut sorted: Vec<String> = Vec::with_capacity(len);
        let mut i: usize = 0;
        while i < len
            invariant
                len == items@.len(),
                len >= 1,
                0 <= i <= len,
                i == 0 ==> sorted@.len() == 0,
                i > 0 ==> sorted@.len() >= 1,
                forall|k: int|
                    0 <= k < sorted.model().len() - 1 ==> spec_str_lt(
                        #[trigger] sorted.model()[k],
                        sorted.model()[k + 1],
                    ),
                forall|s: Seq<char>|
                    spec_labels_contains(sorted.model(), s) <==> (exists|j: int|
                        0 <= j < i && (#[trigger] items.model()[j]) == s),
            decreases len - i,
        {
            let cloned = items[i].verified_clone();
            let ghost prev_sorted = sorted.model();
            insert_label_sorted(&mut sorted, cloned);
            proof {
                assert forall|s: Seq<char>|
                    spec_labels_contains(sorted.model(), s) <==> (exists|j: int|
                        0 <= j < i + 1 && (#[trigger] items.model()[j]) == s) by {
                    if spec_labels_contains(sorted.model(), s) {
                        if spec_labels_contains(prev_sorted, s) {
                            let j = choose|j: int| 0 <= j < i && (#[trigger] items.model()[j]) == s;
                            assert(0 <= j < i + 1 && items.model()[j] == s);
                        } else {
                            assert(s == items.model()[i as int]);
                            assert(0 <= (i as int) < i + 1 && items.model()[i as int] == s);
                        }
                    }
                    if exists|j: int| 0 <= j < i + 1 && (#[trigger] items.model()[j]) == s {
                        let j = choose|j: int| 0 <= j < i + 1 && (#[trigger] items.model()[j]) == s;
                        if j < i as int {
                            assert(spec_labels_contains(prev_sorted, s));
                        } else {
                            assert(j == i as int);
                            assert(s == items.model()[i as int]);
                        }
                    }
                };
            }
            i += 1;
        }
        Ok(Self { items: sorted })
    }

    /// Confluent canonicalising constructor from borrowed `&[&str]` labels.
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::EmptyLabelSet`] when `labels` is empty.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariant proves 0 <= i < len before indexing"
    )]
    pub fn try_from_strs(labels: &[&str]) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> labels@.len() >= 1,
            match res {
                Ok(ls) => forall|s: Seq<char>| #[trigger]
                    spec_labels_contains(ls.model(), s) <==> spec_labels_contains(
                        spec_str_slice_model(labels@),
                        s,
                    ),
                Err(e) => e == SchemaError::EmptyLabelSet && labels@.len() == 0,
            },
    {
        let len = labels.len();
        let mut owned: Vec<String> = Vec::with_capacity(len);
        let mut i: usize = 0;
        while i < len
            invariant
                len == labels@.len(),
                0 <= i <= len,
                owned@.len() == i,
                forall|k: int|
                    #![trigger owned@[k]]
                    #![trigger labels@[k]]
                    0 <= k < i ==> owned@[k]@ == labels@[k]@,
            decreases len - i,
        {
            let s = labels[i].to_owned();
            owned.push(s);
            i += 1;
        }
        proof {
            assert(owned.model() =~= spec_str_slice_model(labels@));
        }
        Self::from_unsorted(owned)
    }

    /// Borrow the canonical strictly sorted label slice.
    #[inline]
    #[must_use]
    pub const fn as_slice(&self) -> (slice: &[String])
        ensures
            slice@.len() >= 1,
            spec_string_slice_model(slice@) == self.model(),
    {
        let slice = self.items.as_slice();
        proof {
            use_type_invariant(self);
            assert(spec_string_slice_model(slice@) =~= self.model());
        }
        slice
    }

    /// Number of distinct labels (statically proved `>= 1`).
    #[expect(
        clippy::len_without_is_empty,
        reason = "LabelSet is structurally non-empty (len >= 1)"
    )]
    #[inline]
    #[must_use]
    pub const fn len(&self) -> (n: usize)
        ensures
            n >= 1,
            n as nat == self.model().len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.items.len()
    }

    /// Exact `O(log n)` binary-search membership test.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::integer_division,
        clippy::integer_division_remainder_used,
        reason = "Verus proves 0 <= lo <= mid < hi <= len and integer floor midpoint is exact"
    )]
    #[verifier::spinoff_prover]
    #[must_use]
    pub fn contains(&self, label: &str) -> (ok: bool)
        ensures
            ok <==> spec_labels_contains(self.model(), label@),
    {
        let ghost m = self.model();
        proof {
            use_type_invariant(self);
        }
        let len = self.items.len();
        let mut lo: usize = 0;
        let mut hi: usize = len;
        while lo < hi
            invariant
                len == self.items@.len(),
                m == self.model(),
                m.len() == len,
                spec_label_set_valid(m),
                0 <= lo <= hi <= len,
                lo > 0 ==> spec_str_lt(m[lo - 1], label@),
                hi < len ==> spec_str_lt(label@, m[hi as int]),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            proof {
                assert(m[mid as int] == self.items@[mid as int]@);
            }
            match str_cmp(self.items[mid].as_str(), label) {
                Ordering::Equal => {
                    proof {
                        assert(m[mid as int] == label@);
                    }
                    return true;
                },
                Ordering::Less => {
                    lo = mid + 1;
                },
                Ordering::Greater => {
                    hi = mid;
                },
            }
        }
        proof {
            lemma_label_binary_search_miss(m, label@, lo as int);
        }
        false
    }

    /// Exact two-pointer sorted intersection, returning `None` when disjoint.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::too_many_lines,
        reason = "Verus proves 0 <= i < a_len and 0 <= j < b_len and erases inline proof blocks"
    )]
    #[must_use]
    pub fn intersect(&self, other: &Self) -> (out: Option<Self>)
        ensures
            out.model() == spec_labelset_intersect(self.model(), other.model()),
            match out {
                Some(ls) => forall|s: Seq<char>|
                    spec_labels_contains(ls.model(), s) <==> (spec_labels_contains(self.model(), s)
                        && spec_labels_contains(other.model(), s)),
                None => forall|s: Seq<char>|
                    !(spec_labels_contains(self.model(), s) && spec_labels_contains(
                        other.model(),
                        s,
                    )),
            },
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let a_len = self.items.len();
        let b_len = other.items.len();
        let mut out: Vec<String> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < a_len && j < b_len
            invariant
                a_len == self.items@.len(),
                b_len == other.items@.len(),
                spec_label_set_valid(self.model()),
                spec_label_set_valid(other.model()),
                0 <= i <= a_len,
                0 <= j <= b_len,
                forall|k: int|
                    0 <= k < out.model().len() - 1 ==> spec_str_lt(
                        #[trigger] out.model()[k],
                        out.model()[k + 1],
                    ),
                out.model().len() > 0 ==> (i < a_len ==> spec_str_lt(
                    out.model().last(),
                    self.model()[i as int],
                )),
                out.model().len() > 0 ==> (j < b_len ==> spec_str_lt(
                    out.model().last(),
                    other.model()[j as int],
                )),
                forall|s: Seq<char>|
                    spec_labels_contains(out.model(), s) ==> (spec_labels_contains(self.model(), s)
                        && spec_labels_contains(other.model(), s)),
                forall|p: int, q: int|
                    0 <= p < a_len && 0 <= q < b_len && (p < i || q < j) && (
                    #[trigger] self.model()[p]) == (#[trigger] other.model()[q])
                        ==> spec_labels_contains(out.model(), self.model()[p]),
            decreases (a_len - i) + (b_len - j),
        {
            match str_cmp(self.items[i].as_str(), other.items[j].as_str()) {
                Ordering::Equal => {
                    let ghost prev_out = out.model();
                    out.push(self.items[i].verified_clone());
                    proof {
                        let cur = self.model()[i as int];
                        assert(out.model().last() == cur);
                        assert forall|k: int| 0 <= k < out.model().len() - 1 implies spec_str_lt(
                            #[trigger] out.model()[k],
                            out.model()[k + 1],
                        ) by {
                            if k < prev_out.len() - 1 {
                                assert(out.model()[k] == prev_out[k]);
                                assert(out.model()[k + 1] == prev_out[k + 1]);
                            } else {
                                assert(out.model()[k] == prev_out.last());
                                assert(out.model()[k + 1] == cur);
                            }
                        };
                        if i + 1 < a_len {
                            assert(spec_str_lt(self.model()[i as int], self.model()[i + 1]));
                        }
                        if j + 1 < b_len {
                            assert(spec_str_lt(other.model()[j as int], other.model()[j + 1]));
                        }
                        assert forall|s: Seq<char>| spec_labels_contains(out.model(), s) implies (
                        spec_labels_contains(self.model(), s) && spec_labels_contains(
                            other.model(),
                            s,
                        )) by {
                            let idx = choose|k: int|
                                0 <= k < out.model().len() && (#[trigger] out.model()[k]) == s;
                            if idx < prev_out.len() {
                                assert(prev_out[idx] == s);
                            } else {
                                assert(self.model()[i as int] == s);
                                assert(other.model()[j as int] == s);
                            }
                        };
                        assert forall|p: int, q: int|
                            0 <= p < a_len && 0 <= q < b_len && (p < i + 1 || q < j + 1) && (
                            #[trigger] self.model()[p]) == (
                            #[trigger] other.model()[q]) implies spec_labels_contains(
                            out.model(),
                            self.model()[p],
                        ) by {
                            if p < i as int || q < j as int {
                                assert(spec_labels_contains(prev_out, self.model()[p]));
                                let idx = choose|k: int|
                                    0 <= k < prev_out.len() && (#[trigger] prev_out[k])
                                        == self.model()[p];
                                assert(out.model()[idx] == self.model()[p]);
                            } else {
                                // p >= i and q >= j and (p == i || q == j)
                                if p == i as int {
                                    assert(self.model()[p] == cur);
                                    assert(out.model()[prev_out.len() as int] == cur);
                                } else {
                                    assert(q == j as int);
                                    assert(other.model()[q] == cur);
                                    assert(out.model()[prev_out.len() as int] == cur);
                                }
                            }
                        };
                    }
                    i += 1;
                    j += 1;
                },
                Ordering::Less => {
                    proof {
                        if out.model().len() > 0 && i + 1 < a_len {
                            lemma_str_lt_transitive(
                                out.model().last(),
                                self.model()[i as int],
                                self.model()[i + 1],
                            );
                        }
                        assert forall|p: int, q: int|
                            0 <= p < a_len && 0 <= q < b_len && (p < i + 1 || q < j) && (
                            #[trigger] self.model()[p]) == (
                            #[trigger] other.model()[q]) implies spec_labels_contains(
                            out.model(),
                            self.model()[p],
                        ) by {
                            if p == i as int && q >= j as int {
                                if q > j as int {
                                    lemma_labels_strictly_sorted_pairwise(
                                        other.model(),
                                        j as int,
                                        q,
                                    );
                                    lemma_str_lt_transitive(
                                        self.model()[i as int],
                                        other.model()[j as int],
                                        other.model()[q],
                                    );
                                }
                                lemma_str_lt_irreflexive(self.model()[i as int]);
                            }
                        };
                    }
                    i += 1;
                },
                Ordering::Greater => {
                    proof {
                        if out.model().len() > 0 && j + 1 < b_len {
                            lemma_str_lt_transitive(
                                out.model().last(),
                                other.model()[j as int],
                                other.model()[j + 1],
                            );
                        }
                        assert forall|p: int, q: int|
                            0 <= p < a_len && 0 <= q < b_len && (p < i || q < j + 1) && (
                            #[trigger] self.model()[p]) == (
                            #[trigger] other.model()[q]) implies spec_labels_contains(
                            out.model(),
                            self.model()[p],
                        ) by {
                            if q == j as int && p >= i as int {
                                if p > i as int {
                                    lemma_labels_strictly_sorted_pairwise(
                                        self.model(),
                                        i as int,
                                        p,
                                    );
                                    lemma_str_lt_transitive(
                                        other.model()[j as int],
                                        self.model()[i as int],
                                        self.model()[p],
                                    );
                                }
                                lemma_str_lt_irreflexive(other.model()[j as int]);
                            }
                        };
                    }
                    j += 1;
                },
            }
        }
        proof {
            assert forall|s: Seq<char>|
                spec_labels_contains(self.model(), s) && spec_labels_contains(
                    other.model(),
                    s,
                ) implies spec_labels_contains(out.model(), s) by {
                let p = choose|p: int| 0 <= p < a_len && (#[trigger] self.model()[p]) == s;
                let q = choose|q: int| 0 <= q < b_len && (#[trigger] other.model()[q]) == s;
                assert(p < i || q < j);
                assert(self.model()[p] == other.model()[q]);
            };
            lemma_spec_labelset_intersect_seq_props(self.model(), other.model());
            let spec_xs = spec_labelset_intersect_seq(self.model(), other.model());
            lemma_labelset_extensional(out.model(), spec_xs);
        }
        if out.is_empty() {
            None
        } else {
            Some(Self { items: out })
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 4. Abstract Schema Universe (`SpecSchemaValue`, `SpecSchema`, `denotes`,
//    Total Ordering) (`ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════
/// Well-typed value universe for formal schema denotation (`ARC-L2-02`).
pub enum SpecSchemaValue {
    /// Mathematical integer value (`i8..=i128`, `u8..=u64`, `isize`, `usize`, `NonZeroUsize`).
    Int(int),
    /// Duration value in whole nanoseconds (`core::time::Duration`).
    Duration(int),
    /// Calendar date value in proleptic Gregorian days from CE.
    Date(int),
    /// UTC datetime value in ticks at `2_000_000_000` ticks/second.
    DateTime(int),
    /// Fixed-point decimal value `mantissa / 10^scale`.
    Decimal {
        /// Signed decimal mantissa.
        mantissa: int,
        /// Non-negative scale (digits after the decimal point).
        scale: nat,
    },
    /// IEEE-754 binary64 bit pattern (`f64`).
    Float(u64),
    /// Unicode scalar value (`char`).
    Char(char),
    /// Unicode scalar sequence (`String`, `&str`, `Box<str>`, `Cow<str>`).
    Str(Seq<char>),
    /// Homogeneous collection sequence (`Vec<T>`).
    Collection(Seq<Self>),
}

/// Discriminant rank for [`SpecSchemaValue`] ordering (used for
/// `SpecSchema::Collection { sorted: true }`).
pub open spec fn spec_schema_val_rank(v: SpecSchemaValue) -> nat {
    match v {
        SpecSchemaValue::Int(_) => 0,
        SpecSchemaValue::Duration(_) => 1,
        SpecSchemaValue::Date(_) => 2,
        SpecSchemaValue::DateTime(_) => 3,
        SpecSchemaValue::Decimal { .. } => 4,
        SpecSchemaValue::Float(_) => 5,
        SpecSchemaValue::Char(_) => 6,
        SpecSchemaValue::Str(_) => 7,
        SpecSchemaValue::Collection(_) => 8,
    }
}

/// Lexicographical order on `Seq<SpecSchemaValue>`.
pub open spec fn spec_schema_val_seq_lt(a: Seq<SpecSchemaValue>, b: Seq<SpecSchemaValue>) -> bool
    decreases a, b, 0nat,
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] == b[0] {
        spec_schema_val_seq_lt(a.skip(1), b.skip(1))
    } else {
        spec_schema_val_lt(a[0], b[0])
    }
}

/// Strict mathematical order on [`SpecSchemaValue`] matching `VerifiedOrd` on
/// supported Layer 1 carriers (`Int`, `Duration`, `Date`, `DateTime`, `Decimal`,
/// `Float`, `Char`, `Str`, `Collection`).
pub open spec fn spec_schema_val_lt(a: SpecSchemaValue, b: SpecSchemaValue) -> bool
    decreases a, b, 1nat,
{
    if spec_schema_val_rank(a) != spec_schema_val_rank(b) {
        spec_schema_val_rank(a) < spec_schema_val_rank(b)
    } else {
        match (a, b) {
            (SpecSchemaValue::Int(x), SpecSchemaValue::Int(y))
            | (SpecSchemaValue::Duration(x), SpecSchemaValue::Duration(y))
            | (SpecSchemaValue::Date(x), SpecSchemaValue::Date(y))
            | (SpecSchemaValue::DateTime(x), SpecSchemaValue::DateTime(y)) => x < y,
            (
                SpecSchemaValue::Decimal { mantissa: m1, scale: s1 },
                SpecSchemaValue::Decimal { mantissa: m2, scale: s2 },
            ) => m1 * spec_pow10(s2) < m2 * spec_pow10(s1),
            (SpecSchemaValue::Float(x), SpecSchemaValue::Float(y)) => spec_total_order_key(
                spec_canonicalize_bits(x),
            ) < spec_total_order_key(spec_canonicalize_bits(y)),
            (SpecSchemaValue::Char(x), SpecSchemaValue::Char(y)) => x < y,
            (SpecSchemaValue::Str(x), SpecSchemaValue::Str(y)) => spec_str_lt(x, y),
            (SpecSchemaValue::Collection(xs), SpecSchemaValue::Collection(ys)) => {
                spec_schema_val_seq_lt(xs, ys)
            },
            _ => false,
        }
    }
}

/// Uninterpreted Layer 2 -> Layer 4 TCB denotation hook for
/// [`SpecSchema::Regex`] (`ARC-L2-02`, `VS-SCH-01`, `VS-TCB-01`).
///
/// Declared `uninterp` and ledgered 1:1 in `TCB_MANIFEST` and
/// `docs/verification.md` so neither Layer 2 nor downstream crates unfold it in
/// Z3: regular-expression matching belongs strictly to the Layer 4 TCB
/// (`boundary/pattern.rs`) and is never claimed as SMT-proved exactness.
pub uninterp spec fn spec_regex_denotes(pattern: Seq<char>, input: Seq<char>) -> bool;

/// Abstract canonical schema model (`ARC-L2-02`).
pub enum SpecSchema {
    /// Explicit empty denotation (`∅`).
    Empty,
    /// Sealed regime-typed scalar interval.
    Interval(SpecScalarInterval),
    /// String constrained by length, unit, character alphabet, and optional
    /// stricter first-character set.
    Str {
        /// Inclusive `(lo, hi)` length bound.
        len: (int, int),
        /// Length unit (`Chars` or `Bytes`).
        unit: LenUnit,
        /// Canonical non-empty character set for all positions.
        alphabet: Seq<(char, char)>,
        /// Optional stricter canonical character set for position 0.
        first: Option<Seq<(char, char)>>,
    },
    /// Whole-string regular expression pattern (Layer 4 TCB denotation).
    Regex(Seq<char>),
    /// Non-empty, strictly sorted enumerated wire-string set.
    Enumerated(Seq<Seq<char>>),
    /// Homogeneous collection constrained by length, optional element schema,
    /// ordering, and uniqueness.
    Collection {
        /// Inclusive `(lo, hi)` item-count bound.
        len: (int, int),
        /// Optional element schema (`None` admits every element).
        element: Option<Box<Self>>,
        /// Non-decreasing element ordering under `spec_schema_val_lt`.
        sorted: bool,
        /// Pairwise distinctness of elements.
        unique: bool,
    },
    /// Canonical disjunction of `>= 2` flat strictly sorted non-`Empty` branches.
    Union(Seq<Self>),
    /// Canonical conjunction of `>= 2` flat strictly sorted non-`Empty` branches.
    Intersection(Seq<Self>),
    /// Fixed points of `morphism` inside `inner`'s denoted set.
    Canonicalized {
        /// Canonicalising morphism applied to raw input.
        morphism: Morphism,
        /// Inner schema describing the post-morphism carried set.
        inner: Box<Self>,
    },
}

/// Discriminant rank for canonical total ordering on [`SpecSchema`].
pub open spec fn spec_schema_rank(s: SpecSchema) -> nat {
    match s {
        SpecSchema::Empty => 0,
        SpecSchema::Interval(_) => 1,
        SpecSchema::Str { .. } => 2,
        SpecSchema::Regex(_) => 3,
        SpecSchema::Enumerated(_) => 4,
        SpecSchema::Collection { .. } => 5,
        SpecSchema::Union(_) => 6,
        SpecSchema::Intersection(_) => 7,
        SpecSchema::Canonicalized { .. } => 8,
    }
}

/// Strict canonical ordering on `(int, int)` length bounds.
pub open spec fn spec_len_bound_lt(a: (int, int), b: (int, int)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// Strict canonical ordering on `Option<Seq<(char, char)>>` (`None < Some(_)`).
pub open spec fn spec_opt_ranges_lt(
    a: Option<Seq<(char, char)>>,
    b: Option<Seq<(char, char)>>,
) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(r1), Some(r2)) => spec_ranges_lt(r1, r2),
        _ => false,
    }
}

/// Strict canonical ordering on `bool` (`false < true`).
pub open spec fn spec_bool_lt(a: bool, b: bool) -> bool {
    !a && b
}

/// Strict canonical ordering on `Option<Box<SpecSchema>>` (`None < Some(_)`).
pub open spec fn spec_opt_schema_lt(a: Option<Box<SpecSchema>>, b: Option<Box<SpecSchema>>) -> bool
    decreases a, b, 0nat,
{
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => spec_schema_lt(*x, *y),
        _ => false,
    }
}

/// Strict lexicographical ordering on `Seq<SpecSchema>`.
pub open spec fn spec_schema_seq_lt(a: Seq<SpecSchema>, b: Seq<SpecSchema>) -> bool
    decreases a, b, 0nat,
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] == b[0] {
        spec_schema_seq_lt(a.skip(1), b.skip(1))
    } else {
        spec_schema_lt(a[0], b[0])
    }
}

/// Concrete strict canonical total order on [`SpecSchema`] (non-trait to stay
/// outside Verus trait-recursion SCCs).
pub open spec fn spec_schema_lt(a: SpecSchema, b: SpecSchema) -> bool
    decreases a, b, 1nat,
{
    if spec_schema_rank(a) != spec_schema_rank(b) {
        spec_schema_rank(a) < spec_schema_rank(b)
    } else {
        match (a, b) {
            (SpecSchema::Empty, SpecSchema::Empty) => false,
            (SpecSchema::Interval(i1), SpecSchema::Interval(i2)) => spec_scalar_interval_lt(i1, i2),
            (
                SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
                SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
            ) => {
                if l1 != l2 {
                    spec_len_bound_lt(l1, l2)
                } else if u1 != u2 {
                    spec_len_unit_lt(u1, u2)
                } else if a1 != a2 {
                    spec_ranges_lt(a1, a2)
                } else {
                    spec_opt_ranges_lt(f1, f2)
                }
            },
            (SpecSchema::Regex(p1), SpecSchema::Regex(p2)) => spec_str_lt(p1, p2),
            (SpecSchema::Enumerated(e1), SpecSchema::Enumerated(e2)) => spec_label_seq_lt(e1, e2),
            (
                SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
                SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
            ) => {
                if l1 != l2 {
                    spec_len_bound_lt(l1, l2)
                } else if s1 != s2 {
                    spec_bool_lt(s1, s2)
                } else if u1 != u2 {
                    spec_bool_lt(u1, u2)
                } else {
                    spec_opt_schema_lt(e1, e2)
                }
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys))
            | (SpecSchema::Intersection(xs), SpecSchema::Intersection(ys)) => {
                spec_schema_seq_lt(xs, ys)
            },
            (
                SpecSchema::Canonicalized { morphism: m1, inner: i1 },
                SpecSchema::Canonicalized { morphism: m2, inner: i2 },
            ) => {
                if m1 != m2 {
                    spec_morphism_lt(m1, m2)
                } else {
                    spec_schema_lt(*i1, *i2)
                }
            },
            _ => false,
        }
    }
}

proof fn lemma_opt_ranges_lt_irreflexive(a: Option<Seq<(char, char)>>)
    ensures
        !spec_opt_ranges_lt(a, a),
{
    if let Some(r) = a {
        <CharSet as VerifiedOrd>::lemma_ord_irreflexive(r);
    }
}

proof fn lemma_opt_ranges_lt_transitive(
    a: Option<Seq<(char, char)>>,
    b: Option<Seq<(char, char)>>,
    c: Option<Seq<(char, char)>>,
)
    requires
        spec_opt_ranges_lt(a, b),
        spec_opt_ranges_lt(b, c),
    ensures
        spec_opt_ranges_lt(a, c),
{
    if let (Some(r1), Some(r2), Some(r3)) = (a, b, c) {
        <CharSet as VerifiedOrd>::lemma_ord_transitive(r1, r2, r3);
    }
}

proof fn lemma_opt_ranges_lt_total(a: Option<Seq<(char, char)>>, b: Option<Seq<(char, char)>>)
    ensures
        spec_opt_ranges_lt(a, b) || a == b || spec_opt_ranges_lt(b, a),
{
    if let (Some(r1), Some(r2)) = (a, b) {
        <CharSet as VerifiedOrd>::lemma_ord_total(r1, r2);
    }
}

proof fn lemma_opt_schema_lt_irreflexive(a: Option<Box<SpecSchema>>)
    ensures
        !spec_opt_schema_lt(a, a),
    decreases a, 0nat,
{
    if let Some(x) = a {
        lemma_schema_lt_irreflexive(*x);
    }
}

proof fn lemma_schema_seq_lt_irreflexive(a: Seq<SpecSchema>)
    ensures
        !spec_schema_seq_lt(a, a),
    decreases a, 0nat,
{
    if a.len() > 0 {
        lemma_schema_seq_lt_irreflexive(a.skip(1));
    }
}

proof fn lemma_schema_lt_irreflexive(a: SpecSchema)
    ensures
        !spec_schema_lt(a, a),
    decreases a, 1nat,
{
    match a {
        SpecSchema::Empty => {},
        SpecSchema::Interval(iv) => <ScalarInterval as VerifiedOrd>::lemma_ord_irreflexive(iv),
        SpecSchema::Str { first, .. } => lemma_opt_ranges_lt_irreflexive(first),
        SpecSchema::Regex(p) => lemma_str_lt_irreflexive(p),
        SpecSchema::Enumerated(ls) => lemma_label_seq_lt_irreflexive(ls),
        SpecSchema::Collection { element, .. } => lemma_opt_schema_lt_irreflexive(element),
        SpecSchema::Union(xs) | SpecSchema::Intersection(xs) => {
            lemma_schema_seq_lt_irreflexive(xs);
        },
        SpecSchema::Canonicalized { inner, .. } => lemma_schema_lt_irreflexive(*inner),
    }
}

proof fn lemma_opt_schema_lt_transitive(
    a: Option<Box<SpecSchema>>,
    b: Option<Box<SpecSchema>>,
    c: Option<Box<SpecSchema>>,
)
    requires
        spec_opt_schema_lt(a, b),
        spec_opt_schema_lt(b, c),
    ensures
        spec_opt_schema_lt(a, c),
    decreases a, b, c, 0nat,
{
    if let (Some(x), Some(y), Some(z)) = (a, b, c) {
        lemma_schema_lt_transitive(*x, *y, *z);
    }
}

proof fn lemma_schema_seq_lt_transitive(a: Seq<SpecSchema>, b: Seq<SpecSchema>, c: Seq<SpecSchema>)
    requires
        spec_schema_seq_lt(a, b),
        spec_schema_seq_lt(b, c),
    ensures
        spec_schema_seq_lt(a, c),
    decreases a, b, c, 0nat,
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        if a[0] == b[0] && b[0] == c[0] {
            lemma_schema_seq_lt_transitive(a.skip(1), b.skip(1), c.skip(1));
        } else if a[0] != b[0] && b[0] != c[0] {
            lemma_schema_lt_transitive(a[0], b[0], c[0]);
            lemma_schema_lt_irreflexive(a[0]);
        }
    }
}

proof fn lemma_schema_lt_transitive(a: SpecSchema, b: SpecSchema, c: SpecSchema)
    requires
        spec_schema_lt(a, b),
        spec_schema_lt(b, c),
    ensures
        spec_schema_lt(a, c),
    decreases a, b, c, 1nat,
{
    if spec_schema_rank(a) == spec_schema_rank(b) && spec_schema_rank(b) == spec_schema_rank(c) {
        match (a, b, c) {
            (SpecSchema::Interval(i1), SpecSchema::Interval(i2), SpecSchema::Interval(i3)) => {
                <ScalarInterval as VerifiedOrd>::lemma_ord_transitive(i1, i2, i3);
            },
            (
                SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
                SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
                SpecSchema::Str { len: l3, unit: u3, alphabet: a3, first: f3 },
            ) => {
                if l1 == l2 && l2 == l3 && u1 == u2 && u2 == u3 {
                    if a1 == a2 && a2 == a3 {
                        lemma_opt_ranges_lt_transitive(f1, f2, f3);
                    } else if a1 != a2 && a2 != a3 {
                        <CharSet as VerifiedOrd>::lemma_ord_transitive(a1, a2, a3);
                        <CharSet as VerifiedOrd>::lemma_ord_irreflexive(a1);
                    }
                }
            },
            (SpecSchema::Regex(p1), SpecSchema::Regex(p2), SpecSchema::Regex(p3)) => {
                lemma_str_lt_transitive(p1, p2, p3);
            },
            (
                SpecSchema::Enumerated(e1),
                SpecSchema::Enumerated(e2),
                SpecSchema::Enumerated(e3),
            ) => {
                lemma_label_seq_lt_transitive(e1, e2, e3);
            },
            (
                SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
                SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
                SpecSchema::Collection { len: l3, element: e3, sorted: s3, unique: u3 },
            ) => {
                if l1 == l2 && l2 == l3 && s1 == s2 && s2 == s3 && u1 == u2 && u2 == u3 {
                    lemma_opt_schema_lt_transitive(e1, e2, e3);
                }
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys), SpecSchema::Union(zs))
            | (
                SpecSchema::Intersection(xs),
                SpecSchema::Intersection(ys),
                SpecSchema::Intersection(zs),
            ) => {
                lemma_schema_seq_lt_transitive(xs, ys, zs);
            },
            (
                SpecSchema::Canonicalized { morphism: m1, inner: i1 },
                SpecSchema::Canonicalized { morphism: m2, inner: i2 },
                SpecSchema::Canonicalized { morphism: m3, inner: i3 },
            ) => {
                if m1 == m2 && m2 == m3 {
                    lemma_schema_lt_transitive(*i1, *i2, *i3);
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_opt_schema_lt_total(a: Option<Box<SpecSchema>>, b: Option<Box<SpecSchema>>)
    ensures
        spec_opt_schema_lt(a, b) || a == b || spec_opt_schema_lt(b, a),
    decreases a, b, 0nat,
{
    if let (Some(x), Some(y)) = (a, b) {
        lemma_schema_lt_total(*x, *y);
    }
}

proof fn lemma_schema_seq_lt_total(a: Seq<SpecSchema>, b: Seq<SpecSchema>)
    ensures
        spec_schema_seq_lt(a, b) || a == b || spec_schema_seq_lt(b, a),
    decreases a, b, 0nat,
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 {
        if a[0] == b[0] {
            lemma_schema_seq_lt_total(a.skip(1), b.skip(1));
            if a.skip(1) == b.skip(1) {
                lemma_seq_head_tail_eq(a, b);
            }
        } else {
            lemma_schema_lt_total(a[0], b[0]);
        }
    }
}

proof fn lemma_schema_lt_total(a: SpecSchema, b: SpecSchema)
    ensures
        spec_schema_lt(a, b) || a == b || spec_schema_lt(b, a),
    decreases a, b, 1nat,
{
    if spec_schema_rank(a) == spec_schema_rank(b) {
        match (a, b) {
            (SpecSchema::Interval(i1), SpecSchema::Interval(i2)) => {
                <ScalarInterval as VerifiedOrd>::lemma_ord_total(i1, i2);
            },
            (
                SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
                SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
            ) => {
                if l1 == l2 && u1 == u2 {
                    if a1 == a2 {
                        lemma_opt_ranges_lt_total(f1, f2);
                    } else {
                        <CharSet as VerifiedOrd>::lemma_ord_total(a1, a2);
                    }
                }
            },
            (SpecSchema::Regex(p1), SpecSchema::Regex(p2)) => {
                lemma_str_lt_total(p1, p2);
            },
            (SpecSchema::Enumerated(e1), SpecSchema::Enumerated(e2)) => {
                lemma_label_seq_lt_total(e1, e2);
            },
            (
                SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
                SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
            ) => {
                if l1 == l2 && s1 == s2 && u1 == u2 {
                    lemma_opt_schema_lt_total(e1, e2);
                }
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys))
            | (SpecSchema::Intersection(xs), SpecSchema::Intersection(ys)) => {
                lemma_schema_seq_lt_total(xs, ys);
            },
            (
                SpecSchema::Canonicalized { morphism: m1, inner: i1 },
                SpecSchema::Canonicalized { morphism: m2, inner: i2 },
            ) => {
                if m1 == m2 {
                    lemma_schema_lt_total(*i1, *i2);
                }
            },
            _ => {},
        }
    }
}

/// Denotation of `SpecSchema::Str` on a Unicode scalar sequence.
pub open spec fn spec_str_schema_denotes(
    len: (int, int),
    unit: LenUnit,
    alphabet: Seq<(char, char)>,
    first: Option<Seq<(char, char)>>,
    chars: Seq<char>,
) -> bool {
    let measured = match unit {
        LenUnit::Chars => chars.len() as int,
        LenUnit::Bytes => encode_utf8(chars).len() as int,
    };
    len.0 <= measured && measured <= len.1 && (forall|i: int|
        0 <= i < chars.len() ==> spec_ranges_contains(alphabet, #[trigger] chars[i]))
        && match first {
        Some(f) => chars.len() == 0 || spec_ranges_contains(f, chars[0]),
        None => true,
    }
}

impl SpecSchema {
    /// Denotational semantics `⟦self⟧(val)` over [`SpecSchemaValue`] (`ARC-L2-02`).
    pub open spec fn denotes(self, val: SpecSchemaValue) -> bool
        decreases self,
    {
        match self {
            Self::Empty => false,
            Self::Interval(iv) => spec_scalar_interval_denotes(iv, val),
            Self::Str { len, unit, alphabet, first } => match val {
                SpecSchemaValue::Str(chars) => {
                    spec_str_schema_denotes(len, unit, alphabet, first, chars)
                },
                _ => false,
            },
            Self::Regex(pattern) => match val {
                SpecSchemaValue::Str(chars) => spec_regex_denotes(pattern, chars),
                _ => false,
            },
            Self::Enumerated(labels) => match val {
                SpecSchemaValue::Str(chars) => spec_labels_contains(labels, chars),
                _ => false,
            },
            Self::Collection { len, element, sorted, unique } => match val {
                SpecSchemaValue::Collection(items) => {
                    len.0 <= items.len() && items.len() <= len.1 && (match element {
                        Some(el) => forall|i: int|
                            0 <= i < items.len() ==> el.denotes(#[trigger] items[i]),
                        None => true,
                    }) && (sorted ==> forall|i: int|
                        1 <= i < items.len() ==> !spec_schema_val_lt(
                            #[trigger] items[i],
                            items[i - 1],
                        )) && (unique ==> forall|i: int, j: int|
                        0 <= i < j < items.len() ==> (#[trigger] items[i]) != (#[trigger] items[j]))
                },
                _ => false,
            },
            Self::Union(branches) => exists|i: int|
                0 <= i < branches.len() && (#[trigger] branches[i]).denotes(val),
            Self::Intersection(branches) => forall|i: int|
                0 <= i < branches.len() ==> (#[trigger] branches[i]).denotes(val),
            Self::Canonicalized { morphism, inner } => match val {
                SpecSchemaValue::Str(chars) => {
                    spec_morphism_fixed_point(morphism, chars) && inner.denotes(val)
                },
                _ => false,
            },
        }
    }

    /// Recursive canonical well-formedness predicate for [`SpecSchema`] trees:
    ///
    /// - `Str`: `0 <= len.0 <= len.1`, canonical `alphabet`; zero-max strings
    /// - `Interval`: valid canonical integer/decimal or IEEE-754 non-NaN float
    ///   interval ([`spec_scalar_interval_valid`]).
    /// - `Enumerated`: valid non-empty strictly sorted label set
    ///   ([`spec_label_set_valid`]).
    /// - `Str`: `0 <= len.0 <= len.1`, canonical `alphabet`; zero-max strings
    ///   (`len.1 == 0`) collapse to canonical `{""}` (`len: (0, 0),
    ///   unit: LenUnit::Chars, alphabet: full, first: None`); any `Some(f)`
    ///   first-character set is a canonical strict non-empty proper subset of
    ///   `alphabet`.
    /// - `Collection`: `0 <= len.0 <= len.1`; zero-max collections (`len.1 == 0`)
    ///   collapse to `{[]}` (`len: (0, 0), element: None, sorted: false,
    ///   unique: false`); collections with `len.1 <= 1` carry `sorted: false,
    ///   unique: false`; any `Some(el)` element is non-`Empty` and canonical.
    /// - `Canonicalized`: `inner` is canonical, neither `Empty` nor a
    ///   non-string carrier (`Interval` / `Collection`), and not an immediately
    ///   nested `Canonicalized` with the same [`Morphism`].
    /// - `Regex`: structurally canonical; public construction via
    ///   `Schema::try_regex` (under `feature = "regex"`) and `define_pattern!`
    ///   guarantees standalone and anchored (`\A(?:RE)\z`) syntactic validity,
    ///   while full regular-language emptiness or equivalence (such as
    ///   `r"\b\B"`) remains outside Layer 2's decidable fragment.
    /// - `Union` / `Intersection`: valid flat strictly sorted branch list with
    ///   canonical children (and pairwise incompatible branches for
    ///   `Intersection`).
    #[verifier::opaque]
    pub open spec fn is_canonical(self) -> bool
        decreases self,
    {
        match self {
            Self::Empty | Self::Regex(_) => true,
            Self::Interval(iv) => spec_scalar_interval_valid(iv),
            Self::Enumerated(labels) => spec_label_set_valid(labels),
            Self::Str { len, unit, alphabet, first } => {
                0 <= len.0 <= len.1 && spec_canonical_ranges(alphabet) && (len.1 == 0 ==> (len.0
                    == 0 && unit == LenUnit::Chars && alphabet == seq![('\0', '\u{10FFFF}')]
                    && first.is_none())) && match first {
                    Some(f) => spec_canonical_ranges(f) && f != alphabet && (forall|c: char|
                     #[trigger]
                        spec_ranges_contains(f, c) ==> spec_ranges_contains(alphabet, c)),
                    None => true,
                }
            },
            Self::Collection { len, element, sorted, unique } => {
                0 <= len.0 <= len.1 && (len.1 == 0 ==> (len.0 == 0 && element.is_none())) && (len.1
                    <= 1 ==> (!sorted && !unique)) && match element {
                    Some(el) => *el != Self::Empty && el.is_canonical(),
                    None => true,
                }
            },
            Self::Union(branches) => {
                spec_branch_models_valid(BranchKind::Union, branches) && forall|i: int|
                    0 <= i < branches.len() ==> (#[trigger] branches[i]).is_canonical()
            },
            Self::Intersection(branches) => {
                spec_branch_models_valid(BranchKind::Intersection, branches) && forall|i: int|
                    0 <= i < branches.len() ==> (#[trigger] branches[i]).is_canonical()
            },
            Self::Canonicalized { morphism, inner } => {
                !matches!(*inner, Self::Empty | Self::Interval(_) | Self::Collection { .. }) && (
                match *inner {
                    Self::Canonicalized { morphism: inner_m, .. } => inner_m != morphism,
                    _ => true,
                }) && inner.is_canonical()
            },
        }
    }
}

/// Valid canonical [`ScalarInterval`] model predicate.
pub open spec fn spec_scalar_interval_valid(iv: SpecScalarInterval) -> bool {
    match iv {
        SpecScalarInterval::Int(i) => spec_int_interval_valid(i.lo, i.hi),
        SpecScalarInterval::Float(f) => spec_float_interval_valid(f.lo, f.hi),
        SpecScalarInterval::Decimal(d) => spec_decimal_interval_valid(d.lo, d.hi),
    }
}

/// Specification predicate: are two canonical atomic schemas pairwise
/// incompatible (neither fusable nor statically disjoint)?
#[verifier::opaque]
pub open spec fn spec_schemas_incompatible(a: SpecSchema, b: SpecSchema) -> bool {
    let da = spec_collection_depth(a);
    let db = spec_collection_depth(b);
    let bound = if da >= db {
        da
    } else {
        db
    };
    spec_fuse_two_schemas(a, b, bound) == SpecSchemaFuseOutcome::Incompatible
}

// ═════════════════════════════════════════════════════════════════════════════
// 5. Opaque Recursive `BranchList` & Sealed `Schema` + `SchemaView`
// ═════════════════════════════════════════════════════════════════════════════
/// Private structural node backing sealed [`Schema`].
///
/// Encapsulating `SchemaNode` inside opaque [`Schema`] prevents tag-vs-`BranchKind`
/// mismatch and guarantees `I_repr = ∅` structurally.
#[derive(Debug)]
enum SchemaNode {
    Empty,
    Interval(ScalarInterval),
    Str { len: LenBound, unit: LenUnit, alphabet: CharSet, first: Option<CharSet> },
    #[cfg_attr(
        not(any(feature = "regex", test)),
        expect(
            dead_code,
            reason = "Regex schemas are constructed only when `feature = \"regex\"` or crate tests are enabled"
        )
    )]
    Regex(&'static str),
    Enumerated(LabelSet),
    Collection { len: LenBound, element: Option<Box<Schema>>, sorted: bool, unique: bool },
    Union(BranchList),
    Intersection(BranchList),
    Canonicalized { morphism: Morphism, inner: Box<Schema> },
}

/// Opaque recursive canonical branch list (`VS-SELF-02`, `ARC-L2-02`).
///
/// Enforces via `#[verifier::type_invariant]`:
/// 1. `items.len() >= 2`
/// 2. No `Schema::Empty` children
/// 3. Flatness with respect to `self.kind` (no `Union` in `Union`, no
///    `Intersection` in `Intersection`)
/// 4. Strict canonical ordering (`spec_schema_lt(m[i], m[i + 1])`)
///
/// External callers cannot bypass [`BranchList::try_new`] via struct literals:
///
/// ```compile_fail
/// use vs_core::{BranchKind, BranchList};
///
/// let _bypass = BranchList { kind: BranchKind::Union, items: Vec::new() };
/// ```
#[derive(Debug)]
pub struct BranchList {
    kind: BranchKind,
    items: Vec<Schema>,
}

/// Sealed canonical schema carrying `I_repr = ∅` (`VS-SELF-02`, `ARC-L2-02`).
///
/// Read canonical trees via [`Schema::view`] returning a borrowed [`SchemaView`].
/// External callers cannot assemble invalid or uncanonical nodes:
///
/// ```compile_fail
/// use vs_core::Schema;
///
/// let _bypass = Schema { node: todo!() };
/// ```
#[derive(Debug)]
pub struct Schema {
    node: SchemaNode,
}

/// Specification predicate: is `child` allowed inside a [`BranchList`] of `kind`?
pub open spec fn spec_branch_child_allowed(kind: BranchKind, child: SpecSchema) -> bool {
    match child {
        SpecSchema::Empty => false,
        SpecSchema::Union(_) => kind != BranchKind::Union,
        SpecSchema::Intersection(_) => kind != BranchKind::Intersection,
        _ => true,
    }
}

/// Specification predicate: is every schema in `models` canonical?
#[verifier::opaque]
pub open spec fn spec_branch_models_canonical(models: Seq<SpecSchema>) -> bool {
    forall|i: int| 0 <= i < models.len() ==> (#[trigger] models[i]).is_canonical()
}

/// Specification predicate: is `models` a valid canonical branch list for `kind`?
pub open spec fn spec_branch_models_valid(kind: BranchKind, models: Seq<SpecSchema>) -> bool {
    models.len() >= 2 && (forall|i: int|
        0 <= i < models.len() ==> spec_branch_child_allowed(kind, #[trigger] models[i])) && (forall|
        i: int,
    |
        0 <= i < models.len() - 1 ==> spec_schema_lt(#[trigger] models[i], models[i + 1])) && (kind
        == BranchKind::Intersection ==> forall|i: int, j: int|
        0 <= i < j < models.len() ==> spec_schemas_incompatible(
            #[trigger] models[i],
            #[trigger] models[j],
        ))
}

/// Canonical string schema constructor at the specification level.
///
/// - Collapses zero-max strings (`len.1 == 0`) to canonical `{""}`
///   (`len: (0, 0), unit: LenUnit::Chars, alphabet: full, first: None`).
/// - When `first == Some(f)`, intersects `f` with `alphabet`:
///   - if disjoint (`None`), collapses to canonical `{""}` when
///     `LenBound::spec_contains(len, 0)` or `SpecSchema::Empty` otherwise;
///   - if equal to `alphabet`, strips redundant `first` to `None`;
///   - otherwise keeps `Some(f ∩ alphabet)` (strict non-empty proper subset of
///     `alphabet`).
pub open spec fn spec_string(
    len: (int, int),
    unit: LenUnit,
    alphabet: Seq<(char, char)>,
    first: Option<Seq<(char, char)>>,
) -> SpecSchema {
    let empty_str = SpecSchema::Str {
        len: (0, 0),
        unit: LenUnit::Chars,
        alphabet: seq![('\0', '\u{10FFFF}')],
        first: None,
    };
    if len.1 == 0 {
        empty_str
    } else {
        match first {
            None => SpecSchema::Str { len, unit, alphabet, first: None },
            Some(f) => match spec_charset_intersect(f, alphabet) {
                None => if LenBound::spec_contains(len, 0) {
                    empty_str
                } else {
                    SpecSchema::Empty
                },
                Some(ff) => {
                    let final_first = if ff == alphabet {
                        None
                    } else {
                        Some(ff)
                    };
                    SpecSchema::Str { len, unit, alphabet, first: final_first }
                },
            },
        }
    }
}

/// Denotational soundness of [`spec_string`]: canonicalising zero-max strings,
/// intersecting `first ∩ alphabet`, collapsing disjoint `first`, and stripping
/// redundant `first == alphabet` preserves exact denotation.
pub proof fn lemma_spec_string_denotes(
    len: (int, int),
    unit: LenUnit,
    alphabet: Seq<(char, char)>,
    first: Option<Seq<(char, char)>>,
    v: SpecSchemaValue,
)
    requires
        0 <= len.0 <= len.1,
        spec_canonical_ranges(alphabet),
        match first {
            Some(f) => spec_canonical_ranges(f),
            None => true,
        },
    ensures
        spec_string(len, unit, alphabet, first).denotes(v) <==> (SpecSchema::Str {
            len,
            unit,
            alphabet,
            first,
        }).denotes(v),
{
    if let SpecSchemaValue::Str(chars) = v {
        if chars.len() == 0 {
            assert(encode_utf8(chars).len() == 0);
        } else {
            crate::primitive::string::lemma_char_len_le_utf8_len(chars);
        }
        if len.1 > 0 {
            if let Some(f) = first {
                lemma_spec_ranges_intersect_raw_props(f, alphabet);
                let fr = spec_ranges_intersect_raw(f, alphabet);
                if fr.len() == 0 && chars.len() > 0 {
                    let c0 = chars[0];
                    assert(!spec_ranges_contains(fr, c0));
                    assert(!(spec_ranges_contains(f, c0) && spec_ranges_contains(alphabet, c0)));
                }
            }
        }
    }
}

/// Canonical collection schema constructor at the specification level.
///
/// - Collapses zero-max collections (`len.1 == 0`) to `{[]}` (`len: (0, 0),
///   element: None, sorted: false, unique: false`).
/// - Collapses uninhabited element schemas (`element == Some(Empty)`) to `{[]}`
///   when `LenBound::spec_contains(len, 0)`, or to `SpecSchema::Empty`
///   otherwise.
/// - Normalizes `sorted = false, unique = false` whenever `len.1 <= 1`, since
///   every sequence of length `<= 1` is vacuously sorted and unique.
pub open spec fn spec_collection(
    len: (int, int),
    element: Option<Box<SpecSchema>>,
    sorted: bool,
    unique: bool,
) -> SpecSchema {
    if len.1 == 0 {
        SpecSchema::Collection { len: (0, 0), element: None, sorted: false, unique: false }
    } else if match element {
        Some(el) => *el == SpecSchema::Empty,
        None => false,
    } {
        if LenBound::spec_contains(len, 0) {
            SpecSchema::Collection { len: (0, 0), element: None, sorted: false, unique: false }
        } else {
            SpecSchema::Empty
        }
    } else {
        let canon_sorted = if len.1 <= 1 {
            false
        } else {
            sorted
        };
        let canon_unique = if len.1 <= 1 {
            false
        } else {
            unique
        };
        SpecSchema::Collection { len, element, sorted: canon_sorted, unique: canon_unique }
    }
}

/// Canonical `Canonicalized` schema constructor at the specification level:
///
/// - Collapses uninhabited or non-string inner schemas (`Empty`, `Interval`,
///   `Collection`) to `SpecSchema::Empty`.
/// - Collapses immediately nested same-morphism `Canonicalized(m, Canonicalized(m, inner))`
///   to `Canonicalized(m, inner)` by idempotence of [`spec_morphism_fixed_point`].
pub open spec fn spec_canonicalized(morphism: Morphism, inner: SpecSchema) -> SpecSchema {
    match inner {
        SpecSchema::Empty | SpecSchema::Interval(_) | SpecSchema::Collection { .. } => {
            SpecSchema::Empty
        },
        SpecSchema::Canonicalized { morphism: inner_m, inner: _ } if inner_m == morphism => inner,
        _ => SpecSchema::Canonicalized { morphism, inner: Box::new(inner) },
    }
}

/// Denotational soundness of [`spec_collection`]: canonicalising zero-max,
/// `hi <= 1` vacuous `sorted`/`unique`, and uninhabited-element collections
/// preserves exact denotation.
pub proof fn lemma_spec_collection_denotes(
    len: (int, int),
    element: Option<Box<SpecSchema>>,
    sorted: bool,
    unique: bool,
    v: SpecSchemaValue,
)
    requires
        0 <= len.0 <= len.1,
    ensures
        spec_collection(len, element, sorted, unique).denotes(v) <==> (SpecSchema::Collection {
            len,
            element,
            sorted,
            unique,
        }).denotes(v),
{
    if let SpecSchemaValue::Collection(items) = v {
        if let Some(el) = element {
            if *el == SpecSchema::Empty && items.len() > 0 {
                assert(!el.denotes(items[0]));
            }
        }
    }
}

/// Denotational soundness of [`spec_canonicalized`]: collapsing uninhabited,
/// non-string, and same-morphism nested `Canonicalized` nodes preserves exact
/// denotation.
pub proof fn lemma_spec_canonicalized_denotes(
    morphism: Morphism,
    inner: SpecSchema,
    v: SpecSchemaValue,
)
    ensures
        spec_canonicalized(morphism, inner).denotes(v) <==> (SpecSchema::Canonicalized {
            morphism,
            inner: Box::new(inner),
        }).denotes(v),
{
    reveal_with_fuel(SpecSchema::denotes, 2);
}

/// Concrete strict canonical ordering on `(BranchKind, Seq<SpecSchema>)`.
pub open spec fn spec_branch_list_lt(
    a: (BranchKind, Seq<SpecSchema>),
    b: (BranchKind, Seq<SpecSchema>),
) -> bool {
    if a.0 != b.0 {
        spec_branch_kind_lt(a.0, b.0)
    } else {
        spec_schema_seq_lt(a.1, b.1)
    }
}

/// Elementwise model projection of a slice of [`Schema`]s.
pub open spec fn spec_schema_slice_model(s: Seq<Schema>) -> Seq<SpecSchema> {
    Seq::new(s.len(), |i: int| s[i].spec_model())
}

impl Model for Schema {
    type M = SpecSchema;

    closed spec fn model(&self) -> SpecSchema {
        self.spec_model()
    }
}

impl StableModel for Schema {

}

impl Model for BranchList {
    type M = (BranchKind, Seq<SpecSchema>);

    closed spec fn model(&self) -> (BranchKind, Seq<SpecSchema>) {
        (self.kind, self.spec_items_model())
    }
}

impl StableModel for BranchList {

}

impl BranchList {
    /// Logical branch combinator kind.
    pub closed spec fn spec_kind(self) -> BranchKind {
        self.kind
    }

    /// Deep sequence of child [`SpecSchema`] models.
    pub closed spec fn spec_items_model(self) -> Seq<SpecSchema>
        decreases self,
    {
        Seq::new(
            self.items@.len(),
            |i: int|
                if 0 <= i < self.items@.len() {
                    self.items@[i].spec_model()
                } else {
                    SpecSchema::Empty
                },
        )
    }

    /// Type invariant enforcing `len >= 2`, no `Empty`, flatness wrt `kind`,
    /// strict canonical ordering, and recursive child canonicality.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_branch_models_valid(self.kind, self.spec_items_model())
            && spec_branch_models_canonical(self.spec_items_model())
    }

    /// Expose the carried validity invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_branch_models_valid(self.spec_kind(), self.spec_items_model()),
            forall|i: int|
                0 <= i < self.spec_items_model().len() ==> (
                #[trigger] self.spec_items_model()[i]).is_canonical(),
    {
        use_type_invariant(self);
        reveal(spec_branch_models_canonical);
    }

    /// Read the combinator kind.
    #[inline]
    #[must_use]
    pub const fn kind(&self) -> (k: BranchKind)
        ensures
            k == self.spec_kind(),
    {
        self.kind
    }

    /// Number of branches (statically proved `>= 2`).
    #[expect(
        clippy::len_without_is_empty,
        reason = "BranchList is structurally non-empty (len >= 2)"
    )]
    #[inline]
    #[must_use]
    pub const fn len(&self) -> (n: usize)
        ensures
            n >= 2,
            n as nat == self.spec_items_model().len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.items.len()
    }

    /// Borrow the canonical strictly sorted branch slice.
    #[inline]
    #[must_use]
    pub const fn as_slice(&self) -> (slice: &[Schema])
        ensures
            slice@.len() >= 2,
            spec_schema_slice_model(slice@) == self.spec_items_model(),
    {
        let slice = self.items.as_slice();
        proof {
            use_type_invariant(self);
            assert(spec_schema_slice_model(slice@) =~= self.spec_items_model());
        }
        slice
    }

    /// Checked constructor enforcing `len >= 2`, no `Empty`, flatness wrt
    /// `kind`, strict canonical ordering, and pairwise branch incompatibility
    /// for [`BranchKind::Intersection`] (`VS-SELF-02`, `ARC-L2-02`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::TooFewBranches`], [`SchemaError::DisallowedBranch`],
    /// or [`SchemaError::UnsortedBranch`] on the first failing condition.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::unneeded_field_pattern,
        reason = "Verus proves 0 <= k < i < len and i >= 1; explicit field wildcards avoid rest pattern lint"
    )]
    pub fn try_new(kind: BranchKind, items: Vec<Schema>) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> spec_branch_models_valid(kind, items.model()),
            match res {
                Ok(bl) => bl.spec_kind() == kind && bl.spec_items_model() == items.model(),
                Err(SchemaError::TooFewBranches { actual }) => actual == items.model().len()
                    && actual < 2,
                Err(SchemaError::DisallowedBranch { index }) => index < items.model().len() && (
                !spec_branch_child_allowed(kind, items.model()[index as int]) || (kind
                    == BranchKind::Intersection && exists|k: int|
                    0 <= k < index && !spec_schemas_incompatible(
                        #[trigger] items.model()[k],
                        items.model()[index as int],
                    ))),
                Err(SchemaError::UnsortedBranch { index }) => 1 <= index < items.model().len()
                    && !spec_schema_lt(items.model()[index - 1], items.model()[index as int]),
                Err(_) => false,
            },
    {
        let len = items.len();
        if len < 2 {
            return Err(SchemaError::TooFewBranches { actual: len });
        }
        let mut i: usize = 0;
        while i < len
            invariant
                len == items@.len(),
                len >= 2,
                0 <= i <= len,
                forall|k: int|
                    0 <= k < i ==> spec_branch_child_allowed(kind, #[trigger] items.model()[k]),
                forall|k: int| 0 <= k < i ==> (#[trigger] items.model()[k]).is_canonical(),
                forall|k: int|
                    0 <= k < i - 1 ==> spec_schema_lt(
                        #[trigger] items.model()[k],
                        items.model()[k + 1],
                    ),
                kind == BranchKind::Intersection ==> forall|p: int, q: int|
                    0 <= p < q < i ==> spec_schemas_incompatible(
                        #[trigger] items.model()[p],
                        #[trigger] items.model()[q],
                    ),
            decreases len - i,
        {
            let item = &items[i];
            proof {
                use_type_invariant(item);
                assert(items.model()[i as int] == item.spec_model());
            }
            let allowed = match &item.node {
                SchemaNode::Empty => false,
                SchemaNode::Union(_) => !matches!(kind, BranchKind::Union),
                SchemaNode::Intersection(_) => !matches!(kind, BranchKind::Intersection),
                SchemaNode::Interval(_)
                | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
                | SchemaNode::Regex(_)
                | SchemaNode::Enumerated(_)
                | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
                | SchemaNode::Canonicalized { morphism: _, inner: _ } => true,
            };
            if !allowed {
                proof {
                    assert(!spec_branch_child_allowed(kind, items.model()[i as int]));
                }
                return Err(SchemaError::DisallowedBranch { index: i });
            }
            if i > 0 && !matches!(cmp_schemas(&items[i - 1], &items[i]), Ordering::Less) {
                proof {
                    assert(!spec_schema_lt(items.model()[i - 1], items.model()[i as int]));
                }
                return Err(SchemaError::UnsortedBranch { index: i });
            }
            if matches!(kind, BranchKind::Intersection) {
                let mut k: usize = 0;
                while k < i
                    invariant
                        len == items@.len(),
                        0 <= k <= i < len,
                        kind == BranchKind::Intersection,
                        item.spec_model() == items.model()[i as int],
                        forall|p: int|
                            0 <= p < k ==> spec_schemas_incompatible(
                                #[trigger] items.model()[p],
                                items.model()[i as int],
                            ),
                    decreases i - k,
                {
                    if !schemas_incompatible_exec(&items[k], item) {
                        proof {
                            assert(items.model()[k as int] == items@[k as int].model());
                            assert(!spec_schemas_incompatible(
                                items.model()[k as int],
                                items.model()[i as int],
                            ));
                        }
                        return Err(SchemaError::DisallowedBranch { index: i });
                    }
                    k += 1;
                }
            }
            i += 1;
        }
        proof {
            reveal(spec_branch_models_canonical);
            let ghost candidate = Self { kind, items };
            assert(candidate.spec_items_model() =~= items.model());
            assert(spec_branch_models_valid(kind, candidate.spec_items_model()));
        }
        let out = Self { kind, items };
        proof {
            assert(out.spec_items_model() =~= items.model());
        }
        Ok(out)
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::comparison_chain,
    clippy::indexing_slicing,
    reason = "Verus proves 0 <= i < a.items.len() and 0 <= i < b.items.len() before indexing"
)]
fn cmp_branch_items(a: &BranchList, b: &BranchList) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_schema_seq_lt(a.spec_items_model(), b.spec_items_model()),
        (ord == Ordering::Equal) <==> (a.spec_items_model() == b.spec_items_model()),
        (ord == Ordering::Greater) <==> spec_schema_seq_lt(
            b.spec_items_model(),
            a.spec_items_model(),
        ),
    decreases *a, *b, 0nat,
{
    let a_len = a.items.len();
    let b_len = b.items.len();
    let ghost am = a.spec_items_model();
    let ghost bm = b.spec_items_model();
    proof {
        assert(am.skip(0) =~= am);
        assert(bm.skip(0) =~= bm);
    }
    let mut i: usize = 0;
    while i < a_len && i < b_len
        invariant
            a_len == a.items@.len(),
            b_len == b.items@.len(),
            am == a.spec_items_model(),
            bm == b.spec_items_model(),
            0 <= i <= a_len,
            0 <= i <= b_len,
            forall|k: int| 0 <= k < i ==> am[k] == bm[k],
            spec_schema_seq_lt(am, bm) <==> spec_schema_seq_lt(
                am.skip(i as int),
                bm.skip(i as int),
            ),
            spec_schema_seq_lt(bm, am) <==> spec_schema_seq_lt(
                bm.skip(i as int),
                am.skip(i as int),
            ),
        decreases a_len - i,
    {
        let ghost sa = am.skip(i as int);
        let ghost sb = bm.skip(i as int);
        proof {
            assert(sa[0] == a.items@[i as int].spec_model());
            assert(sb[0] == b.items@[i as int].spec_model());
        }
        let item_ord = cmp_schemas(&a.items[i], &b.items[i]);
        if !matches!(item_ord, Ordering::Equal) {
            return item_ord;
        }
        proof {
            assert(sa.skip(1) =~= am.skip(i + 1));
            assert(sb.skip(1) =~= bm.skip(i + 1));
        }
        i += 1;
    }
    proof {
        assert(am.skip(i as int).len() == a_len - i);
        assert(bm.skip(i as int).len() == b_len - i);
    }
    if a_len < b_len {
        Ordering::Less
    } else if a_len > b_len {
        Ordering::Greater
    } else {
        proof {
            assert(am =~= bm);
        }
        Ordering::Equal
    }
}

#[expect(
    clippy::ref_option,
    reason = "Verus Model/spec_opt_ranges_lt compares &Option<CharSet> directly"
)]
fn cmp_opt_charset(a: &Option<CharSet>, b: &Option<CharSet>) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_opt_ranges_lt(a.model(), b.model()),
        (ord == Ordering::Equal) <==> (a.model() == b.model()),
        (ord == Ordering::Greater) <==> spec_opt_ranges_lt(b.model(), a.model()),
{
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(c1), Some(c2)) => c1.verified_cmp(c2),
    }
}

const fn cmp_bool(a: bool, b: bool) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_bool_lt(a, b),
        (ord == Ordering::Equal) <==> (a == b),
        (ord == Ordering::Greater) <==> spec_bool_lt(b, a),
{
    match (a, b) {
        (false, false) | (true, true) => Ordering::Equal,
        (false, true) => Ordering::Less,
        (true, false) => Ordering::Greater,
    }
}

#[expect(
    clippy::ref_option,
    reason = "Verus decreases *a, *b operates directly on &Option<Box<Schema>>"
)]
fn cmp_opt_box_schema(a: &Option<Box<Schema>>, b: &Option<Box<Schema>>) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_opt_schema_lt(
            spec_opt_box_schema_model(*a),
            spec_opt_box_schema_model(*b),
        ),
        (ord == Ordering::Equal) <==> (spec_opt_box_schema_model(*a) == spec_opt_box_schema_model(
            *b,
        )),
        (ord == Ordering::Greater) <==> spec_opt_schema_lt(
            spec_opt_box_schema_model(*b),
            spec_opt_box_schema_model(*a),
        ),
    decreases *a, *b, 0nat,
{
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(s1), Some(s2)) => cmp_schemas(s1, s2),
    }
}

/// Total recursive comparison over [`Schema`] with ZERO dead arms.
#[expect(
    clippy::too_many_lines,
    clippy::unneeded_field_pattern,
    reason = "Explicit 9x9 variant ordering without wildcard arms avoids dead branches and rest patterns"
)]
fn cmp_schemas(a: &Schema, b: &Schema) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_schema_lt(a.spec_model(), b.spec_model()),
        (ord == Ordering::Equal) <==> (a.spec_model() == b.spec_model()),
        (ord == Ordering::Greater) <==> spec_schema_lt(b.spec_model(), a.spec_model()),
    decreases *a, *b, 1nat,
{
    match &a.node {
        SchemaNode::Empty => match &b.node {
            SchemaNode::Empty => Ordering::Equal,
            SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Interval(i1) => match &b.node {
            SchemaNode::Empty => Ordering::Greater,
            SchemaNode::Interval(i2) => i1.verified_cmp(i2),
            SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Str { len: l1, unit: u1, alphabet: a1, first: f1 } => match &b.node {
            SchemaNode::Empty | SchemaNode::Interval(_) => Ordering::Greater,
            SchemaNode::Str { len: l2, unit: u2, alphabet: a2, first: f2 } => {
                let l_ord = l1.verified_cmp(l2);
                if !matches!(l_ord, Ordering::Equal) {
                    return l_ord;
                }
                let u_ord = cmp_len_unit(*u1, *u2);
                if !matches!(u_ord, Ordering::Equal) {
                    return u_ord;
                }
                let a_ord = a1.verified_cmp(a2);
                if !matches!(a_ord, Ordering::Equal) {
                    return a_ord;
                }
                cmp_opt_charset(f1, f2)
            },
            SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Regex(p1) => match &b.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ } => Ordering::Greater,
            SchemaNode::Regex(p2) => str_cmp(p1, p2),
            SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Enumerated(e1) => match &b.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_) => Ordering::Greater,
            SchemaNode::Enumerated(e2) => e1.verified_cmp(e2),
            SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Collection { len: l1, element: e1, sorted: s1, unique: u1 } => match &b.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_) => Ordering::Greater,
            SchemaNode::Collection { len: l2, element: e2, sorted: s2, unique: u2 } => {
                let l_ord = l1.verified_cmp(l2);
                if !matches!(l_ord, Ordering::Equal) {
                    return l_ord;
                }
                let s_ord = cmp_bool(*s1, *s2);
                if !matches!(s_ord, Ordering::Equal) {
                    return s_ord;
                }
                let u_ord = cmp_bool(*u1, *u2);
                if !matches!(u_ord, Ordering::Equal) {
                    return u_ord;
                }
                cmp_opt_box_schema(e1, e2)
            },
            SchemaNode::Union(_)
            | SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Union(b1) => match &b.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ } => {
                Ordering::Greater
            },
            SchemaNode::Union(b2) => cmp_branch_items(b1, b2),
            SchemaNode::Intersection(_)
            | SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Intersection(b1) => match &b.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_) => Ordering::Greater,
            SchemaNode::Intersection(b2) => cmp_branch_items(b1, b2),
            SchemaNode::Canonicalized { morphism: _, inner: _ } => Ordering::Less,
        },
        SchemaNode::Canonicalized { morphism: m1, inner: i1 } => match &b.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
            | SchemaNode::Regex(_)
            | SchemaNode::Enumerated(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ }
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_) => Ordering::Greater,
            SchemaNode::Canonicalized { morphism: m2, inner: i2 } => {
                let m_ord = cmp_morphism(*m1, *m2);
                if !matches!(m_ord, Ordering::Equal) {
                    return m_ord;
                }
                cmp_schemas(i1, i2)
            },
        },
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "Verus proves 0 <= i < bl.items.len() and structural decreases on recursive clone"
)]
fn clone_branch_list(bl: &BranchList) -> (out: BranchList)
    ensures
        out.spec_kind() == bl.spec_kind(),
        out.spec_items_model() == bl.spec_items_model(),
    decreases *bl, 0nat,
{
    proof {
        use_type_invariant(bl);
    }
    let len = bl.items.len();
    let ghost src_models = bl.spec_items_model();
    let mut items: Vec<Schema> = Vec::with_capacity(len);
    let mut i: usize = 0;
    while i < len
        invariant
            len == bl.items@.len(),
            src_models == bl.spec_items_model(),
            spec_branch_models_valid(bl.spec_kind(), src_models),
            spec_branch_models_canonical(src_models),
            0 <= i <= len,
            items@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] items@[k]).spec_model() == src_models[k],
        decreases len - i,
    {
        let cloned = clone_schema(&bl.items[i]);
        items.push(cloned);
        i += 1;
    }
    proof {
        let ghost cand = BranchList { kind: bl.kind, items };
        assert(cand.spec_items_model() =~= src_models);
        assert(spec_branch_models_valid(bl.kind, cand.spec_items_model()));
        assert(spec_branch_models_canonical(cand.spec_items_model()));
    }
    BranchList { kind: bl.kind, items }
}

#[expect(
    clippy::manual_map,
    clippy::option_if_let_else,
    reason = "Verus structural decreases requires explicit match rather than closure combinators"
)]
fn clone_schema(s: &Schema) -> (out: Schema)
    ensures
        out.spec_model() == s.spec_model(),
    decreases *s, 1nat,
{
    proof {
        use_type_invariant(s);
    }
    match &s.node {
        SchemaNode::Empty => Schema { node: SchemaNode::Empty },
        SchemaNode::Interval(iv) => Schema { node: SchemaNode::Interval(*iv) },
        SchemaNode::Str { len, unit, alphabet, first } => {
            let cloned_first = match first {
                Some(cs) => Some(cs.verified_clone()),
                None => None,
            };
            proof {
                assert(cloned_first.model() == first.model());
            }
            Schema {
                node: SchemaNode::Str {
                    len: *len,
                    unit: *unit,
                    alphabet: alphabet.verified_clone(),
                    first: cloned_first,
                },
            }
        },
        SchemaNode::Regex(pat) => Schema { node: SchemaNode::Regex(pat) },
        SchemaNode::Enumerated(ls) => Schema { node: SchemaNode::Enumerated(ls.verified_clone()) },
        SchemaNode::Collection { len, element, sorted, unique } => {
            let cloned_el = match element {
                Some(el) => Some(Box::new(clone_schema(el))),
                None => None,
            };
            proof {
                assert(spec_opt_box_schema_model(cloned_el) == spec_opt_box_schema_model(*element));
            }
            Schema {
                node: SchemaNode::Collection {
                    len: *len,
                    element: cloned_el,
                    sorted: *sorted,
                    unique: *unique,
                },
            }
        },
        SchemaNode::Union(bl) => Schema { node: SchemaNode::Union(clone_branch_list(bl)) },
        SchemaNode::Intersection(bl) => {
            Schema { node: SchemaNode::Intersection(clone_branch_list(bl)) }
        },
        SchemaNode::Canonicalized { morphism, inner } => Schema {
            node: SchemaNode::Canonicalized {
                morphism: *morphism,
                inner: Box::new(clone_schema(inner)),
            },
        },
    }
}

impl VerifiedClone for BranchList {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        clone_branch_list(self)
    }
}

impl VerifiedEq for BranchList {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(self.verified_cmp(other), Ordering::Equal)
    }
}

impl VerifiedOrd for BranchList {
    open spec fn spec_lt(
        a: (BranchKind, Seq<SpecSchema>),
        b: (BranchKind, Seq<SpecSchema>),
    ) -> bool {
        spec_branch_list_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: (BranchKind, Seq<SpecSchema>)) {
        lemma_schema_seq_lt_irreflexive(a.1);
    }

    proof fn lemma_ord_transitive(
        a: (BranchKind, Seq<SpecSchema>),
        b: (BranchKind, Seq<SpecSchema>),
        c: (BranchKind, Seq<SpecSchema>),
    ) {
        if a.0 == b.0 && b.0 == c.0 {
            lemma_schema_seq_lt_transitive(a.1, b.1, c.1);
        }
    }

    proof fn lemma_ord_total(a: (BranchKind, Seq<SpecSchema>), b: (BranchKind, Seq<SpecSchema>)) {
        if a.0 == b.0 {
            lemma_schema_seq_lt_total(a.1, b.1);
        }
    }

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let k_ord = cmp_branch_kind(self.kind, other.kind);
        if !matches!(k_ord, Ordering::Equal) {
            return k_ord;
        }
        cmp_branch_items(self, other)
    }
}

impl VerifiedClone for Schema {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        clone_schema(self)
    }
}

impl VerifiedEq for Schema {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(cmp_schemas(self, other), Ordering::Equal)
    }
}

impl VerifiedOrd for Schema {
    open spec fn spec_lt(a: SpecSchema, b: SpecSchema) -> bool {
        spec_schema_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecSchema) {
        lemma_schema_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: SpecSchema, b: SpecSchema, c: SpecSchema) {
        lemma_schema_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: SpecSchema, b: SpecSchema) {
        lemma_schema_lt_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        cmp_schemas(self, other)
    }
}

/// Model projection for `Option<Box<Schema>>`.
pub closed spec fn spec_opt_box_schema_model(opt: Option<Box<Schema>>) -> Option<Box<SpecSchema>>
    decreases opt,
{
    match opt {
        Some(el) => Some(Box::new((*el).spec_model())),
        None => None,
    }
}

/// Borrowed read-only view of a canonical [`Schema`] tree (`ARC-L2-02`).
///
/// Provides total `match`-ability without any construction path back into
/// [`Schema`], preserving `I_repr = ∅` across all consumers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchemaView<'schema> {
    /// Explicit empty set (`∅`).
    Empty,
    /// Sealed regime-typed scalar interval.
    Interval(ScalarInterval),
    /// String constrained by length, unit, character alphabet, and optional
    /// stricter first-character set.
    Str {
        /// Admitted inclusive length range.
        len: LenBound,
        /// Length measurement unit (`Chars` or `Bytes`).
        unit: LenUnit,
        /// Canonical non-empty character set for all positions.
        alphabet: &'schema CharSet,
        /// Optional stricter canonical character set for the first character.
        first: Option<&'schema CharSet>,
    },
    /// Whole-string regular expression pattern fragment (`\A(?:RE)\z`; Layer 4
    /// TCB denotation, not claimed as SMT-proved exactness).
    ///
    /// Raw unvalidated `Schema::regex` is crate-private; downstream crates must
    /// construct regex schemas through validated `Schema::try_regex` (under
    /// `feature = "regex"`) or `Pattern<P>::schema()`:
    ///
    /// ```compile_fail
    /// use vs_core::Schema;
    ///
    /// let _ = Schema::regex("(");
    /// ```
    Regex(&'static str),
    /// Canonical non-empty, strictly sorted enumerated wire-string set.
    Enumerated(&'schema LabelSet),
    /// Homogeneous collection constrained by length, optional element schema,
    /// ordering, and uniqueness.
    Collection {
        /// Admitted item-count range.
        len: LenBound,
        /// Optional element schema (`None` admits every element).
        element: Option<&'schema Schema>,
        /// Elements are non-decreasing (`Sorted`).
        sorted: bool,
        /// Elements are pairwise distinct (`Distinct`).
        unique: bool,
    },
    /// Canonical disjunction (`BranchKind::Union`, `len >= 2`, flat, sorted).
    Union(&'schema BranchList),
    /// Canonical conjunction (`BranchKind::Intersection`, `len >= 2`, flat, sorted).
    Intersection(&'schema BranchList),
    /// Fixed points of `morphism` inside `inner`'s denoted set.
    Canonicalized {
        /// Canonicalising morphism applied to raw input.
        morphism: Morphism,
        /// Inner schema describing the post-morphism carried set.
        inner: &'schema Schema,
    },
}

// ═════════════════════════════════════════════════════════════════════════════
// 6. Total, Panic-Free Canonical Algebra (`union`, `intersect`, fusion)
// ═════════════════════════════════════════════════════════════════════════════
/// Strictly adjacent-sorted schema sequence is pairwise strictly ordered.
proof fn lemma_schema_seq_strictly_sorted_pairwise(xs: Seq<SpecSchema>, i: int, j: int)
    requires
        forall|k: int| 0 <= k < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[k], xs[k + 1]),
        0 <= i < j < xs.len(),
    ensures
        spec_schema_lt(xs[i], xs[j]),
        xs[i] != xs[j],
    decreases j - i,
{
    if j == i + 1 {
        assert(spec_schema_lt(xs[i], xs[i + 1]));
    } else {
        lemma_schema_seq_strictly_sorted_pairwise(xs, i, j - 1);
        assert(spec_schema_lt(xs[j - 1], xs[j]));
        lemma_schema_lt_transitive(xs[i], xs[j - 1], xs[j]);
    }
    lemma_schema_lt_irreflexive(xs[i]);
}

/// Specification: insert `item` into a strictly sorted sequence `acc`, skipping
/// duplicates.
pub open spec fn spec_insert_schema_sorted(acc: Seq<SpecSchema>, item: SpecSchema) -> Seq<
    SpecSchema,
>
    decreases acc.len(),
{
    if acc.len() == 0 {
        seq![item]
    } else if spec_schema_lt(item, acc[0]) {
        seq![item] + acc
    } else if item == acc[0] {
        acc
    } else {
        seq![acc[0]] + spec_insert_schema_sorted(acc.skip(1), item)
    }
}

/// Membership of `x` in a sequence of `SpecSchema`s.
pub open spec fn spec_schema_seq_contains(xs: Seq<SpecSchema>, x: SpecSchema) -> bool {
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]) == x
}

/// Proves [`spec_insert_schema_sorted`] preserves strict sorting, branch child
/// admissibility, and exact element membership.
proof fn lemma_spec_insert_schema_sorted(acc: Seq<SpecSchema>, item: SpecSchema, kind: BranchKind)
    requires
        forall|k: int| 0 <= k < acc.len() ==> spec_branch_child_allowed(kind, #[trigger] acc[k]),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        spec_branch_child_allowed(kind, item),
    ensures
        ({
            let out = spec_insert_schema_sorted(acc, item);
            &&& out.len() >= 1
            &&& forall|k: int|
                0 <= k < out.len() ==> spec_branch_child_allowed(kind, #[trigger] out[k])
            &&& forall|k: int|
                0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
            &&& forall|x: SpecSchema| #[trigger]
                spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                    acc,
                    x,
                ))
        }),
    decreases acc.len(),
{
    let out = spec_insert_schema_sorted(acc, item);
    if acc.len() == 0 {
        assert(out == seq![item]);
        assert forall|x: SpecSchema|
            spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                acc,
                x,
            )) by {
            if spec_schema_seq_contains(out, x) {
                let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == x;
                assert(i == 0);
            }
            if x == item {
                assert(out[0] == x);
            }
        };
    } else if spec_schema_lt(item, acc[0]) {
        assert(out == seq![item] + acc);
        assert forall|k: int| 0 <= k < out.len() implies spec_branch_child_allowed(
            kind,
            #[trigger] out[k],
        ) by {
            if k == 0 {
                assert(out[0] == item);
            } else {
                assert(out[k] == acc[k - 1]);
            }
        };
        assert forall|k: int| 0 <= k < out.len() - 1 implies spec_schema_lt(
            #[trigger] out[k],
            out[k + 1],
        ) by {
            if k == 0 {
                assert(out[0] == item && out[1] == acc[0]);
            } else {
                assert(out[k] == acc[k - 1] && out[k + 1] == acc[k]);
            }
        };
        assert forall|x: SpecSchema|
            spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                acc,
                x,
            )) by {
            if spec_schema_seq_contains(out, x) {
                let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == x;
                if i == 0 {
                    assert(x == item);
                } else {
                    assert(acc[i - 1] == x);
                }
            }
            if x == item {
                assert(out[0] == x);
            } else if spec_schema_seq_contains(acc, x) {
                let i = choose|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]) == x;
                assert(out[i + 1] == x);
            }
        };
    } else if item == acc[0] {
        assert(out == acc);
        assert(acc[0] == item);
    } else {
        lemma_schema_lt_total(acc[0], item);
        assert(spec_schema_lt(acc[0], item));
        let tail = acc.skip(1);
        assert forall|k: int| 0 <= k < tail.len() implies spec_branch_child_allowed(
            kind,
            #[trigger] tail[k],
        ) by {
            assert(tail[k] == acc[k + 1]);
        };
        assert forall|k: int| 0 <= k < tail.len() - 1 implies spec_schema_lt(
            #[trigger] tail[k],
            tail[k + 1],
        ) by {
            assert(tail[k] == acc[k + 1] && tail[k + 1] == acc[k + 2]);
        };
        lemma_spec_insert_schema_sorted(tail, item, kind);
        let tail_out = spec_insert_schema_sorted(tail, item);
        assert(out == seq![acc[0]] + tail_out);
        assert forall|k: int| 0 <= k < out.len() implies spec_branch_child_allowed(
            kind,
            #[trigger] out[k],
        ) by {
            if k == 0 {
                assert(out[0] == acc[0]);
            } else {
                assert(out[k] == tail_out[k - 1]);
            }
        };
        assert forall|k: int| 0 <= k < out.len() - 1 implies spec_schema_lt(
            #[trigger] out[k],
            out[k + 1],
        ) by {
            if k == 0 {
                assert(out[0] == acc[0] && out[1] == tail_out[0]);
                assert(spec_schema_seq_contains(tail_out, tail_out[0]));
                if tail_out[0] == item {
                    assert(spec_schema_lt(acc[0], item));
                } else {
                    let j = choose|j: int|
                        0 <= j < tail.len() && (#[trigger] tail[j]) == tail_out[0];
                    lemma_schema_seq_strictly_sorted_pairwise(acc, 0, j + 1);
                    assert(acc[j + 1] == tail[j]);
                }
            } else {
                assert(out[k] == tail_out[k - 1] && out[k + 1] == tail_out[k]);
            }
        };
        assert forall|x: SpecSchema|
            spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                acc,
                x,
            )) by {
            if spec_schema_seq_contains(out, x) {
                let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == x;
                if i == 0 {
                    assert(acc[0] == x);
                } else {
                    assert(tail_out[i - 1] == x);
                    assert(spec_schema_seq_contains(tail_out, x));
                    if x != item {
                        let j = choose|j: int| 0 <= j < tail.len() && (#[trigger] tail[j]) == x;
                        assert(acc[j + 1] == x);
                    }
                }
            }
            if x == item {
                assert(spec_schema_seq_contains(tail_out, x));
                let i = choose|i: int| 0 <= i < tail_out.len() && (#[trigger] tail_out[i]) == x;
                assert(out[i + 1] == x);
            } else if spec_schema_seq_contains(acc, x) {
                let i = choose|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]) == x;
                if i == 0 {
                    assert(out[0] == x);
                } else {
                    assert(tail[i - 1] == x);
                    assert(spec_schema_seq_contains(tail, x));
                    assert(spec_schema_seq_contains(tail_out, x));
                    let j = choose|j: int| 0 <= j < tail_out.len() && (#[trigger] tail_out[j]) == x;
                    assert(out[j + 1] == x);
                }
            }
        };
    }
}

/// Proof helper: inserting `item` at position `pos` matches `spec_insert_schema_sorted`.
proof fn lemma_insert_at_matches_spec(orig: Seq<SpecSchema>, item: SpecSchema, pos: int)
    requires
        0 <= pos <= orig.len(),
        forall|k: int| 0 <= k < orig.len() - 1 ==> spec_schema_lt(#[trigger] orig[k], orig[k + 1]),
        forall|k: int| 0 <= k < pos ==> spec_schema_lt(#[trigger] orig[k], item),
        pos < orig.len() ==> spec_schema_lt(item, orig[pos]),
    ensures
        spec_insert_schema_sorted(orig, item) =~= orig.subrange(0, pos) + seq![item]
            + orig.subrange(pos, orig.len() as int),
    decreases pos,
{
    if pos == 0 {
        if orig.len() == 0 {
            assert(orig.subrange(0, 0) + seq![item] + orig.subrange(0, 0) =~= seq![item]);
        } else {
            assert(spec_schema_lt(item, orig[0]));
            assert(orig.subrange(0, 0) + seq![item] + orig.subrange(0, orig.len() as int) =~= seq![
                item,
            ] + orig);
        }
    } else {
        assert(spec_schema_lt(orig[0], item));
        lemma_schema_lt_irreflexive(orig[0]);
        if spec_schema_lt(item, orig[0]) {
            lemma_schema_lt_transitive(orig[0], item, orig[0]);
        }
        let tail = orig.skip(1);
        lemma_insert_at_matches_spec(tail, item, pos - 1);
        assert(tail.subrange(0, pos - 1) =~= orig.subrange(1, pos));
        assert(tail.subrange(pos - 1, tail.len() as int) =~= orig.subrange(pos, orig.len() as int));
        assert(seq![orig[0]] + orig.subrange(1, pos) =~= orig.subrange(0, pos));
    }
}

/// Proof helper: when `orig[pos] == item`, `spec_insert_schema_sorted` is a no-op.
proof fn lemma_duplicate_at_matches_spec(orig: Seq<SpecSchema>, item: SpecSchema, pos: int)
    requires
        0 <= pos < orig.len(),
        forall|k: int| 0 <= k < orig.len() - 1 ==> spec_schema_lt(#[trigger] orig[k], orig[k + 1]),
        orig[pos] == item,
    ensures
        spec_insert_schema_sorted(orig, item) =~= orig,
    decreases pos,
{
    if pos == 0 {
        lemma_schema_lt_irreflexive(item);
    } else {
        lemma_schema_seq_strictly_sorted_pairwise(orig, 0, pos);
        assert(spec_schema_lt(orig[0], item));
        if spec_schema_lt(item, orig[0]) {
            lemma_schema_lt_transitive(orig[0], item, orig[0]);
            lemma_schema_lt_irreflexive(orig[0]);
        }
        lemma_duplicate_at_matches_spec(orig.skip(1), item, pos - 1);
        assert(seq![orig[0]] + orig.skip(1) =~= orig);
    }
}

/// Proof helper: inserting a canonical schema into a canonical sequence
/// preserves canonicality of every element.
proof fn lemma_insert_preserves_canonical(
    base: Seq<SpecSchema>,
    fin: Seq<SpecSchema>,
    item: SpecSchema,
)
    requires
        fin == spec_insert_schema_sorted(base, item),
        forall|k: int| 0 <= k < base.len() ==> (#[trigger] base[k]).is_canonical(),
        item.is_canonical(),
    ensures
        forall|k: int| 0 <= k < fin.len() ==> (#[trigger] fin[k]).is_canonical(),
{
    lemma_spec_insert_schema_sorted_contains(base, item);
    assert forall|k: int| 0 <= k < fin.len() implies (#[trigger] fin[k]).is_canonical() by {
        let x = fin[k];
        assert(spec_schema_seq_contains(fin, x));
        if x != item {
            let q = choose|q: int| 0 <= q < base.len() && (#[trigger] base[q]) == x;
            assert(base[q].is_canonical());
        }
    };
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::semicolon_if_nothing_returned,
    reason = "Verus proves 0 <= pos <= acc.len() before indexing and insert and forbids trailing ; on proof block"
)]
fn insert_schema_sorted_unique(acc: &mut Vec<Schema>, item: Schema, Ghost(kind): Ghost<BranchKind>)
    requires
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_branch_child_allowed(
                kind,
                #[trigger] old(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> (#[trigger] old(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < old(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] old(acc).model()[k],
                old(acc).model()[k + 1],
            ),
        spec_branch_child_allowed(kind, item.model()),
        item.model().is_canonical(),
    ensures
        final(acc).model() == spec_insert_schema_sorted(old(acc).model(), item.model()),
        final(acc).model().len() >= 1,
        forall|k: int|
            0 <= k < final(acc).model().len() ==> spec_branch_child_allowed(
                kind,
                #[trigger] final(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < final(acc).model().len() ==> (#[trigger] final(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < final(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] final(acc).model()[k],
                final(acc).model()[k + 1],
            ),
{
    let len = acc.len();
    let ghost orig = acc.model();
    let ghost item_m = item.model();
    let mut pos: usize = 0;
    let mut found_gt = false;
    while pos < len && !found_gt
        invariant
            len == acc@.len(),
            acc.model() == orig,
            item_m == item.model(),
            spec_branch_child_allowed(kind, item_m),
            item_m.is_canonical(),
            0 <= pos <= len,
            found_gt ==> (pos < len && spec_schema_lt(item_m, orig[pos as int])),
            forall|k: int|
                0 <= k < orig.len() ==> spec_branch_child_allowed(kind, #[trigger] orig[k]),
            forall|k: int| 0 <= k < orig.len() ==> (#[trigger] orig[k]).is_canonical(),
            forall|k: int|
                0 <= k < orig.len() - 1 ==> spec_schema_lt(#[trigger] orig[k], orig[k + 1]),
            forall|k: int| 0 <= k < pos ==> spec_schema_lt(#[trigger] orig[k], item_m),
        decreases
                len - pos,
                if found_gt {
                    0nat
                } else {
                    1nat
                },
    {
        proof {
            assert(orig[pos as int] == acc@[pos as int].spec_model());
            assert(item_m == item.spec_model());
        }
        match cmp_schemas(&acc[pos], &item) {
            Ordering::Less => {
                pos += 1;
            },
            Ordering::Equal => {
                proof {
                    lemma_duplicate_at_matches_spec(orig, item_m, pos as int);
                    lemma_spec_insert_schema_sorted(orig, item_m, kind);
                }
                return;
            },
            Ordering::Greater => {
                found_gt = true;
            },
        }
    }
    proof {
        if pos < len {
            assert(spec_schema_lt(item_m, orig[pos as int]));
        }
    }
    acc.insert(pos, item);
    proof {
        assert(acc.model() =~= orig.subrange(0, pos as int) + seq![item_m] + orig.subrange(
            pos as int,
            orig.len() as int,
        ));
        lemma_insert_at_matches_spec(orig, item_m, pos as int);
        lemma_spec_insert_schema_sorted(orig, item_m, kind);
        lemma_insert_preserves_canonical(orig, acc.model(), item_m);
    }
}

/// Specification: wrap canonical branch sequence into `Empty` (0), singleton
/// (1), or `Union`/`Intersection` (`>= 2`).
pub open spec fn spec_wrap_branches(kind: BranchKind, items: Seq<SpecSchema>) -> SpecSchema {
    if items.len() == 0 {
        SpecSchema::Empty
    } else if items.len() == 1 {
        items[0]
    } else {
        match kind {
            BranchKind::Union => SpecSchema::Union(items),
            BranchKind::Intersection => SpecSchema::Intersection(items),
        }
    }
}

/// Specification: accumulate flattened, sorted, deduplicated non-`Empty` union
/// branches from `item` into `acc`.
pub open spec fn spec_union_push(acc: Seq<SpecSchema>, item: SpecSchema) -> Seq<SpecSchema>
    decreases item, 1nat,
{
    match item {
        SpecSchema::Empty => acc,
        SpecSchema::Union(xs) => spec_union_fold(acc, xs),
        _ => spec_insert_schema_sorted(acc, item),
    }
}

/// Specification: fold a sequence of union operands into `acc`.
pub open spec fn spec_union_fold(acc: Seq<SpecSchema>, items: Seq<SpecSchema>) -> Seq<SpecSchema>
    decreases items, 0nat,
{
    if items.len() == 0 {
        acc
    } else {
        spec_union_fold(spec_union_push(acc, items[0]), items.skip(1))
    }
}

/// Canonical union specification over an arbitrary sequence of schemas
/// (`VS-SELF-02`, `ARC-L2-02`).
pub open spec fn spec_schema_union(items: Seq<SpecSchema>) -> SpecSchema {
    spec_wrap_branches(BranchKind::Union, spec_union_fold(Seq::empty(), items))
}

/// Disjunctive denotation over a sequence of `SpecSchema`s.
pub open spec fn spec_seq_any_denotes(xs: Seq<SpecSchema>, v: SpecSchemaValue) -> bool {
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).denotes(v)
}

/// Conjunctive denotation over a sequence of `SpecSchema`s.
pub open spec fn spec_seq_all_denotes(xs: Seq<SpecSchema>, v: SpecSchemaValue) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).denotes(v)
}

proof fn lemma_intersection_denotes_eq(xs: Seq<SpecSchema>, v: SpecSchemaValue)
    ensures
        SpecSchema::Intersection(xs).denotes(v) <==> spec_seq_all_denotes(xs, v),
{
    reveal_with_fuel(SpecSchema::denotes, 2);
    if SpecSchema::Intersection(xs).denotes(v) {
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]).denotes(v) by {
            assert(xs[i].denotes(v));
        };
    }
    if spec_seq_all_denotes(xs, v) {
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]).denotes(v) by {
            assert(xs[i].denotes(v));
        };
    }
}

/// Proves [`spec_union_push`] and [`spec_union_fold`] preserve canonical union
/// branch invariants and exact disjunctive denotation.
proof fn lemma_spec_union_push(acc: Seq<SpecSchema>, item: SpecSchema)
    requires
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(BranchKind::Union, #[trigger] acc[k]),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
    ensures
        ({
            let out = spec_union_push(acc, item);
            &&& forall|k: int|
                0 <= k < out.len() ==> spec_branch_child_allowed(
                    BranchKind::Union,
                    #[trigger] out[k],
                )
            &&& forall|k: int|
                0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
            &&& forall|v: SpecSchemaValue| #[trigger]
                spec_seq_any_denotes(out, v) <==> (item.denotes(v) || spec_seq_any_denotes(acc, v))
        }),
    decreases item, 1nat,
{
    match item {
        SpecSchema::Empty => {},
        SpecSchema::Union(xs) => {
            lemma_spec_union_fold(acc, xs);
            let out = spec_union_fold(acc, xs);
            assert forall|v: SpecSchemaValue|
                spec_seq_any_denotes(out, v) <==> (item.denotes(v) || spec_seq_any_denotes(
                    acc,
                    v,
                )) by {
                assert(item.denotes(v) == spec_seq_any_denotes(xs, v));
            };
        },
        _ => {
            lemma_spec_insert_schema_sorted(acc, item, BranchKind::Union);
            let out = spec_insert_schema_sorted(acc, item);
            assert forall|v: SpecSchemaValue|
                spec_seq_any_denotes(out, v) <==> (item.denotes(v) || spec_seq_any_denotes(
                    acc,
                    v,
                )) by {
                if spec_seq_any_denotes(out, v) {
                    let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]).denotes(v);
                    let x = out[i];
                    assert(spec_schema_seq_contains(out, x));
                    if x != item {
                        let j = choose|j: int| 0 <= j < acc.len() && (#[trigger] acc[j]) == x;
                        assert(acc[j].denotes(v));
                    }
                }
                if item.denotes(v) {
                    assert(spec_schema_seq_contains(out, item));
                    let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == item;
                    assert(out[i].denotes(v));
                } else if spec_seq_any_denotes(acc, v) {
                    let i = choose|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]).denotes(v);
                    let x = acc[i];
                    assert(spec_schema_seq_contains(acc, x));
                    assert(spec_schema_seq_contains(out, x));
                    let j = choose|j: int| 0 <= j < out.len() && (#[trigger] out[j]) == x;
                    assert(out[j].denotes(v));
                }
            };
        },
    }
}

proof fn lemma_spec_union_fold(acc: Seq<SpecSchema>, items: Seq<SpecSchema>)
    requires
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(BranchKind::Union, #[trigger] acc[k]),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
    ensures
        ({
            let out = spec_union_fold(acc, items);
            &&& forall|k: int|
                0 <= k < out.len() ==> spec_branch_child_allowed(
                    BranchKind::Union,
                    #[trigger] out[k],
                )
            &&& forall|k: int|
                0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
            &&& forall|v: SpecSchemaValue| #[trigger]
                spec_seq_any_denotes(out, v) <==> (spec_seq_any_denotes(acc, v)
                    || spec_seq_any_denotes(items, v))
        }),
    decreases items, 0nat,
{
    if items.len() > 0 {
        let mid = spec_union_push(acc, items[0]);
        lemma_spec_union_push(acc, items[0]);
        let tail = items.skip(1);
        lemma_spec_union_fold(mid, tail);
        let out = spec_union_fold(mid, tail);
        assert forall|v: SpecSchemaValue|
            spec_seq_any_denotes(out, v) <==> (spec_seq_any_denotes(acc, v) || spec_seq_any_denotes(
                items,
                v,
            )) by {
            if spec_seq_any_denotes(items, v) {
                let i = choose|i: int| 0 <= i < items.len() && (#[trigger] items[i]).denotes(v);
                if i == 0 {
                    assert(items[0].denotes(v));
                } else {
                    assert(tail[i - 1].denotes(v));
                }
            }
            if spec_seq_any_denotes(tail, v) {
                let i = choose|i: int| 0 <= i < tail.len() && (#[trigger] tail[i]).denotes(v);
                assert(items[i + 1].denotes(v));
            }
        };
    }
}

/// Denotational exactness of [`spec_schema_union`] (`VS-SELF-02`, `VS-SCH-01`).
pub proof fn lemma_spec_schema_union_denotes(items: Seq<SpecSchema>, v: SpecSchemaValue)
    ensures
        spec_schema_union(items).denotes(v) <==> exists|i: int|
            0 <= i < items.len() && (#[trigger] items[i]).denotes(v),
{
    lemma_spec_union_fold(Seq::empty(), items);
    let acc = spec_union_fold(Seq::empty(), items);
    assert(spec_seq_any_denotes(acc, v) <==> (spec_seq_any_denotes(Seq::empty(), v)
        || spec_seq_any_denotes(items, v)));
    assert(!spec_seq_any_denotes(Seq::empty(), v));
    assert(spec_seq_any_denotes(acc, v) <==> spec_seq_any_denotes(items, v));
    if acc.len() == 0 {
        assert(spec_schema_union(items) == SpecSchema::Empty);
        assert(!spec_seq_any_denotes(acc, v));
    } else if acc.len() == 1 {
        assert(spec_schema_union(items) == acc[0]);
        if spec_seq_any_denotes(acc, v) {
            let i = choose|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]).denotes(v);
            assert(i == 0);
        }
        if acc[0].denotes(v) {
            assert(0 <= 0 < acc.len() && acc[0].denotes(v));
        }
    } else {
        assert(spec_schema_union(items) == SpecSchema::Union(acc));
        assert(SpecSchema::Union(acc).denotes(v) == spec_seq_any_denotes(acc, v));
    }
}

#[expect(
    clippy::unreachable,
    clippy::wildcard_enum_match_arm,
    reason = "Verus Ghost(...) expands to unreachable!() under rustc and non-Union/Empty nodes are uniform"
)]
fn union_push_exec(acc: &mut Vec<Schema>, item: Schema)
    requires
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_branch_child_allowed(
                BranchKind::Union,
                #[trigger] old(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> (#[trigger] old(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < old(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] old(acc).model()[k],
                old(acc).model()[k + 1],
            ),
    ensures
        final(acc).model() == spec_union_push(old(acc).model(), item.model()),
        forall|k: int|
            0 <= k < final(acc).model().len() ==> spec_branch_child_allowed(
                BranchKind::Union,
                #[trigger] final(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < final(acc).model().len() ==> (#[trigger] final(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < final(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] final(acc).model()[k],
                final(acc).model()[k + 1],
            ),
    decreases spec_schema_size(item.model()), 0nat,
{
    proof {
        use_type_invariant(&item);
    }
    let ghost item_m = item.model();
    match item.node {
        SchemaNode::Empty => {},
        SchemaNode::Union(bl) => {
            proof {
                use_type_invariant(&bl);
                assert(bl.items.model() =~= bl.spec_items_model());
                assert(item_m == SpecSchema::Union(bl.items.model()));
                assert(spec_schema_size(item_m) == 1 + spec_seq_schema_size(bl.items.model()));
            }
            union_fold_exec(acc, bl.items);
        },
        node => {
            let rebuilt = Schema { node };
            proof {
                assert(rebuilt.model() == item_m);
            }
            insert_schema_sorted_unique(acc, rebuilt, Ghost(BranchKind::Union));
        },
    }
}

#[expect(
    clippy::semicolon_if_nothing_returned,
    reason = "Verus proof block syntax forbids trailing semicolon"
)]
fn union_fold_exec(acc: &mut Vec<Schema>, items: Vec<Schema>)
    requires
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_branch_child_allowed(
                BranchKind::Union,
                #[trigger] old(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> (#[trigger] old(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < old(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] old(acc).model()[k],
                old(acc).model()[k + 1],
            ),
    ensures
        final(acc).model() == spec_union_fold(old(acc).model(), items.model()),
        forall|k: int|
            0 <= k < final(acc).model().len() ==> spec_branch_child_allowed(
                BranchKind::Union,
                #[trigger] final(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < final(acc).model().len() ==> (#[trigger] final(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < final(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] final(acc).model()[k],
                final(acc).model()[k + 1],
            ),
    decreases spec_seq_schema_size(items.model()), 1nat,
{
    let ghost all_m = items.model();
    let ghost orig_size = spec_seq_schema_size(all_m);
    let mut rem = items;
    rem.reverse();
    let ghost total = all_m.len();
    let ghost mut processed: int = 0;
    proof {
        assert(all_m.skip(0) =~= all_m);
    }
    while !rem.is_empty()
        invariant
            all_m == items.model(),
            total == all_m.len(),
            orig_size == spec_seq_schema_size(all_m),
            0 <= processed <= total,
            processed + rem@.len() == total,
            forall|k: int|
                0 <= k < rem@.len() ==> (#[trigger] rem@[k]).model() == all_m[total - 1 - k],
            forall|k: int|
                0 <= k < acc.model().len() ==> spec_branch_child_allowed(
                    BranchKind::Union,
                    #[trigger] acc.model()[k],
                ),
            forall|k: int|
                0 <= k < acc.model().len() ==> (#[trigger] acc.model()[k]).is_canonical(),
            forall|k: int|
                0 <= k < acc.model().len() - 1 ==> spec_schema_lt(
                    #[trigger] acc.model()[k],
                    acc.model()[k + 1],
                ),
            spec_union_fold(old(acc).model(), all_m) == spec_union_fold(
                acc.model(),
                all_m.skip(processed),
            ),
        decreases rem@.len(),
    {
        let next = crate::kernel::unwrap_proved_some(rem.pop());
        proof {
            let tail = all_m.skip(processed);
            assert(tail.len() > 0);
            assert(tail[0] == all_m[processed]);
            assert(next.model() == all_m[processed]);
            assert(tail.skip(1) =~= all_m.skip(processed + 1));
            lemma_seq_schema_size_elem(all_m, processed);
            assert(spec_schema_size(next.model()) <= spec_seq_schema_size(items.model()));
        }
        union_push_exec(acc, next);
        proof {
            processed = processed + 1;
        }
    }
    proof {
        assert(rem@.len() == 0);
        assert(processed == total);
        assert(all_m.skip(processed).len() == 0);
    }
}

/// Two-pointer specification of intersecting two strictly separated
/// Unicode scalar range sequences.
pub open spec fn spec_ranges_intersect_raw(a: Seq<(char, char)>, b: Seq<(char, char)>) -> Seq<
    (char, char),
>
    decreases a.len() + b.len(),
{
    if a.len() == 0 || b.len() == 0 {
        Seq::empty()
    } else {
        let ra = a[0];
        let rb = b[0];
        let lo = if ra.0 >= rb.0 {
            ra.0
        } else {
            rb.0
        };
        let hi = if ra.1 <= rb.1 {
            ra.1
        } else {
            rb.1
        };
        let tail = if ra.1 < rb.1 {
            spec_ranges_intersect_raw(a.skip(1), b)
        } else if rb.1 < ra.1 {
            spec_ranges_intersect_raw(a, b.skip(1))
        } else {
            spec_ranges_intersect_raw(a.skip(1), b.skip(1))
        };
        if lo <= hi {
            seq![(lo, hi)] + tail
        } else {
            tail
        }
    }
}

/// Canonical intersection specification for [`CharSet::intersection`].
pub open spec fn spec_charset_intersect(a: Seq<(char, char)>, b: Seq<(char, char)>) -> Option<
    Seq<(char, char)>,
> {
    let rs = spec_ranges_intersect_raw(a, b);
    if rs.len() == 0 {
        None
    } else {
        Some(rs)
    }
}

proof fn lemma_sep_weaken(hi1: char, hi2: char, lo1: char, lo2: char)
    requires
        hi1 <= hi2,
        lo1 <= lo2,
        spec_strictly_separated(hi2, lo1),
    ensures
        spec_strictly_separated(hi1, lo2),
{
    lemma_char_succ_exact(hi1);
    lemma_char_succ_exact(hi2);
    if hi1 < hi2 {
        let s1 = spec_char_succ(hi1).unwrap();
        let s2 = spec_char_succ(hi2).unwrap();
        assert(s1 <= hi2);
        assert(s1 < s2);
        assert(s1 < lo2);
    }
}

proof fn lemma_ranges_strictly_ordered(rs: Seq<(char, char)>, i: int, j: int)
    requires
        forall|k: int| 0 <= k < rs.len() ==> CharRange::spec_admits(#[trigger] rs[k]),
        spec_strictly_separated_ranges(rs),
        0 <= i < j < rs.len(),
    ensures
        rs[i].1 < rs[j].0,
    decreases j - i,
{
    if j == i + 1 {
        assert(spec_strictly_separated(rs[i].1, rs[i + 1].0));
        lemma_char_succ_exact(rs[i].1);
    } else {
        lemma_ranges_strictly_ordered(rs, i, j - 1);
        assert(spec_strictly_separated(rs[j - 1].1, rs[j].0));
        lemma_char_succ_exact(rs[j - 1].1);
        assert(rs[j - 1].0 <= rs[j - 1].1);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_spec_ranges_intersect_raw_props(
    a: Seq<(char, char)>,
    b: Seq<(char, char)>,
)
    requires
        forall|k: int| 0 <= k < a.len() ==> CharRange::spec_admits(#[trigger] a[k]),
        spec_strictly_separated_ranges(a),
        forall|k: int| 0 <= k < b.len() ==> CharRange::spec_admits(#[trigger] b[k]),
        spec_strictly_separated_ranges(b),
    ensures
        ({
            let out = spec_ranges_intersect_raw(a, b);
            &&& forall|k: int| 0 <= k < out.len() ==> CharRange::spec_admits(#[trigger] out[k])
            &&& spec_strictly_separated_ranges(out)
            &&& (out.len() > 0 ==> (a.len() > 0 && a[0].0 <= out[0].0 && b.len() > 0 && b[0].0
                <= out[0].0))
            &&& forall|c: char| #[trigger]
                spec_ranges_contains(out, c) <==> (spec_ranges_contains(a, c)
                    && spec_ranges_contains(b, c))
        }),
    decreases a.len() + b.len(),
{
    if a.len() > 0 && b.len() > 0 {
        let ra = a[0];
        let rb = b[0];
        let lo = if ra.0 >= rb.0 {
            ra.0
        } else {
            rb.0
        };
        let hi = if ra.1 <= rb.1 {
            ra.1
        } else {
            rb.1
        };
        let a1 = a.skip(1);
        let b1 = b.skip(1);
        assert forall|k: int| 0 <= k < a1.len() implies CharRange::spec_admits(
            #[trigger] a1[k],
        ) by {
            assert(a1[k] == a[k + 1]);
        };
        assert forall|k: int| 0 <= k < a1.len() - 1 implies spec_strictly_separated(
            (#[trigger] a1[k]).1,
            a1[k + 1].0,
        ) by {
            assert(a1[k] == a[k + 1] && a1[k + 1] == a[k + 2]);
        };
        assert forall|k: int| 0 <= k < b1.len() implies CharRange::spec_admits(
            #[trigger] b1[k],
        ) by {
            assert(b1[k] == b[k + 1]);
        };
        assert forall|k: int| 0 <= k < b1.len() - 1 implies spec_strictly_separated(
            (#[trigger] b1[k]).1,
            b1[k + 1].0,
        ) by {
            assert(b1[k] == b[k + 1] && b1[k + 1] == b[k + 2]);
        };
        let tail = if ra.1 < rb.1 {
            lemma_spec_ranges_intersect_raw_props(a1, b);
            spec_ranges_intersect_raw(a1, b)
        } else if rb.1 < ra.1 {
            lemma_spec_ranges_intersect_raw_props(a, b1);
            spec_ranges_intersect_raw(a, b1)
        } else {
            lemma_spec_ranges_intersect_raw_props(a1, b1);
            spec_ranges_intersect_raw(a1, b1)
        };
        let out = spec_ranges_intersect_raw(a, b);
        if tail.len() > 0 {
            if ra.1 < rb.1 {
                assert(spec_strictly_separated(a[0].1, a[1].0));
                lemma_char_succ_exact(a[0].1);
                assert(a[0].0 <= a[0].1 < a[1].0 <= tail[0].0);
                if lo <= hi {
                    lemma_sep_weaken(hi, a[0].1, a[1].0, tail[0].0);
                }
            } else if rb.1 < ra.1 {
                assert(spec_strictly_separated(b[0].1, b[1].0));
                lemma_char_succ_exact(b[0].1);
                assert(b[0].0 <= b[0].1 < b[1].0 <= tail[0].0);
                if lo <= hi {
                    lemma_sep_weaken(hi, b[0].1, b[1].0, tail[0].0);
                }
            } else {
                assert(spec_strictly_separated(a[0].1, a[1].0));
                assert(spec_strictly_separated(b[0].1, b[1].0));
                lemma_char_succ_exact(a[0].1);
                lemma_char_succ_exact(b[0].1);
                assert(a[0].0 <= a[0].1 < a[1].0 <= tail[0].0);
                assert(b[0].0 <= b[0].1 < b[1].0 <= tail[0].0);
                if lo <= hi {
                    lemma_sep_weaken(hi, a[0].1, a[1].0, tail[0].0);
                }
            }
        }
        if lo <= hi {
            assert(out == seq![(lo, hi)] + tail);
            assert forall|k: int| 0 <= k < out.len() implies CharRange::spec_admits(
                #[trigger] out[k],
            ) by {
                if k > 0 {
                    assert(out[k] == tail[k - 1]);
                }
            };
            assert forall|k: int| 0 <= k < out.len() - 1 implies spec_strictly_separated(
                (#[trigger] out[k]).1,
                out[k + 1].0,
            ) by {
                if k == 0 {
                    assert(out[0] == (lo, hi) && out[1] == tail[0]);
                } else {
                    assert(out[k] == tail[k - 1] && out[k + 1] == tail[k]);
                }
            };
        }
        assert forall|c: char| #[trigger]
            spec_ranges_contains(out, c) <==> (spec_ranges_contains(a, c) && spec_ranges_contains(
                b,
                c,
            )) by {
            if spec_ranges_contains(out, c) {
                let idx = choose|i: int|
                    0 <= i < out.len() && CharRange::spec_contains(#[trigger] out[i], c);
                if lo <= hi {
                    if idx == 0 {
                        assert(CharRange::spec_contains(a[0], c));
                        assert(CharRange::spec_contains(b[0], c));
                    } else {
                        assert(CharRange::spec_contains(tail[idx - 1], c));
                        assert(spec_ranges_contains(tail, c));
                        if ra.1 < rb.1 {
                            let ia = choose|i: int|
                                0 <= i < a1.len() && CharRange::spec_contains(#[trigger] a1[i], c);
                            assert(CharRange::spec_contains(a[ia + 1], c));
                        } else if rb.1 < ra.1 {
                            let ib = choose|i: int|
                                0 <= i < b1.len() && CharRange::spec_contains(#[trigger] b1[i], c);
                            assert(CharRange::spec_contains(b[ib + 1], c));
                        } else {
                            let ia = choose|i: int|
                                0 <= i < a1.len() && CharRange::spec_contains(#[trigger] a1[i], c);
                            let ib = choose|i: int|
                                0 <= i < b1.len() && CharRange::spec_contains(#[trigger] b1[i], c);
                            assert(CharRange::spec_contains(a[ia + 1], c));
                            assert(CharRange::spec_contains(b[ib + 1], c));
                        }
                    }
                } else {
                    assert(CharRange::spec_contains(tail[idx], c));
                    assert(spec_ranges_contains(tail, c));
                    if ra.1 < rb.1 {
                        let ia = choose|i: int|
                            0 <= i < a1.len() && CharRange::spec_contains(#[trigger] a1[i], c);
                        assert(CharRange::spec_contains(a[ia + 1], c));
                    } else if rb.1 < ra.1 {
                        let ib = choose|i: int|
                            0 <= i < b1.len() && CharRange::spec_contains(#[trigger] b1[i], c);
                        assert(CharRange::spec_contains(b[ib + 1], c));
                    } else {
                        let ia = choose|i: int|
                            0 <= i < a1.len() && CharRange::spec_contains(#[trigger] a1[i], c);
                        let ib = choose|i: int|
                            0 <= i < b1.len() && CharRange::spec_contains(#[trigger] b1[i], c);
                        assert(CharRange::spec_contains(a[ia + 1], c));
                        assert(CharRange::spec_contains(b[ib + 1], c));
                    }
                }
            }
            if spec_ranges_contains(a, c) && spec_ranges_contains(b, c) {
                let ia = choose|i: int|
                    0 <= i < a.len() && CharRange::spec_contains(#[trigger] a[i], c);
                let ib = choose|i: int|
                    0 <= i < b.len() && CharRange::spec_contains(#[trigger] b[i], c);
                if ia == 0 && ib == 0 {
                    assert(lo <= c <= hi);
                    assert(CharRange::spec_contains(out[0], c));
                } else if ia == 0 {
                    lemma_ranges_strictly_ordered(b, 0, ib);
                    assert(rb.1 < c <= ra.1);
                    assert(rb.1 < ra.1);
                    assert(CharRange::spec_contains(b1[ib - 1], c));
                    assert(spec_ranges_contains(tail, c));
                    let k = choose|k: int|
                        0 <= k < tail.len() && CharRange::spec_contains(#[trigger] tail[k], c);
                    if lo <= hi {
                        assert(CharRange::spec_contains(out[k + 1], c));
                    } else {
                        assert(CharRange::spec_contains(out[k], c));
                    }
                } else if ib == 0 {
                    lemma_ranges_strictly_ordered(a, 0, ia);
                    assert(ra.1 < c <= rb.1);
                    assert(ra.1 < rb.1);
                    assert(CharRange::spec_contains(a1[ia - 1], c));
                    assert(spec_ranges_contains(tail, c));
                    let k = choose|k: int|
                        0 <= k < tail.len() && CharRange::spec_contains(#[trigger] tail[k], c);
                    if lo <= hi {
                        assert(CharRange::spec_contains(out[k + 1], c));
                    } else {
                        assert(CharRange::spec_contains(out[k], c));
                    }
                } else {
                    assert(CharRange::spec_contains(a1[ia - 1], c));
                    assert(CharRange::spec_contains(b1[ib - 1], c));
                    assert(spec_ranges_contains(tail, c));
                    let k = choose|k: int|
                        0 <= k < tail.len() && CharRange::spec_contains(#[trigger] tail[k], c);
                    if lo <= hi {
                        assert(CharRange::spec_contains(out[k + 1], c));
                    } else {
                        assert(CharRange::spec_contains(out[k], c));
                    }
                }
            }
        };
    }
}

proof fn lemma_charset_intersect_eq(a: &CharSet, b: &CharSet, res: &Option<CharSet>)
    requires
        spec_canonical_ranges(a.model()),
        spec_canonical_ranges(b.model()),
        match res {
            Some(cs) => spec_canonical_ranges(cs.model()) && (forall|c: char| #[trigger]
                cs.spec_contains(c) <==> (a.spec_contains(c) && b.spec_contains(c))),
            None => forall|c: char| !(a.spec_contains(c) && b.spec_contains(c)),
        },
    ensures
        res.model() == spec_charset_intersect(a.model(), b.model()),
{
    lemma_spec_ranges_intersect_raw_props(a.model(), b.model());
    let spec_rs = spec_ranges_intersect_raw(a.model(), b.model());
    match res {
        Some(cs) => {
            if spec_rs.len() == 0 {
                let c0 = cs.model()[0].0;
                assert(CharRange::spec_contains(cs.model()[0], c0));
                assert(cs.spec_contains(c0));
                assert(spec_ranges_contains(spec_rs, c0));
            }
            assert(spec_canonical_ranges(spec_rs));
            assert forall|c: char| #[trigger]
                spec_ranges_contains(cs.model(), c) <==> spec_ranges_contains(spec_rs, c) by {
                assert(cs.spec_contains(c) <==> (a.spec_contains(c) && b.spec_contains(c)));
            };
            lemma_canonical_unique(cs.model(), spec_rs);
        },
        None => {
            if spec_rs.len() > 0 {
                let c0 = spec_rs[0].0;
                assert(CharRange::spec_contains(spec_rs[0], c0));
                assert(spec_ranges_contains(spec_rs, c0));
                assert(a.spec_contains(c0) && b.spec_contains(c0));
            }
        },
    }
}

/// Specification of [`fuse_str_schemas`].
#[verifier::opaque]
pub open spec fn spec_fuse_str_schemas(
    l1: (int, int),
    u: LenUnit,
    a1: Seq<(char, char)>,
    f1: Option<Seq<(char, char)>>,
    l2: (int, int),
    a2: Seq<(char, char)>,
    f2: Option<Seq<(char, char)>>,
) -> SpecSchema {
    let empty_str = SpecSchema::Str {
        len: (0, 0),
        unit: LenUnit::Chars,
        alphabet: seq![('\0', '\u{10FFFF}')],
        first: None,
    };
    match LenBound::spec_intersect(l1, l2) {
        None => SpecSchema::Empty,
        Some(len) => match spec_charset_intersect(a1, a2) {
            None => if LenBound::spec_contains(len, 0) {
                empty_str
            } else {
                SpecSchema::Empty
            },
            Some(alpha) => match (f1, f2) {
                (None, None) => spec_string(len, u, alpha, None),
                (Some(cs), None) | (None, Some(cs)) => spec_string(len, u, alpha, Some(cs)),
                (Some(c1), Some(c2)) => match spec_charset_intersect(c1, c2) {
                    Some(c12) => spec_string(len, u, alpha, Some(c12)),
                    None => if LenBound::spec_contains(len, 0) {
                        empty_str
                    } else {
                        SpecSchema::Empty
                    },
                },
            },
        },
    }
}

/// Fuse two `Str` schemas with identical [`LenUnit`], routing canonicalisation
/// through [`Schema::string`] and returning `Empty` when disjoint or canonical
/// `{""}` (`len 0..=0`, `LenUnit::Chars`, `CharSet::full()`, `first: None`)
/// when only the empty string survives.
#[expect(
    clippy::ref_option,
    clippy::too_many_lines,
    reason = "borrows SchemaNode::Str first field directly and inline Verus proof blocks expand line count"
)]
fn fuse_str_schemas(
    l1: LenBound,
    u: LenUnit,
    a1: &CharSet,
    f1: &Option<CharSet>,
    l2: LenBound,
    a2: &CharSet,
    f2: &Option<CharSet>,
) -> (out: Schema)
    ensures
        0 <= l1.model().0 <= l1.model().1,
        0 <= l2.model().0 <= l2.model().1,
        out.model() == spec_fuse_str_schemas(
            l1.model(),
            u,
            a1.model(),
            f1.model(),
            l2.model(),
            a2.model(),
            f2.model(),
        ),
        out.model() == SpecSchema::Empty || matches!(out.model(), SpecSchema::Str { .. }),
        forall|v: SpecSchemaValue| #[trigger]
            out.model().denotes(v) <==> (SpecSchema::Str {
                len: l1.model(),
                unit: u,
                alphabet: a1.model(),
                first: f1.model(),
            }.denotes(v) && SpecSchema::Str {
                len: l2.model(),
                unit: u,
                alphabet: a2.model(),
                first: f2.model(),
            }.denotes(v)),
{
    proof {
        reveal(spec_fuse_str_schemas);
        l1.lemma_wf();
        l2.lemma_wf();
        a1.lemma_wf();
        a2.lemma_wf();
        if let Some(c) = f1 {
            c.lemma_wf();
        }
        if let Some(c) = f2 {
            c.lemma_wf();
        }
    }
    let Some(len) = l1.intersect(&l2) else {
        return Schema::empty();
    };
    let alpha_opt = a1.intersection(a2);
    proof {
        lemma_charset_intersect_eq(a1, a2, &alpha_opt);
    }
    let Some(alpha) = alpha_opt else {
        let out = if len.contains(0) {
            Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None)
        } else {
            Schema::empty()
        };
        proof {
            assert forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (SpecSchema::Str {
                    len: l1.model(),
                    unit: u,
                    alphabet: a1.model(),
                    first: f1.model(),
                }.denotes(v) && SpecSchema::Str {
                    len: l2.model(),
                    unit: u,
                    alphabet: a2.model(),
                    first: f2.model(),
                }.denotes(v)) by {
                lemma_spec_fuse_str_schemas_denotes(
                    l1.model(),
                    u,
                    a1.model(),
                    f1.model(),
                    l2.model(),
                    a2.model(),
                    f2.model(),
                    v,
                );
            };
        }
        return out;
    };
    let merged_first: Option<CharSet> = match (f1, f2) {
        (None, None) => None,
        (Some(cs), None) | (None, Some(cs)) => Some(cs.verified_clone()),
        (Some(c1), Some(c2)) => {
            let c12_opt = c1.intersection(c2);
            proof {
                lemma_charset_intersect_eq(c1, c2, &c12_opt);
            }
            let Some(c12) = c12_opt else {
                let out = if len.contains(0) {
                    Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None)
                } else {
                    Schema::empty()
                };
                proof {
                    assert forall|v: SpecSchemaValue| #[trigger]
                        out.model().denotes(v) <==> (SpecSchema::Str {
                            len: l1.model(),
                            unit: u,
                            alphabet: a1.model(),
                            first: f1.model(),
                        }.denotes(v) && SpecSchema::Str {
                            len: l2.model(),
                            unit: u,
                            alphabet: a2.model(),
                            first: f2.model(),
                        }.denotes(v)) by {
                        lemma_spec_fuse_str_schemas_denotes(
                            l1.model(),
                            u,
                            a1.model(),
                            f1.model(),
                            l2.model(),
                            a2.model(),
                            f2.model(),
                            v,
                        );
                    };
                }
                return out;
            };
            Some(c12)
        },
    };
    let out = Schema::string(len, u, alpha, merged_first);
    proof {
        assert forall|v: SpecSchemaValue| #[trigger]
            out.model().denotes(v) <==> (SpecSchema::Str {
                len: l1.model(),
                unit: u,
                alphabet: a1.model(),
                first: f1.model(),
            }.denotes(v) && SpecSchema::Str {
                len: l2.model(),
                unit: u,
                alphabet: a2.model(),
                first: f2.model(),
            }.denotes(v)) by {
            lemma_spec_fuse_str_schemas_denotes(
                l1.model(),
                u,
                a1.model(),
                f1.model(),
                l2.model(),
                a2.model(),
                f2.model(),
                v,
            );
        };
    }
    out
}

/// Collection-nesting depth measure for proving termination of recursive
/// schema intersection.
pub open spec fn spec_collection_depth(s: SpecSchema) -> nat
    decreases s, 1nat,
{
    match s {
        SpecSchema::Empty
        | SpecSchema::Interval(_)
        | SpecSchema::Str { .. }
        | SpecSchema::Regex(_)
        | SpecSchema::Enumerated(_) => 0,
        SpecSchema::Collection { element: None, .. } => 0,
        SpecSchema::Collection { element: Some(el), .. } => 1 + spec_collection_depth(*el),
        SpecSchema::Canonicalized { inner, .. } => spec_collection_depth(*inner),
        SpecSchema::Union(xs) | SpecSchema::Intersection(xs) => spec_seq_max_coll_depth(xs),
    }
}

/// Maximum collection-nesting depth across a sequence of schemas.
pub open spec fn spec_seq_max_coll_depth(xs: Seq<SpecSchema>) -> nat
    decreases xs, 0nat,
{
    if xs.len() == 0 {
        0
    } else {
        let head = spec_collection_depth(xs[0]);
        let tail = spec_seq_max_coll_depth(xs.skip(1));
        if head >= tail {
            head
        } else {
            tail
        }
    }
}

/// Structural node count of a [`SpecSchema`] (strictly decreases when
/// flattening `Intersection(xs)`).
pub open spec fn spec_schema_size(s: SpecSchema) -> nat
    decreases s, 1nat,
{
    match s {
        SpecSchema::Empty
        | SpecSchema::Interval(_)
        | SpecSchema::Str { .. }
        | SpecSchema::Regex(_)
        | SpecSchema::Enumerated(_) => 1,
        SpecSchema::Collection { element: None, .. } => 1,
        SpecSchema::Collection { element: Some(el), .. } => 1 + spec_schema_size(*el),
        SpecSchema::Canonicalized { inner, .. } => 1 + spec_schema_size(*inner),
        SpecSchema::Union(xs) | SpecSchema::Intersection(xs) => 1 + spec_seq_schema_size(xs),
    }
}

/// Sum of node counts across a sequence of schemas (plus one per element so
/// every non-empty sequence strictly dominates both its head and its tail).
pub open spec fn spec_seq_schema_size(xs: Seq<SpecSchema>) -> nat
    decreases xs, 0nat,
{
    if xs.len() == 0 {
        0
    } else {
        1 + spec_schema_size(xs[0]) + spec_seq_schema_size(xs.skip(1))
    }
}

proof fn lemma_seq_max_coll_depth_elem(xs: Seq<SpecSchema>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        spec_collection_depth(xs[i]) <= spec_seq_max_coll_depth(xs),
    decreases xs.len(),
{
    if i > 0 {
        lemma_seq_max_coll_depth_elem(xs.skip(1), i - 1);
    }
}

proof fn lemma_seq_max_coll_depth_bound(xs: Seq<SpecSchema>, bound: nat)
    requires
        forall|i: int| 0 <= i < xs.len() ==> spec_collection_depth(#[trigger] xs[i]) <= bound,
    ensures
        spec_seq_max_coll_depth(xs) <= bound,
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(spec_collection_depth(xs[0]) <= bound);
        assert forall|i: int| 0 <= i < xs.skip(1).len() implies spec_collection_depth(
            #[trigger] xs.skip(1)[i],
        ) <= bound by {
            assert(xs.skip(1)[i] == xs[i + 1]);
        };
        lemma_seq_max_coll_depth_bound(xs.skip(1), bound);
    }
}

proof fn lemma_seq_schema_size_elem(xs: Seq<SpecSchema>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        spec_schema_size(xs[i]) <= spec_seq_schema_size(xs),
    decreases xs.len(),
{
    if i > 0 {
        lemma_seq_schema_size_elem(xs.skip(1), i - 1);
    }
}

/// Coarse mutually disjoint carrier domain for non-combinator schemas.
///
/// Two schemas belonging to distinct `Some(domain)` families denote disjoint
/// subsets of [`SpecSchemaValue`], so their intersection is unconditionally
/// `Empty`. Within `CarrierDomain::Int`, [`IntInterval::intersect`] separately
/// resolves disjoint [`IntScalarKind`] sub-families (`Integer`, `Duration`,
/// `Date`, `DateTime`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CarrierDomain {
    Int,
    Float,
    Decimal,
    Str,
    Collection,
}

spec fn spec_carrier_domain_id(d: CarrierDomain) -> u8 {
    match d {
        CarrierDomain::Int => 0,
        CarrierDomain::Float => 1,
        CarrierDomain::Decimal => 2,
        CarrierDomain::Str => 3,
        CarrierDomain::Collection => 4,
    }
}

const fn carrier_domain_id(d: CarrierDomain) -> (id: u8)
    ensures
        id == spec_carrier_domain_id(d),
{
    match d {
        CarrierDomain::Int => 0,
        CarrierDomain::Float => 1,
        CarrierDomain::Decimal => 2,
        CarrierDomain::Str => 3,
        CarrierDomain::Collection => 4,
    }
}

/// Coarse carrier-domain discriminant for a non-combinator [`SpecSchema`]:
/// `Some(0)` = integer-regime scalar, `Some(1)` = float scalar,
/// `Some(2)` = decimal scalar, `Some(3)` = string, `Some(4)` = collection,
/// `None` = empty/combinator.
pub open spec fn spec_schema_domain_id(s: SpecSchema) -> Option<u8> {
    match s {
        SpecSchema::Interval(SpecScalarInterval::Int(_)) => Some(0u8),
        SpecSchema::Interval(SpecScalarInterval::Float(_)) => Some(1u8),
        SpecSchema::Interval(SpecScalarInterval::Decimal(_)) => Some(2u8),
        SpecSchema::Str { .. }
        | SpecSchema::Regex(_)
        | SpecSchema::Enumerated(_)
        | SpecSchema::Canonicalized { .. } => Some(3u8),
        SpecSchema::Collection { .. } => Some(4u8),
        SpecSchema::Empty | SpecSchema::Union(_) | SpecSchema::Intersection(_) => None,
    }
}

#[expect(
    clippy::unneeded_field_pattern,
    clippy::wildcard_enum_match_arm,
    reason = "explicit field wildcards satisfy rest_pattern_accessible_field and Empty/Union/Intersection share None"
)]
const fn schema_domain(s: &Schema) -> (dom: Option<CarrierDomain>)
    ensures
        match dom {
            Some(d) => spec_schema_domain_id(s.model()) == Some(spec_carrier_domain_id(d)),
            None => spec_schema_domain_id(s.model()) is None,
        },
{
    match &s.node {
        SchemaNode::Interval(ScalarInterval::Int(_)) => Some(CarrierDomain::Int),
        SchemaNode::Interval(ScalarInterval::Float(_)) => Some(CarrierDomain::Float),
        SchemaNode::Interval(ScalarInterval::Decimal(_)) => Some(CarrierDomain::Decimal),
        SchemaNode::Str { len: _, unit: _, alphabet: _, first: _ }
        | SchemaNode::Regex(_)
        | SchemaNode::Enumerated(_)
        | SchemaNode::Canonicalized { morphism: _, inner: _ } => Some(CarrierDomain::Str),
        SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ } => {
            Some(CarrierDomain::Collection)
        },
        _ => None,
    }
}

proof fn lemma_schema_domain_sound(s: SpecSchema, v: SpecSchemaValue)
    requires
        s.denotes(v),
    ensures
        match spec_schema_domain_id(s) {
            Some(
                0u8,
            ) => matches!(
                v,
                SpecSchemaValue::Int(_)
                    | SpecSchemaValue::Duration(_)
                    | SpecSchemaValue::Date(_)
                    | SpecSchemaValue::DateTime(_)
            ),
            Some(1u8) => matches!(v, SpecSchemaValue::Float(_)),
            Some(2u8) => matches!(v, SpecSchemaValue::Decimal { .. }),
            Some(3u8) => matches!(v, SpecSchemaValue::Str(_)),
            Some(4u8) => matches!(v, SpecSchemaValue::Collection(_)),
            _ => true,
        },
{
}

/// Predicate: every scalar in a canonical range sequence lies in pure ASCII (`<= '\u{7F}'`).
#[verifier::opaque]
pub open spec fn spec_charset_is_ascii(rs: Seq<(char, char)>) -> bool {
    rs.len() > 0 && rs[rs.len() - 1].1 <= '\u{7F}'
}

/// Proves that in a canonical [`CharSet`], `rs.last().1 <= '\u{7F}'` implies
/// every member scalar `c` satisfies `c <= '\u{7F}'`.
proof fn lemma_canonical_ranges_max_bound(rs: Seq<(char, char)>, i: int)
    requires
        spec_canonical_ranges(rs),
        0 <= i < rs.len(),
    ensures
        rs[i].1 <= rs[rs.len() - 1].1,
    decreases rs.len() - 1 - i,
{
    if i < rs.len() - 1 {
        assert(spec_strictly_separated(rs[i].1, rs[i + 1].0));
        assert(CharRange::spec_admits(rs[i + 1]));
        assert(spec_scalar_ordinal(rs[i].1) < spec_scalar_ordinal(rs[i + 1].0));
        assert(rs[i].1 <= rs[i + 1].1);
        lemma_canonical_ranges_max_bound(rs, i + 1);
    }
}

proof fn lemma_charset_is_ascii_contains(rs: Seq<(char, char)>, c: char)
    requires
        spec_canonical_ranges(rs),
        spec_charset_is_ascii(rs),
        spec_ranges_contains(rs, c),
    ensures
        c <= '\u{7F}',
{
    reveal(spec_charset_is_ascii);
    let idx = choose|i: int| 0 <= i < rs.len() && CharRange::spec_contains(#[trigger] rs[i], c);
    lemma_canonical_ranges_max_bound(rs, idx);
}

/// O(1) check whether every scalar in a canonical [`CharSet`] is pure ASCII (`<= '\u{7F}'`).
const fn charset_is_ascii(cs: &CharSet) -> (ascii: bool)
    ensures
        ascii <==> spec_charset_is_ascii(cs.model()),
{
    proof {
        reveal(spec_charset_is_ascii);
        cs.lemma_wf();
    }
    *cs.last_range().hi() <= '\u{7F}'
}

/// Every Unicode scalar encodes to at most 4 UTF-8 bytes, so
/// `encode_utf8(s).len() <= 4 * s.len()`.
proof fn lemma_utf8_len_le_4_char_len(s: Seq<char>)
    ensures
        encode_utf8(s).len() <= 4 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let init = s.drop_last();
        let last = s.last();
        assert(init.push(last) =~= s);
        encode_utf8_push(init, last);
        lemma_utf8_len_le_4_char_len(init);
        assert(encode_scalar(last as u32).len() <= 4);
    }
}

/// Every ASCII scalar (`<= '\u{7F}'`) encodes to exactly 1 UTF-8 byte, so
/// `encode_utf8(s).len() == s.len()` for all pure-ASCII strings.
proof fn lemma_ascii_utf8_len_eq_char_len(s: Seq<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) <= '\u{7F}',
    ensures
        encode_utf8(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let init = s.drop_last();
        let last = s.last();
        assert(init.push(last) =~= s);
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]) <= '\u{7F}' by {
            assert(init[i] == s[i]);
        };
        assert(last == s[s.len() - 1]);
        encode_utf8_push(init, last);
        lemma_ascii_utf8_len_eq_char_len(init);
        assert(encode_scalar(last as u32).len() == 1);
    }
}

/// Commutativity of [`spec_charset_intersect`] on canonical range sequences.
proof fn lemma_charset_intersect_comm(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        spec_canonical_ranges(a),
        spec_canonical_ranges(b),
    ensures
        spec_charset_intersect(a, b) == spec_charset_intersect(b, a),
{
    lemma_spec_ranges_intersect_raw_props(a, b);
    lemma_spec_ranges_intersect_raw_props(b, a);
    let rab = spec_ranges_intersect_raw(a, b);
    let rba = spec_ranges_intersect_raw(b, a);
    if rab.len() == 0 {
        if rba.len() > 0 {
            let c0 = rba[0].0;
            assert(CharRange::spec_contains(rba[0], c0));
            assert(spec_ranges_contains(rba, c0));
            assert(spec_ranges_contains(rab, c0));
        }
    } else if rba.len() == 0 {
        let c0 = rab[0].0;
        assert(CharRange::spec_contains(rab[0], c0));
        assert(spec_ranges_contains(rab, c0));
        assert(spec_ranges_contains(rba, c0));
    } else {
        assert forall|c: char| spec_ranges_contains(rab, c) <==> spec_ranges_contains(rba, c) by {};
        lemma_canonical_unique(rab, rba);
    }
}

/// Specification predicate: cross-unit `Chars` vs `Bytes` bounds are
/// uninhabited because every Unicode scalar encodes to `1..=4` UTF-8 bytes
/// (`4 * c_hi < b_lo || b_hi < c_lo`).
pub open spec fn spec_cross_unit_str_disjoint(c_len: (int, int), b_len: (int, int)) -> bool {
    4 * c_len.1 < b_len.0 || b_len.1 < c_len.0
}

/// Overflow-free executable test for [`spec_cross_unit_str_disjoint`].
#[expect(
    clippy::arithmetic_side_effects,
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "Verus guards c_hi <= usize::MAX / 4 before multiplying by 4"
)]
const fn cross_unit_str_disjoint(c_len: LenBound, b_len: LenBound) -> (disjoint: bool)
    ensures
        disjoint <==> spec_cross_unit_str_disjoint(c_len.model(), b_len.model()),
{
    let c_lo = *c_len.lo();
    let c_hi = *c_len.hi();
    let b_lo = *b_len.lo();
    let b_hi = *b_len.hi();
    (c_hi <= usize::MAX / 4 && c_hi * 4 < b_lo) || b_hi < c_lo
}

/// Outcome of trying to fuse two single non-`Empty`, non-`Intersection` schemas
/// at the specification level.
pub enum SpecSchemaFuseOutcome {
    /// Schemas are incompatible and remain separate conjunction branches.
    Incompatible,
    /// Schemas are disjoint (`∅`).
    Disjoint,
    /// Schemas fused into one canonical `SpecSchema`.
    Fused(SpecSchema),
}

/// Specification of [`fuse_two_schemas`], mutually recursive with
/// [`spec_intersect_pair`] over `depth_bound`.
pub open spec fn spec_fuse_two_schemas(
    a: SpecSchema,
    b: SpecSchema,
    depth_bound: nat,
) -> SpecSchemaFuseOutcome
    decreases depth_bound, 0nat, 0nat, 0nat,
{
    match (a, b) {
        (
            SpecSchema::Interval(SpecScalarInterval::Int(i1)),
            SpecSchema::Interval(SpecScalarInterval::Int(i2)),
        ) => match spec_int_interval_intersect(i1, i2) {
            Some(iv) => {
                SpecSchemaFuseOutcome::Fused(SpecSchema::Interval(SpecScalarInterval::Int(iv)))
            },
            None => SpecSchemaFuseOutcome::Disjoint,
        },
        (
            SpecSchema::Interval(SpecScalarInterval::Float(f1)),
            SpecSchema::Interval(SpecScalarInterval::Float(f2)),
        ) => match spec_float_interval_intersect(f1, f2) {
            Some(iv) => {
                SpecSchemaFuseOutcome::Fused(SpecSchema::Interval(SpecScalarInterval::Float(iv)))
            },
            None => SpecSchemaFuseOutcome::Disjoint,
        },
        (
            SpecSchema::Interval(SpecScalarInterval::Decimal(d1)),
            SpecSchema::Interval(SpecScalarInterval::Decimal(d2)),
        ) => match spec_decimal_interval_intersect(d1, d2) {
            Some(iv) => {
                SpecSchemaFuseOutcome::Fused(SpecSchema::Interval(SpecScalarInterval::Decimal(iv)))
            },
            None => SpecSchemaFuseOutcome::Disjoint,
        },
        (SpecSchema::Enumerated(l1), SpecSchema::Enumerated(l2)) => {
            match spec_labelset_intersect(l1, l2) {
                Some(ls) => SpecSchemaFuseOutcome::Fused(SpecSchema::Enumerated(ls)),
                None => SpecSchemaFuseOutcome::Disjoint,
            }
        },
        (
            SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
            SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
        ) if u1 == u2 && 0 <= l1.0 <= l1.1 && 0 <= l2.0 <= l2.1 && spec_canonical_ranges(a1)
            && spec_canonical_ranges(a2) && (match f1 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) && (match f2 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) => {
            let fused = spec_fuse_str_schemas(l1, u1, a1, f1, l2, a2, f2);
            if fused == SpecSchema::Empty {
                SpecSchemaFuseOutcome::Disjoint
            } else {
                SpecSchemaFuseOutcome::Fused(fused)
            }
        },
        (
            SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
            SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
        ) if u1 != u2 && 0 <= l1.0 <= l1.1 && 0 <= l2.0 <= l2.1 && spec_canonical_ranges(a1)
            && spec_canonical_ranges(a2) && (match f1 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) && (match f2 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) => {
            let empty_str = SpecSchema::Str {
                len: (0, 0),
                unit: LenUnit::Chars,
                alphabet: seq![('\0', '\u{10FFFF}')],
                first: None,
            };
            let (c_len, b_len) = if u1 == LenUnit::Chars {
                (l1, l2)
            } else {
                (l2, l1)
            };
            if l1.1 == 0 || l2.1 == 0 {
                if l1.0 == 0 && l2.0 == 0 {
                    SpecSchemaFuseOutcome::Fused(empty_str)
                } else {
                    SpecSchemaFuseOutcome::Disjoint
                }
            } else if spec_cross_unit_str_disjoint(c_len, b_len) {
                SpecSchemaFuseOutcome::Disjoint
            } else {
                match spec_charset_intersect(a1, a2) {
                    None => if l1.0 == 0 && l2.0 == 0 {
                        SpecSchemaFuseOutcome::Fused(empty_str)
                    } else {
                        SpecSchemaFuseOutcome::Disjoint
                    },
                    Some(alpha) => if spec_charset_is_ascii(alpha) {
                        let fused = spec_fuse_str_schemas(l1, LenUnit::Chars, a1, f1, l2, a2, f2);
                        if fused == SpecSchema::Empty {
                            SpecSchemaFuseOutcome::Disjoint
                        } else {
                            SpecSchemaFuseOutcome::Fused(fused)
                        }
                    } else {
                        SpecSchemaFuseOutcome::Incompatible
                    },
                }
            }
        },
        (
            SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
            SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
        ) if 0 <= l1.0 <= l1.1 && 0 <= l2.0 <= l2.1 => match LenBound::spec_intersect(l1, l2) {
            None => SpecSchemaFuseOutcome::Disjoint,
            Some(len) => {
                let sorted = s1 || s2;
                let unique = u1 || u2;
                match (e1, e2) {
                    (None, None) => {
                        SpecSchemaFuseOutcome::Fused(spec_collection(len, None, sorted, unique))
                    },
                    (Some(el), None) | (None, Some(el)) => {
                        let fused = spec_collection(len, Some(el), sorted, unique);
                        if fused == SpecSchema::Empty {
                            SpecSchemaFuseOutcome::Disjoint
                        } else {
                            SpecSchemaFuseOutcome::Fused(fused)
                        }
                    },
                    (Some(el1), Some(el2)) => {
                        let d1 = spec_collection_depth(*el1);
                        let d2 = spec_collection_depth(*el2);
                        let el_bound = if d1 >= d2 {
                            d1
                        } else {
                            d2
                        };
                        if el_bound < depth_bound {
                            let fused_el = spec_intersect_pair(*el1, *el2, el_bound);
                            let fused = spec_collection(
                                len,
                                Some(Box::new(fused_el)),
                                sorted,
                                unique,
                            );
                            if fused == SpecSchema::Empty {
                                SpecSchemaFuseOutcome::Disjoint
                            } else {
                                SpecSchemaFuseOutcome::Fused(fused)
                            }
                        } else {
                            SpecSchemaFuseOutcome::Incompatible
                        }
                    },
                }
            },
        },
        _ => match (spec_schema_domain_id(a), spec_schema_domain_id(b)) {
            (Some(d1), Some(d2)) if d1 != d2 => SpecSchemaFuseOutcome::Disjoint,
            _ => SpecSchemaFuseOutcome::Incompatible,
        },
    }
}

/// Specification of scanning `acc[j..]` in [`intersect_push_atomic_exec`].
///
/// When `acc[j]` fuses with `item` into `fused`, `acc[j]` is removed and
/// `fused` is re-scanned against `after_rem` from index `0` so cascading
/// collapses (such as a `Str` narrowing to `0..=0` and then collapsing a
/// peer `Str` in the opposite `LenUnit`) reach full pairwise-incompatible
/// normal form.
pub open spec fn spec_intersect_push_atomic_scan(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    j: int,
    depth_bound: nat,
) -> Option<Seq<SpecSchema>>
    decreases
            depth_bound,
            1nat,
            acc.len(),
            (if 0 <= j <= acc.len() {
                (acc.len() - j) as nat
            } else {
                0nat
            }),
{
    if j < 0 || j >= acc.len() {
        Some(spec_insert_schema_sorted(acc, item))
    } else {
        match spec_fuse_two_schemas(acc[j], item, depth_bound) {
            SpecSchemaFuseOutcome::Incompatible => {
                spec_intersect_push_atomic_scan(acc, item, j + 1, depth_bound)
            },
            SpecSchemaFuseOutcome::Disjoint => None,
            SpecSchemaFuseOutcome::Fused(fused) => {
                let after_rem = acc.subrange(0, j) + acc.subrange(j + 1, acc.len() as int);
                spec_intersect_push_atomic_scan(after_rem, fused, 0, depth_bound)
            },
        }
    }
}

/// Specification of [`intersect_push_exec`].
pub open spec fn spec_intersect_push(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    depth_bound: nat,
) -> Option<Seq<SpecSchema>>
    decreases depth_bound, 2nat, spec_schema_size(item), 0nat,
{
    match item {
        SpecSchema::Empty => None,
        SpecSchema::Intersection(xs) if xs.len() >= 1 => { spec_intersect_fold(acc, xs, depth_bound)
        },
        _ => spec_intersect_push_atomic_scan(acc, item, 0, depth_bound),
    }
}

/// Specification of folding intersection children in [`intersect_push_exec`].
pub open spec fn spec_intersect_fold(
    acc: Seq<SpecSchema>,
    items: Seq<SpecSchema>,
    depth_bound: nat,
) -> Option<Seq<SpecSchema>>
    decreases depth_bound, 2nat, spec_seq_schema_size(items), 1nat,
{
    if items.len() == 0 {
        Some(acc)
    } else {
        match spec_intersect_push(acc, items[0], depth_bound) {
            Some(mid) => spec_intersect_fold(mid, items.skip(1), depth_bound),
            None => None,
        }
    }
}

/// Specification of [`intersect_pair_exec`].
pub open spec fn spec_intersect_pair(a: SpecSchema, b: SpecSchema, depth_bound: nat) -> SpecSchema
    decreases depth_bound, 3nat, 0nat, 0nat,
{
    match spec_intersect_push(Seq::empty(), a, depth_bound) {
        None => SpecSchema::Empty,
        Some(after_a) => match spec_intersect_push(after_a, b, depth_bound) {
            None => SpecSchema::Empty,
            Some(acc) => spec_wrap_branches(BranchKind::Intersection, acc),
        },
    }
}

/// Canonical binary intersection specification (`VS-SELF-02`, `ARC-L2-02`).
pub open spec fn spec_schema_intersect(a: SpecSchema, b: SpecSchema) -> SpecSchema {
    let da = spec_collection_depth(a);
    let db = spec_collection_depth(b);
    let bound = if da >= db {
        da
    } else {
        db
    };
    spec_intersect_pair(a, b, bound)
}

/// Canonical non-empty n-ary intersection specification (`VS-SELF-02`, `ARC-L2-02`).
pub open spec fn spec_schema_intersect_nonempty(
    first: SpecSchema,
    rest: Seq<SpecSchema>,
) -> SpecSchema
    decreases rest.len(),
{
    if rest.len() == 0 {
        first
    } else {
        spec_schema_intersect_nonempty(spec_schema_intersect(first, rest[0]), rest.skip(1))
    }
}

/// Canonical fallible n-ary intersection specification (`VS-SELF-02`, `ARC-L2-02`).
pub open spec fn spec_schema_intersect_many(members: Seq<SpecSchema>) -> Option<SpecSchema> {
    if members.len() == 0 {
        None
    } else {
        Some(spec_schema_intersect_nonempty(members[0], members.skip(1)))
    }
}

/// Unconditional membership preservation for `spec_insert_schema_sorted`.
proof fn lemma_spec_insert_schema_sorted_contains(acc: Seq<SpecSchema>, item: SpecSchema)
    ensures
        ({
            let out = spec_insert_schema_sorted(acc, item);
            &&& out.len() >= 1
            &&& forall|x: SpecSchema|
                spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                    acc,
                    x,
                ))
        }),
    decreases acc.len(),
{
    let out = spec_insert_schema_sorted(acc, item);
    if acc.len() == 0 {
        assert(out == seq![item]);
        assert(out[0] == item);
    } else if spec_schema_lt(item, acc[0]) {
        assert(out == seq![item] + acc);
        assert forall|x: SpecSchema|
            spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                acc,
                x,
            )) by {
            if spec_schema_seq_contains(out, x) {
                let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == x;
                if i > 0 {
                    assert(acc[i - 1] == x);
                }
            }
            if x == item {
                assert(out[0] == x);
            } else if spec_schema_seq_contains(acc, x) {
                let i = choose|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]) == x;
                assert(out[i + 1] == x);
            }
        };
    } else if item == acc[0] {
        assert(out == acc);
        assert(acc[0] == item);
    } else {
        let tail = acc.skip(1);
        lemma_spec_insert_schema_sorted_contains(tail, item);
        let tail_out = spec_insert_schema_sorted(tail, item);
        assert(out == seq![acc[0]] + tail_out);
        assert forall|x: SpecSchema|
            spec_schema_seq_contains(out, x) <==> (x == item || spec_schema_seq_contains(
                acc,
                x,
            )) by {
            if spec_schema_seq_contains(out, x) {
                let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == x;
                if i == 0 {
                    assert(acc[0] == x);
                } else {
                    assert(tail_out[i - 1] == x);
                    assert(spec_schema_seq_contains(tail_out, x));
                    if x != item {
                        let j = choose|j: int| 0 <= j < tail.len() && (#[trigger] tail[j]) == x;
                        assert(acc[j + 1] == x);
                    }
                }
            }
            if x == item {
                assert(spec_schema_seq_contains(tail_out, x));
                let i = choose|i: int| 0 <= i < tail_out.len() && (#[trigger] tail_out[i]) == x;
                assert(out[i + 1] == x);
            } else if spec_schema_seq_contains(acc, x) {
                let i = choose|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]) == x;
                if i == 0 {
                    assert(out[0] == x);
                } else {
                    assert(tail[i - 1] == x);
                    assert(spec_schema_seq_contains(tail, x));
                    assert(spec_schema_seq_contains(tail_out, x));
                    let j = choose|j: int| 0 <= j < tail_out.len() && (#[trigger] tail_out[j]) == x;
                    assert(out[j + 1] == x);
                }
            }
        };
    }
}

proof fn lemma_spec_fuse_str_schemas_denotes(
    l1: (int, int),
    u: LenUnit,
    a1: Seq<(char, char)>,
    f1: Option<Seq<(char, char)>>,
    l2: (int, int),
    a2: Seq<(char, char)>,
    f2: Option<Seq<(char, char)>>,
    v: SpecSchemaValue,
)
    requires
        0 <= l1.0 <= l1.1,
        0 <= l2.0 <= l2.1,
        spec_canonical_ranges(a1),
        spec_canonical_ranges(a2),
        match f1 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        },
        match f2 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        },
    ensures
        spec_fuse_str_schemas(l1, u, a1, f1, l2, a2, f2).denotes(v) <==> (SpecSchema::Str {
            len: l1,
            unit: u,
            alphabet: a1,
            first: f1,
        }.denotes(v) && SpecSchema::Str { len: l2, unit: u, alphabet: a2, first: f2 }.denotes(v)),
{
    let sa = SpecSchema::Str { len: l1, unit: u, alphabet: a1, first: f1 };
    let sb = SpecSchema::Str { len: l2, unit: u, alphabet: a2, first: f2 };
    reveal(spec_fuse_str_schemas);
    let out = spec_fuse_str_schemas(l1, u, a1, f1, l2, a2, f2);
    if let SpecSchemaValue::Str(chars) = v {
        if chars.len() == 0 {
            assert(encode_utf8(chars).len() == 0);
        } else {
            crate::primitive::string::lemma_char_len_le_utf8_len(chars);
        }
        if let Some(len) = LenBound::spec_intersect(l1, l2) {
            lemma_spec_ranges_intersect_raw_props(a1, a2);
            let a_rs = spec_ranges_intersect_raw(a1, a2);
            if a_rs.len() == 0 {
                if chars.len() > 0 {
                    let c0 = chars[0];
                    assert(!spec_ranges_contains(a_rs, c0));
                    assert(!(spec_ranges_contains(a1, c0) && spec_ranges_contains(a2, c0)));
                }
            } else {
                let alpha = a_rs;
                assert(spec_canonical_ranges(alpha));
                assert forall|i: int| 0 <= i < chars.len() implies (spec_ranges_contains(
                    alpha,
                    #[trigger] chars[i],
                ) <==> (spec_ranges_contains(a1, chars[i]) && spec_ranges_contains(
                    a2,
                    chars[i],
                ))) by {};
                match (f1, f2) {
                    (None, None) => {
                        lemma_spec_string_denotes(len, u, alpha, None, v);
                    },
                    (Some(cs), None) | (None, Some(cs)) => {
                        lemma_spec_string_denotes(len, u, alpha, Some(cs), v);
                    },
                    (Some(c1), Some(c2)) => {
                        lemma_spec_ranges_intersect_raw_props(c1, c2);
                        let c12 = spec_ranges_intersect_raw(c1, c2);
                        if c12.len() == 0 {
                            if chars.len() > 0 {
                                let c0 = chars[0];
                                assert(!spec_ranges_contains(c12, c0));
                                assert(!(spec_ranges_contains(c1, c0) && spec_ranges_contains(
                                    c2,
                                    c0,
                                )));
                            }
                        } else {
                            lemma_spec_string_denotes(len, u, alpha, Some(c12), v);
                        }
                    },
                }
            }
        }
    }
    assert(out.denotes(v) <==> (sa.denotes(v) && sb.denotes(v)));
}

proof fn lemma_spec_labelset_intersect_seq_contains(
    a: Seq<Seq<char>>,
    b: Seq<Seq<char>>,
    s: Seq<char>,
)
    ensures
        spec_labels_contains(spec_labelset_intersect_seq(a, b), s) <==> (spec_labels_contains(a, s)
            && spec_labels_contains(b, s)),
    decreases a.len(),
{
    if a.len() > 0 {
        let tail = a.skip(1);
        lemma_spec_labelset_intersect_seq_contains(tail, b, s);
        let rest = spec_labelset_intersect_seq(tail, b);
        let out = spec_labelset_intersect_seq(a, b);
        if spec_labels_contains(out, s) {
            let idx = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]) == s;
            if spec_labels_contains(b, a[0]) {
                if idx == 0 {
                    assert(a[0] == s);
                } else {
                    assert(rest[idx - 1] == s);
                    let j = choose|j: int| 0 <= j < tail.len() && (#[trigger] tail[j]) == s;
                    assert(a[j + 1] == s);
                }
            } else {
                assert(rest[idx] == s);
                let j = choose|j: int| 0 <= j < tail.len() && (#[trigger] tail[j]) == s;
                assert(a[j + 1] == s);
            }
        }
        if spec_labels_contains(a, s) && spec_labels_contains(b, s) {
            let idx = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) == s;
            if idx == 0 {
                assert(s == a[0]);
                assert(out[0] == s);
            } else {
                assert(tail[idx - 1] == s);
                assert(spec_labels_contains(rest, s));
                let j = choose|j: int| 0 <= j < rest.len() && (#[trigger] rest[j]) == s;
                if spec_labels_contains(b, a[0]) {
                    assert(out[j + 1] == s);
                } else {
                    assert(out[j] == s);
                }
            }
        }
    }
}

proof fn lemma_spec_fuse_two_schemas_denotes(
    a: SpecSchema,
    b: SpecSchema,
    depth_bound: nat,
    v: SpecSchemaValue,
)
    ensures
        match spec_fuse_two_schemas(a, b, depth_bound) {
            SpecSchemaFuseOutcome::Incompatible => true,
            SpecSchemaFuseOutcome::Disjoint => !(a.denotes(v) && b.denotes(v)),
            SpecSchemaFuseOutcome::Fused(s) => s.denotes(v) <==> (a.denotes(v) && b.denotes(v)),
        },
    decreases depth_bound, 0nat, 0nat, 0nat,
{
    match (a, b) {
        (
            SpecSchema::Interval(SpecScalarInterval::Int(_)),
            SpecSchema::Interval(SpecScalarInterval::Int(_)),
        ) => {},
        (
            SpecSchema::Interval(SpecScalarInterval::Float(_)),
            SpecSchema::Interval(SpecScalarInterval::Float(_)),
        ) => {},
        (
            SpecSchema::Interval(SpecScalarInterval::Decimal(d1)),
            SpecSchema::Interval(SpecScalarInterval::Decimal(d2)),
        ) => {
            lemma_spec_decimal_interval_intersect_denotes(d1, d2, v);
        },
        (SpecSchema::Enumerated(l1), SpecSchema::Enumerated(l2)) => {
            if let SpecSchemaValue::Str(chars) = v {
                lemma_spec_labelset_intersect_seq_contains(l1, l2, chars);
            }
        },
        (
            SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
            SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
        ) if u1 == u2 && 0 <= l1.0 <= l1.1 && 0 <= l2.0 <= l2.1 && spec_canonical_ranges(a1)
            && spec_canonical_ranges(a2) && (match f1 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) && (match f2 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) => {
            lemma_spec_fuse_str_schemas_denotes(l1, u1, a1, f1, l2, a2, f2, v);
        },
        (
            SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
            SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
        ) if u1 != u2 && 0 <= l1.0 <= l1.1 && 0 <= l2.0 <= l2.1 && spec_canonical_ranges(a1)
            && spec_canonical_ranges(a2) && (match f1 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) && (match f2 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        }) => {
            let (c_len, b_len) = if u1 == LenUnit::Chars {
                (l1, l2)
            } else {
                (l2, l1)
            };
            if l1.1 == 0 || l2.1 == 0 {
                if let SpecSchemaValue::Str(chars) = v {
                    if chars.len() == 0 {
                        assert(encode_utf8(chars).len() == 0);
                    } else {
                        crate::primitive::string::lemma_char_len_le_utf8_len(chars);
                    }
                }
            } else if spec_cross_unit_str_disjoint(c_len, b_len) {
                if let SpecSchemaValue::Str(chars) = v {
                    crate::primitive::string::lemma_char_len_le_utf8_len(chars);
                    lemma_utf8_len_le_4_char_len(chars);
                }
            } else {
                lemma_spec_ranges_intersect_raw_props(a1, a2);
                match spec_charset_intersect(a1, a2) {
                    None => {
                        if let SpecSchemaValue::Str(chars) = v {
                            if chars.len() == 0 {
                                assert(encode_utf8(chars).len() == 0);
                            } else if a.denotes(v) && b.denotes(v) {
                                let c0 = chars[0];
                                assert(spec_ranges_contains(a1, c0));
                                assert(spec_ranges_contains(a2, c0));
                                assert(spec_ranges_contains(spec_ranges_intersect_raw(a1, a2), c0));
                            }
                        }
                    },
                    Some(alpha) => {
                        if spec_charset_is_ascii(alpha) {
                            lemma_spec_fuse_str_schemas_denotes(
                                l1,
                                LenUnit::Chars,
                                a1,
                                f1,
                                l2,
                                a2,
                                f2,
                                v,
                            );
                            if let SpecSchemaValue::Str(chars) = v {
                                if (forall|i: int|
                                    0 <= i < chars.len() ==> spec_ranges_contains(
                                        a1,
                                        #[trigger] chars[i],
                                    )) && (forall|i: int|
                                    0 <= i < chars.len() ==> spec_ranges_contains(
                                        a2,
                                        #[trigger] chars[i],
                                    )) {
                                    assert forall|i: int| 0 <= i < chars.len() implies (
                                    #[trigger] chars[i]) <= '\u{7F}' by {
                                        assert(spec_ranges_contains(a1, chars[i]));
                                        assert(spec_ranges_contains(a2, chars[i]));
                                        assert(spec_ranges_contains(alpha, chars[i]));
                                        lemma_charset_is_ascii_contains(alpha, chars[i]);
                                    };
                                    lemma_ascii_utf8_len_eq_char_len(chars);
                                }
                            }
                        }
                    },
                }
            }
        },
        (
            SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
            SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
        ) if 0 <= l1.0 <= l1.1 && 0 <= l2.0 <= l2.1 => {
            if let Some(len) = LenBound::spec_intersect(l1, l2) {
                let sorted = s1 || s2;
                let unique = u1 || u2;
                match (e1, e2) {
                    (None, None) => {
                        lemma_spec_collection_denotes(len, None, sorted, unique, v);
                    },
                    (Some(el), None) | (None, Some(el)) => {
                        lemma_spec_collection_denotes(len, Some(el), sorted, unique, v);
                    },
                    (Some(el1), Some(el2)) => {
                        let d1 = spec_collection_depth(*el1);
                        let d2 = spec_collection_depth(*el2);
                        let el_bound = if d1 >= d2 {
                            d1
                        } else {
                            d2
                        };
                        if el_bound < depth_bound {
                            let fused_el = spec_intersect_pair(*el1, *el2, el_bound);
                            lemma_spec_collection_denotes(
                                len,
                                Some(Box::new(fused_el)),
                                sorted,
                                unique,
                                v,
                            );
                            if let SpecSchemaValue::Collection(items) = v {
                                assert forall|i: int| 0 <= i < items.len() implies (
                                fused_el.denotes(#[trigger] items[i]) <==> (el1.denotes(items[i])
                                    && el2.denotes(items[i]))) by {
                                    lemma_spec_intersect_pair_denotes(
                                        *el1,
                                        *el2,
                                        el_bound,
                                        items[i],
                                    );
                                };
                            }
                        }
                    },
                }
            }
        },
        _ => {
            if a.denotes(v) && b.denotes(v) {
                lemma_schema_domain_sound(a, v);
                lemma_schema_domain_sound(b, v);
            }
        },
    }
}

proof fn lemma_spec_intersect_push_atomic_scan_denotes(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    j: int,
    depth_bound: nat,
    v: SpecSchemaValue,
)
    requires
        0 <= j <= acc.len(),
    ensures
        match spec_intersect_push_atomic_scan(acc, item, j, depth_bound) {
            None => !(item.denotes(v) && spec_seq_all_denotes(acc, v)),
            Some(out) => out.len() >= 1 && (spec_seq_all_denotes(out, v) <==> (item.denotes(v)
                && spec_seq_all_denotes(acc, v))),
        },
    decreases depth_bound, 1nat, acc.len(), (acc.len() - j) as nat,
{
    if j >= acc.len() {
        lemma_spec_insert_schema_sorted_contains(acc, item);
        let out = spec_insert_schema_sorted(acc, item);
        if spec_seq_all_denotes(out, v) {
            assert(spec_schema_seq_contains(out, item));
            let pi = choose|p: int| 0 <= p < out.len() && (#[trigger] out[p]) == item;
            assert(out[pi].denotes(v));
            assert forall|k: int| 0 <= k < acc.len() implies (#[trigger] acc[k]).denotes(v) by {
                assert(spec_schema_seq_contains(acc, acc[k]));
                assert(spec_schema_seq_contains(out, acc[k]));
                let p = choose|p: int| 0 <= p < out.len() && (#[trigger] out[p]) == acc[k];
                assert(out[p].denotes(v));
            };
        }
        if item.denotes(v) && spec_seq_all_denotes(acc, v) {
            assert forall|k: int| 0 <= k < out.len() implies (#[trigger] out[k]).denotes(v) by {
                let x = out[k];
                assert(spec_schema_seq_contains(out, x));
                if x != item {
                    let q = choose|q: int| 0 <= q < acc.len() && (#[trigger] acc[q]) == x;
                    assert(acc[q].denotes(v));
                }
            };
        }
    } else {
        lemma_spec_fuse_two_schemas_denotes(acc[j], item, depth_bound, v);
        match spec_fuse_two_schemas(acc[j], item, depth_bound) {
            SpecSchemaFuseOutcome::Incompatible => {
                lemma_spec_intersect_push_atomic_scan_denotes(acc, item, j + 1, depth_bound, v);
            },
            SpecSchemaFuseOutcome::Disjoint => {
                if spec_seq_all_denotes(acc, v) {
                    assert(acc[j].denotes(v));
                }
            },
            SpecSchemaFuseOutcome::Fused(fused) => {
                let after_rem = acc.subrange(0, j) + acc.subrange(j + 1, acc.len() as int);
                assert(after_rem.len() == acc.len() - 1);
                assert((fused.denotes(v) && spec_seq_all_denotes(after_rem, v)) <==> (item.denotes(
                    v,
                ) && spec_seq_all_denotes(acc, v))) by {
                    if fused.denotes(v) && spec_seq_all_denotes(after_rem, v) {
                        assert(acc[j].denotes(v) && item.denotes(v));
                        assert forall|k: int| 0 <= k < acc.len() implies (
                        #[trigger] acc[k]).denotes(v) by {
                            if k < j {
                                assert(after_rem[k] == acc[k]);
                            } else if k > j {
                                assert(after_rem[k - 1] == acc[k]);
                            }
                        };
                    }
                    if item.denotes(v) && spec_seq_all_denotes(acc, v) {
                        assert(acc[j].denotes(v));
                        assert(fused.denotes(v));
                        assert forall|q: int| 0 <= q < after_rem.len() implies (
                        #[trigger] after_rem[q]).denotes(v) by {
                            if q < j {
                                assert(after_rem[q] == acc[q]);
                            } else {
                                assert(after_rem[q] == acc[q + 1]);
                            }
                        };
                    }
                };
                lemma_spec_intersect_push_atomic_scan_denotes(after_rem, fused, 0, depth_bound, v);
            },
        }
    }
}

proof fn lemma_spec_intersect_push_denotes(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    depth_bound: nat,
    v: SpecSchemaValue,
)
    ensures
        match spec_intersect_push(acc, item, depth_bound) {
            None => !(item.denotes(v) && spec_seq_all_denotes(acc, v)),
            Some(out) => out.len() >= 1 && (spec_seq_all_denotes(out, v) <==> (item.denotes(v)
                && spec_seq_all_denotes(acc, v))),
        },
    decreases depth_bound, 2nat, spec_schema_size(item), 0nat,
{
    match item {
        SpecSchema::Empty => {},
        SpecSchema::Intersection(xs) if xs.len() >= 1 => {
            lemma_spec_intersect_fold_denotes(acc, xs, depth_bound, v);
            lemma_intersection_denotes_eq(xs, v);
        },
        _ => {
            lemma_spec_intersect_push_atomic_scan_denotes(acc, item, 0, depth_bound, v);
        },
    }
}

proof fn lemma_spec_intersect_fold_denotes(
    acc: Seq<SpecSchema>,
    items: Seq<SpecSchema>,
    depth_bound: nat,
    v: SpecSchemaValue,
)
    ensures
        match spec_intersect_fold(acc, items, depth_bound) {
            None => !(spec_seq_all_denotes(items, v) && spec_seq_all_denotes(acc, v)),
            Some(out) => (items.len() >= 1 ==> out.len() >= 1) && (spec_seq_all_denotes(out, v)
                <==> (spec_seq_all_denotes(items, v) && spec_seq_all_denotes(acc, v))),
        },
    decreases depth_bound, 2nat, spec_seq_schema_size(items), 1nat,
{
    if items.len() > 0 {
        lemma_spec_intersect_push_denotes(acc, items[0], depth_bound, v);
        let tail = items.skip(1);
        match spec_intersect_push(acc, items[0], depth_bound) {
            None => {
                if spec_seq_all_denotes(items, v) {
                    assert(items[0].denotes(v));
                }
            },
            Some(mid) => {
                lemma_spec_intersect_fold_denotes(mid, tail, depth_bound, v);
                assert(spec_seq_all_denotes(items, v) <==> (items[0].denotes(v)
                    && spec_seq_all_denotes(tail, v))) by {
                    if spec_seq_all_denotes(items, v) {
                        assert(items[0].denotes(v));
                        assert forall|k: int| 0 <= k < tail.len() implies (
                        #[trigger] tail[k]).denotes(v) by {
                            assert(tail[k] == items[k + 1]);
                        };
                    }
                    if items[0].denotes(v) && spec_seq_all_denotes(tail, v) {
                        assert forall|k: int| 0 <= k < items.len() implies (
                        #[trigger] items[k]).denotes(v) by {
                            if k > 0 {
                                assert(tail[k - 1] == items[k]);
                            }
                        };
                    }
                };
            },
        }
    }
}

proof fn lemma_spec_intersect_pair_denotes(
    a: SpecSchema,
    b: SpecSchema,
    depth_bound: nat,
    v: SpecSchemaValue,
)
    ensures
        spec_intersect_pair(a, b, depth_bound).denotes(v) <==> (a.denotes(v) && b.denotes(v)),
    decreases depth_bound, 3nat, 0nat, 0nat,
{
    lemma_spec_intersect_push_denotes(Seq::empty(), a, depth_bound, v);
    assert(spec_seq_all_denotes(Seq::empty(), v));
    if let Some(after_a) = spec_intersect_push(Seq::empty(), a, depth_bound) {
        lemma_spec_intersect_push_denotes(after_a, b, depth_bound, v);
        if let Some(acc) = spec_intersect_push(after_a, b, depth_bound) {
            assert(acc.len() >= 1);
            if acc.len() == 1 {
                if acc[0].denotes(v) {
                    assert forall|k: int| 0 <= k < acc.len() implies (#[trigger] acc[k]).denotes(
                        v,
                    ) by {
                        assert(k == 0);
                    };
                }
            } else {
                lemma_intersection_denotes_eq(acc, v);
            }
        }
    }
}

/// Unconditional denotational exactness of [`spec_schema_intersect`]
/// (`VS-SELF-02`, `VS-SCH-01`, `ARC-L2-02`).
pub proof fn lemma_spec_schema_intersect_denotes(a: SpecSchema, b: SpecSchema, v: SpecSchemaValue)
    ensures
        spec_schema_intersect(a, b).denotes(v) <==> (a.denotes(v) && b.denotes(v)),
{
    let da = spec_collection_depth(a);
    let db = spec_collection_depth(b);
    let bound = if da >= db {
        da
    } else {
        db
    };
    lemma_spec_intersect_pair_denotes(a, b, bound, v);
}

/// Unconditional denotational exactness of [`spec_schema_intersect_nonempty`].
pub proof fn lemma_spec_schema_intersect_nonempty_denotes(
    first: SpecSchema,
    rest: Seq<SpecSchema>,
    v: SpecSchemaValue,
)
    ensures
        spec_schema_intersect_nonempty(first, rest).denotes(v) <==> (first.denotes(v) && forall|
            i: int,
        |
            0 <= i < rest.len() ==> (#[trigger] rest[i]).denotes(v)),
    decreases rest.len(),
{
    if rest.len() > 0 {
        let next = spec_schema_intersect(first, rest[0]);
        lemma_spec_schema_intersect_denotes(first, rest[0], v);
        let tail = rest.skip(1);
        lemma_spec_schema_intersect_nonempty_denotes(next, tail, v);
        if rest[0].denotes(v) && forall|i: int|
            0 <= i < tail.len() ==> (#[trigger] tail[i]).denotes(v) {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).denotes(v) by {
                if i > 0 {
                    assert(tail[i - 1] == rest[i]);
                }
            };
        }
        if forall|i: int| 0 <= i < rest.len() ==> (#[trigger] rest[i]).denotes(v) {
            assert(rest[0].denotes(v));
            assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).denotes(v) by {
                assert(tail[i] == rest[i + 1]);
            };
        }
    }
}

/// Outcome of trying to fuse two single non-`Empty`, non-`Intersection` schemas.
enum SchemaFuseOutcome {
    Incompatible,
    Disjoint,
    Fused(Schema),
}

impl SchemaFuseOutcome {
    spec fn spec_model(self) -> SpecSchemaFuseOutcome {
        match self {
            Self::Incompatible => SpecSchemaFuseOutcome::Incompatible,
            Self::Disjoint => SpecSchemaFuseOutcome::Disjoint,
            Self::Fused(s) => SpecSchemaFuseOutcome::Fused(s.model()),
        }
    }
}

#[expect(
    clippy::option_if_let_else,
    clippy::too_many_lines,
    clippy::unreachable,
    reason = "Verus Ghost(...) expands to unreachable!() under rustc and explicit match arms avoid closure specs"
)]
fn fuse_two_schemas(a: &Schema, b: &Schema, Ghost(depth_bound): Ghost<nat>) -> (res:
    SchemaFuseOutcome)
    requires
        spec_collection_depth(a.model()) <= depth_bound,
        spec_collection_depth(b.model()) <= depth_bound,
    ensures
        res.spec_model() == spec_fuse_two_schemas(a.model(), b.model(), depth_bound),
        match res {
            SchemaFuseOutcome::Incompatible | SchemaFuseOutcome::Disjoint => true,
            SchemaFuseOutcome::Fused(s) => spec_branch_child_allowed(
                BranchKind::Intersection,
                s.model(),
            ) && s.model().is_canonical() && spec_collection_depth(s.model()) <= depth_bound,
        },
    decreases depth_bound, 0nat,
{
    proof {
        reveal(SpecSchema::is_canonical);
    }
    match (&a.node, &b.node) {
        (
            SchemaNode::Interval(ScalarInterval::Int(i1)),
            SchemaNode::Interval(ScalarInterval::Int(i2)),
        ) => {
            proof {
                assert(a.model() == SpecSchema::Interval(SpecScalarInterval::Int(i1.model())));
                assert(b.model() == SpecSchema::Interval(SpecScalarInterval::Int(i2.model())));
            }
            match i1.intersect(i2) {
                Some(iv) => {
                    let out = Schema::interval(ScalarInterval::Int(iv));
                    proof {
                        use_type_invariant(&out);
                        assert(out.model() == SpecSchema::Interval(
                            SpecScalarInterval::Int(iv.model()),
                        ));
                    }
                    SchemaFuseOutcome::Fused(out)
                },
                None => SchemaFuseOutcome::Disjoint,
            }
        },
        (
            SchemaNode::Interval(ScalarInterval::Float(f1)),
            SchemaNode::Interval(ScalarInterval::Float(f2)),
        ) => {
            proof {
                assert(a.model() == SpecSchema::Interval(SpecScalarInterval::Float(f1.model())));
                assert(b.model() == SpecSchema::Interval(SpecScalarInterval::Float(f2.model())));
            }
            match f1.intersect(f2) {
                Some(iv) => {
                    let out = Schema::interval(ScalarInterval::Float(iv));
                    proof {
                        use_type_invariant(&out);
                        assert(out.model() == SpecSchema::Interval(
                            SpecScalarInterval::Float(iv.model()),
                        ));
                    }
                    SchemaFuseOutcome::Fused(out)
                },
                None => SchemaFuseOutcome::Disjoint,
            }
        },
        (
            SchemaNode::Interval(ScalarInterval::Decimal(d1)),
            SchemaNode::Interval(ScalarInterval::Decimal(d2)),
        ) => {
            proof {
                assert(a.model() == SpecSchema::Interval(SpecScalarInterval::Decimal(d1.model())));
                assert(b.model() == SpecSchema::Interval(SpecScalarInterval::Decimal(d2.model())));
            }
            match d1.intersect(d2) {
                Some(iv) => {
                    let out = Schema::interval(ScalarInterval::Decimal(iv));
                    proof {
                        use_type_invariant(&out);
                        assert(out.model() == SpecSchema::Interval(
                            SpecScalarInterval::Decimal(iv.model()),
                        ));
                    }
                    SchemaFuseOutcome::Fused(out)
                },
                None => SchemaFuseOutcome::Disjoint,
            }
        },
        (SchemaNode::Enumerated(l1), SchemaNode::Enumerated(l2)) => {
            proof {
                assert(a.model() == SpecSchema::Enumerated(l1.model()));
                assert(b.model() == SpecSchema::Enumerated(l2.model()));
            }
            match l1.intersect(l2) {
                Some(ls) => {
                    let out = Schema::enumerated(ls);
                    proof {
                        use_type_invariant(&out);
                        assert(out.model() == SpecSchema::Enumerated(ls.model()));
                    }
                    SchemaFuseOutcome::Fused(out)
                },
                None => SchemaFuseOutcome::Disjoint,
            }
        },
        (
            SchemaNode::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
            SchemaNode::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
        ) => {
            proof {
                l1.lemma_wf();
                l2.lemma_wf();
                a1.lemma_wf();
                a2.lemma_wf();
                if let Some(c) = f1 {
                    c.lemma_wf();
                }
                if let Some(c) = f2 {
                    c.lemma_wf();
                }
                assert(a.model() == (SpecSchema::Str {
                    len: l1.model(),
                    unit: *u1,
                    alphabet: a1.model(),
                    first: f1.model(),
                }));
                assert(b.model() == (SpecSchema::Str {
                    len: l2.model(),
                    unit: *u2,
                    alphabet: a2.model(),
                    first: f2.model(),
                }));
            }
            if matches!(cmp_len_unit(*u1, *u2), Ordering::Equal) {
                let fused = fuse_str_schemas(*l1, *u1, a1, f1, *l2, a2, f2);
                if fused.is_empty() {
                    SchemaFuseOutcome::Disjoint
                } else {
                    proof {
                        use_type_invariant(&fused);
                    }
                    SchemaFuseOutcome::Fused(fused)
                }
            } else {
                let lo1 = *l1.lo();
                let hi1 = *l1.hi();
                let lo2 = *l2.lo();
                let hi2 = *l2.hi();
                let (c_len, b_len) = match *u1 {
                    LenUnit::Chars => (*l1, *l2),
                    LenUnit::Bytes => (*l2, *l1),
                };
                proof {
                    assert(l1.model() == (lo1 as int, hi1 as int));
                    assert(l2.model() == (lo2 as int, hi2 as int));
                }
                if hi1 == 0 || hi2 == 0 {
                    if lo1 == 0 && lo2 == 0 {
                        let out = Schema::string(
                            LenBound::exact(0),
                            LenUnit::Chars,
                            CharSet::full(),
                            None,
                        );
                        proof {
                            use_type_invariant(&out);
                        }
                        SchemaFuseOutcome::Fused(out)
                    } else {
                        SchemaFuseOutcome::Disjoint
                    }
                } else if cross_unit_str_disjoint(c_len, b_len) {
                    SchemaFuseOutcome::Disjoint
                } else {
                    let alpha_opt = a1.intersection(a2);
                    proof {
                        lemma_charset_intersect_eq(a1, a2, &alpha_opt);
                    }
                    match alpha_opt {
                        None => if lo1 == 0 && lo2 == 0 {
                            let out = Schema::string(
                                LenBound::exact(0),
                                LenUnit::Chars,
                                CharSet::full(),
                                None,
                            );
                            proof {
                                use_type_invariant(&out);
                            }
                            SchemaFuseOutcome::Fused(out)
                        } else {
                            SchemaFuseOutcome::Disjoint
                        },
                        Some(alpha) => if charset_is_ascii(&alpha) {
                            let fused = fuse_str_schemas(*l1, LenUnit::Chars, a1, f1, *l2, a2, f2);
                            if fused.is_empty() {
                                SchemaFuseOutcome::Disjoint
                            } else {
                                proof {
                                    use_type_invariant(&fused);
                                }
                                SchemaFuseOutcome::Fused(fused)
                            }
                        } else {
                            SchemaFuseOutcome::Incompatible
                        },
                    }
                }
            }
        },
        (
            SchemaNode::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
            SchemaNode::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
        ) => {
            proof {
                reveal(SpecSchema::is_canonical);
                use_type_invariant(a);
                use_type_invariant(b);
                l1.lemma_wf();
                l2.lemma_wf();
                assert(a.model() == (SpecSchema::Collection {
                    len: l1.model(),
                    element: spec_opt_box_schema_model(*e1),
                    sorted: *s1,
                    unique: *u1,
                }));
                assert(b.model() == (SpecSchema::Collection {
                    len: l2.model(),
                    element: spec_opt_box_schema_model(*e2),
                    sorted: *s2,
                    unique: *u2,
                }));
            }
            let Some(len) = l1.intersect(l2) else {
                return SchemaFuseOutcome::Disjoint;
            };
            let sorted = *s1 || *s2;
            let unique = *u1 || *u2;
            let merged_el = match (e1, e2) {
                (None, None) => None,
                (Some(el), None) => {
                    proof {
                        assert(spec_opt_box_schema_model(*e1) == Some(
                            Box::new((**el).spec_model()),
                        ));
                        assert(spec_collection_depth(a.model()) == 1 + spec_collection_depth(
                            (**el).model(),
                        ));
                    }
                    Some(clone_schema(el))
                },
                (None, Some(el)) => {
                    proof {
                        assert(spec_opt_box_schema_model(*e2) == Some(
                            Box::new((**el).spec_model()),
                        ));
                        assert(spec_collection_depth(b.model()) == 1 + spec_collection_depth(
                            (**el).model(),
                        ));
                    }
                    Some(clone_schema(el))
                },
                (Some(el1), Some(el2)) => {
                    let ghost d1 = spec_collection_depth((**el1).model());
                    let ghost d2 = spec_collection_depth((**el2).model());
                    let ghost el_bound = if d1 >= d2 {
                        d1
                    } else {
                        d2
                    };
                    proof {
                        assert(spec_opt_box_schema_model(*e1) == Some(
                            Box::new((**el1).spec_model()),
                        ));
                        assert(spec_opt_box_schema_model(*e2) == Some(
                            Box::new((**el2).spec_model()),
                        ));
                        assert(spec_collection_depth(a.model()) == 1 + d1);
                        assert(spec_collection_depth(b.model()) == 1 + d2);
                        assert(el_bound < depth_bound);
                    }
                    Some(intersect_pair_exec(clone_schema(el1), clone_schema(el2), Ghost(el_bound)))
                },
            };
            let ghost merged_el_m = match &merged_el {
                Some(el) => Some(Box::new(el.model())),
                None => None,
            };
            let out = Schema::collection(len, merged_el, sorted, unique);
            if out.is_empty() {
                SchemaFuseOutcome::Disjoint
            } else {
                proof {
                    use_type_invariant(&out);
                    len.lemma_wf();
                    match &merged_el_m {
                        Some(fe) => {
                            if len.model().1 == 0 || **fe == SpecSchema::Empty {
                                assert(spec_collection_depth(out.model()) == 0);
                            } else {
                                assert(spec_collection_depth(out.model()) == 1
                                    + spec_collection_depth(**fe));
                            }
                        },
                        None => {
                            assert(spec_collection_depth(out.model()) == 0);
                        },
                    }
                    assert(spec_collection_depth(out.model()) <= depth_bound);
                }
                SchemaFuseOutcome::Fused(out)
            }
        },
        _ => match (schema_domain(a), schema_domain(b)) {
            (Some(d1), Some(d2)) if carrier_domain_id(d1) != carrier_domain_id(d2) => {
                SchemaFuseOutcome::Disjoint
            },
            _ => SchemaFuseOutcome::Incompatible,
        },
    }
}

proof fn lemma_fuse_two_schemas_incompatible_iff(a: SpecSchema, b: SpecSchema, depth_bound: nat)
    requires
        a.is_canonical(),
        b.is_canonical(),
        spec_collection_depth(a) <= depth_bound,
        spec_collection_depth(b) <= depth_bound,
    ensures
        (spec_fuse_two_schemas(a, b, depth_bound) == SpecSchemaFuseOutcome::Incompatible)
            <==> spec_schemas_incompatible(a, b),
{
    reveal(SpecSchema::is_canonical);
    reveal(spec_schemas_incompatible);
    let da = spec_collection_depth(a);
    let db = spec_collection_depth(b);
    let bound = if da >= db {
        da
    } else {
        db
    };
    match (a, b) {
        (
            SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
            SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
        ) => {
            if let (Some(el1), Some(el2)) = (e1, e2) {
                let d1 = spec_collection_depth(*el1);
                let d2 = spec_collection_depth(*el2);
                let el_bound = if d1 >= d2 {
                    d1
                } else {
                    d2
                };
                assert(da == 1 + d1 && db == 1 + d2);
                assert(el_bound < bound && el_bound < depth_bound);
            }
        },
        _ => {},
    }
}

proof fn lemma_schemas_incompatible_sym(a: SpecSchema, b: SpecSchema)
    requires
        a.is_canonical(),
        b.is_canonical(),
    ensures
        spec_schemas_incompatible(a, b) <==> spec_schemas_incompatible(b, a),
{
    reveal(SpecSchema::is_canonical);
    reveal(spec_schemas_incompatible);
    match (a, b) {
        (
            SpecSchema::Str { len: _, unit: u1, alphabet: a1, first: _ },
            SpecSchema::Str { len: _, unit: u2, alphabet: a2, first: _ },
        ) => {
            if u1 != u2 {
                lemma_charset_intersect_comm(a1, a2);
            }
        },
        (
            SpecSchema::Collection { len: _, element: e1, sorted: _, unique: _ },
            SpecSchema::Collection { len: _, element: e2, sorted: _, unique: _ },
        ) => {
            if let (Some(el1), Some(el2)) = (e1, e2) {
                assert(spec_collection_depth(a) == 1 + spec_collection_depth(*el1));
                assert(spec_collection_depth(b) == 1 + spec_collection_depth(*el2));
            }
        },
        _ => {},
    }
}

/// Executable pairwise incompatibility decision procedure for canonical
/// intersection branches.
#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy rest_pattern_accessible_field"
)]
fn schemas_incompatible_exec(a: &Schema, b: &Schema) -> (incompatible: bool)
    ensures
        incompatible <==> spec_schemas_incompatible(a.model(), b.model()),
{
    proof {
        use_type_invariant(a);
        use_type_invariant(b);
        reveal(SpecSchema::is_canonical);
        reveal(spec_schemas_incompatible);
        if let (
            SpecSchema::Collection { element: Some(el1), .. },
            SpecSchema::Collection { element: Some(el2), .. },
        ) = (a.model(), b.model()) {
            assert(spec_collection_depth(a.model()) == 1 + spec_collection_depth(*el1));
            assert(spec_collection_depth(b.model()) == 1 + spec_collection_depth(*el2));
        }
    }
    match (&a.node, &b.node) {
        (SchemaNode::Interval(ScalarInterval::Int(_)), SchemaNode::Interval(ScalarInterval::Int(_)))
        | (
            SchemaNode::Interval(ScalarInterval::Float(_)),
            SchemaNode::Interval(ScalarInterval::Float(_)),
        )
        | (
            SchemaNode::Interval(ScalarInterval::Decimal(_)),
            SchemaNode::Interval(ScalarInterval::Decimal(_)),
        )
        | (SchemaNode::Enumerated(_), SchemaNode::Enumerated(_))
        | (
            SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ },
            SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ },
        ) => false,
        (
            SchemaNode::Str { len: l1, unit: u1, alphabet: a1, first: _ },
            SchemaNode::Str { len: l2, unit: u2, alphabet: a2, first: _ },
        ) => {
            if matches!(cmp_len_unit(*u1, *u2), Ordering::Equal) || *l1.hi() == 0 || *l2.hi() == 0 {
                false
            } else {
                let (c_len, b_len) = match *u1 {
                    LenUnit::Chars => (*l1, *l2),
                    LenUnit::Bytes => (*l2, *l1),
                };
                if cross_unit_str_disjoint(c_len, b_len) {
                    false
                } else {
                    let alpha_opt = a1.intersection(a2);
                    proof {
                        a1.lemma_wf();
                        a2.lemma_wf();
                        lemma_charset_intersect_eq(a1, a2, &alpha_opt);
                    }
                    #[expect(
                        clippy::option_if_let_else,
                        reason = "Verus exec code avoids Option::map_or closures"
                    )]
                    match alpha_opt {
                        None => false,
                        Some(alpha) => !charset_is_ascii(&alpha),
                    }
                }
            }
        },
        _ => match (schema_domain(a), schema_domain(b)) {
            (Some(d1), Some(d2)) => carrier_domain_id(d1) == carrier_domain_id(d2),
            _ => true,
        },
    }
}

proof fn lemma_remove_at_preserves(
    orig: Seq<SpecSchema>,
    after_rem: Seq<SpecSchema>,
    j: int,
    depth_bound: nat,
)
    requires
        0 <= j < orig.len(),
        after_rem =~= orig.subrange(0, j) + orig.subrange(j + 1, orig.len() as int),
        forall|k: int|
            0 <= k < orig.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] orig[k],
            ),
        forall|k: int| 0 <= k < orig.len() ==> (#[trigger] orig[k]).is_canonical(),
        forall|k: int| 0 <= k < orig.len() - 1 ==> spec_schema_lt(#[trigger] orig[k], orig[k + 1]),
        forall|k: int|
            0 <= k < orig.len() ==> spec_collection_depth(#[trigger] orig[k]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < orig.len() ==> spec_schemas_incompatible(
                #[trigger] orig[p],
                #[trigger] orig[q],
            ),
    ensures
        forall|k: int|
            0 <= k < after_rem.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] after_rem[k],
            ),
        forall|k: int| 0 <= k < after_rem.len() ==> (#[trigger] after_rem[k]).is_canonical(),
        forall|k: int|
            0 <= k < after_rem.len() - 1 ==> spec_schema_lt(
                #[trigger] after_rem[k],
                after_rem[k + 1],
            ),
        forall|k: int|
            0 <= k < after_rem.len() ==> spec_collection_depth(#[trigger] after_rem[k])
                <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < after_rem.len() ==> spec_schemas_incompatible(
                #[trigger] after_rem[p],
                #[trigger] after_rem[q],
            ),
{
    assert forall|k: int| 0 <= k < after_rem.len() implies (spec_branch_child_allowed(
        BranchKind::Intersection,
        #[trigger] after_rem[k],
    ) && after_rem[k].is_canonical() && spec_collection_depth(after_rem[k]) <= depth_bound) by {
        if k < j {
            assert(after_rem[k] == orig[k]);
        } else {
            assert(after_rem[k] == orig[k + 1]);
        }
    };
    assert forall|k: int| 0 <= k < after_rem.len() - 1 implies spec_schema_lt(
        #[trigger] after_rem[k],
        after_rem[k + 1],
    ) by {
        if k + 1 < j {
            assert(after_rem[k] == orig[k] && after_rem[k + 1] == orig[k + 1]);
        } else if k + 1 == j {
            assert(after_rem[k] == orig[k] && after_rem[k + 1] == orig[k + 2]);
            lemma_schema_seq_strictly_sorted_pairwise(orig, k, k + 2);
        } else {
            assert(after_rem[k] == orig[k + 1] && after_rem[k + 1] == orig[k + 2]);
        }
    };
    assert forall|p: int, q: int| 0 <= p < q < after_rem.len() implies spec_schemas_incompatible(
        #[trigger] after_rem[p],
        #[trigger] after_rem[q],
    ) by {
        let op = if p < j {
            p
        } else {
            p + 1
        };
        let oq = if q < j {
            q
        } else {
            q + 1
        };
        assert(0 <= op < oq < orig.len());
        assert(after_rem[p] == orig[op] && after_rem[q] == orig[oq]);
    };
}

/// Proof helper: inserting `item` into pairwise-incompatible strictly-sorted
/// `base` when `item` is incompatible with every element of `base` preserves
/// pairwise incompatibility.
proof fn lemma_insert_preserves_incompatible(
    base: Seq<SpecSchema>,
    fin: Seq<SpecSchema>,
    item: SpecSchema,
)
    requires
        fin == spec_insert_schema_sorted(base, item),
        item.is_canonical(),
        forall|k: int| 0 <= k < base.len() ==> (#[trigger] base[k]).is_canonical(),
        forall|k: int| 0 <= k < base.len() - 1 ==> spec_schema_lt(#[trigger] base[k], base[k + 1]),
        forall|k: int| 0 <= k < fin.len() - 1 ==> spec_schema_lt(#[trigger] fin[k], fin[k + 1]),
        forall|p: int, q: int|
            0 <= p < q < base.len() ==> spec_schemas_incompatible(
                #[trigger] base[p],
                #[trigger] base[q],
            ),
        forall|k: int| 0 <= k < base.len() ==> spec_schemas_incompatible(#[trigger] base[k], item),
    ensures
        forall|p: int, q: int|
            0 <= p < q < fin.len() ==> spec_schemas_incompatible(
                #[trigger] fin[p],
                #[trigger] fin[q],
            ),
{
    lemma_spec_insert_schema_sorted_contains(base, item);
    assert forall|p: int, q: int| 0 <= p < q < fin.len() implies spec_schemas_incompatible(
        #[trigger] fin[p],
        #[trigger] fin[q],
    ) by {
        lemma_schema_seq_strictly_sorted_pairwise(fin, p, q);
        lemma_schema_lt_irreflexive(fin[p]);
        assert(fin[p] != fin[q]);
        let x = fin[p];
        let y = fin[q];
        assert(spec_schema_seq_contains(fin, x));
        assert(spec_schema_seq_contains(fin, y));
        if x == item {
            let jy = choose|jy: int| 0 <= jy < base.len() && (#[trigger] base[jy]) == y;
            assert(spec_schemas_incompatible(base[jy], item));
            lemma_schemas_incompatible_sym(base[jy], item);
        } else if y == item {
            let ix = choose|ix: int| 0 <= ix < base.len() && (#[trigger] base[ix]) == x;
            assert(spec_schemas_incompatible(base[ix], item));
        } else {
            let ix = choose|ix: int| 0 <= ix < base.len() && (#[trigger] base[ix]) == x;
            let jy = choose|jy: int| 0 <= jy < base.len() && (#[trigger] base[jy]) == y;
            if ix == jy {
                assert(x == y);
            } else if ix > jy {
                lemma_schema_seq_strictly_sorted_pairwise(base, jy, ix);
                lemma_schema_lt_transitive(x, y, x);
                lemma_schema_lt_irreflexive(x);
            }
            assert(0 <= ix < jy < base.len());
            assert(spec_schemas_incompatible(base[ix], base[jy]));
        }
    };
}

/// Proof helper: inserting `fused_m` into `after_rem` preserves the
/// collection-depth bound.
proof fn lemma_insert_preserves_depth(
    base: Seq<SpecSchema>,
    fin: Seq<SpecSchema>,
    item: SpecSchema,
    depth_bound: nat,
)
    requires
        fin == spec_insert_schema_sorted(base, item),
        forall|k: int|
            0 <= k < base.len() ==> spec_collection_depth(#[trigger] base[k]) <= depth_bound,
        spec_collection_depth(item) <= depth_bound,
    ensures
        forall|k: int|
            0 <= k < fin.len() ==> spec_collection_depth(#[trigger] fin[k]) <= depth_bound,
{
    lemma_spec_insert_schema_sorted_contains(base, item);
    assert forall|k: int| 0 <= k < fin.len() implies spec_collection_depth(#[trigger] fin[k])
        <= depth_bound by {
        let x = fin[k];
        assert(spec_schema_seq_contains(fin, x));
        if x != item {
            let q = choose|q: int| 0 <= q < base.len() && (#[trigger] base[q]) == x;
            assert(spec_collection_depth(base[q]) <= depth_bound);
        }
    };
}

/// Helper for [`intersect_push_exec`]: insert a single non-`Empty`,
/// non-`Intersection` schema into `acc`, fusing with any compatible existing
/// branch or inserting in sorted order.
#[verifier::spinoff_prover]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    clippy::unreachable,
    reason = "Verus proves 0 <= j < acc.len(), loop invariants add ghost lines, and Ghost(...) expands to unreachable!() under rustc"
)]
fn intersect_push_atomic_exec(
    acc: &mut Vec<Schema>,
    candidate: Schema,
    Ghost(depth_bound): Ghost<nat>,
) -> (non_empty: bool)
    requires
        spec_branch_child_allowed(BranchKind::Intersection, candidate.model()),
        candidate.model().is_canonical(),
        spec_collection_depth(candidate.model()) <= depth_bound,
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] old(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> (#[trigger] old(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < old(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] old(acc).model()[k],
                old(acc).model()[k + 1],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_collection_depth(
                #[trigger] old(acc).model()[k],
            ) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < old(acc).model().len() ==> spec_schemas_incompatible(
                #[trigger] old(acc).model()[p],
                #[trigger] old(acc).model()[q],
            ),
    ensures
        (if non_empty {
            Some(final(acc).model())
        } else {
            None
        }) == spec_intersect_push_atomic_scan(old(acc).model(), candidate.model(), 0, depth_bound),
        non_empty ==> {
            &&& final(acc).model().len() >= 1
            &&& forall|k: int|
                0 <= k < final(acc).model().len() ==> spec_branch_child_allowed(
                    BranchKind::Intersection,
                    #[trigger] final(acc).model()[k],
                )
            &&& forall|k: int|
                0 <= k < final(acc).model().len() ==> (
                #[trigger] final(acc).model()[k]).is_canonical()
            &&& forall|k: int|
                0 <= k < final(acc).model().len() - 1 ==> spec_schema_lt(
                    #[trigger] final(acc).model()[k],
                    final(acc).model()[k + 1],
                )
            &&& forall|k: int|
                0 <= k < final(acc).model().len() ==> spec_collection_depth(
                    #[trigger] final(acc).model()[k],
                ) <= depth_bound
            &&& forall|p: int, q: int|
                0 <= p < q < final(acc).model().len() ==> spec_schemas_incompatible(
                    #[trigger] final(acc).model()[p],
                    #[trigger] final(acc).model()[q],
                )
        },
    decreases depth_bound, spec_schema_size(candidate.model()), 1nat,
{
    let ghost orig = acc.model();
    let ghost orig_item = candidate.model();
    let mut cur_candidate = candidate;
    let mut j: usize = 0;
    while j < acc.len()
        invariant
            orig == old(acc).model(),
            orig_item == candidate.model(),
            0 <= j <= acc@.len(),
            spec_branch_child_allowed(BranchKind::Intersection, cur_candidate.model()),
            cur_candidate.model().is_canonical(),
            spec_collection_depth(cur_candidate.model()) <= depth_bound,
            spec_intersect_push_atomic_scan(orig, orig_item, 0, depth_bound)
                == spec_intersect_push_atomic_scan(
                acc.model(),
                cur_candidate.model(),
                j as int,
                depth_bound,
            ),
            forall|k: int|
                0 <= k < acc.model().len() ==> spec_branch_child_allowed(
                    BranchKind::Intersection,
                    #[trigger] acc.model()[k],
                ),
            forall|k: int|
                0 <= k < acc.model().len() ==> (#[trigger] acc.model()[k]).is_canonical(),
            forall|k: int|
                0 <= k < acc.model().len() - 1 ==> spec_schema_lt(
                    #[trigger] acc.model()[k],
                    acc.model()[k + 1],
                ),
            forall|k: int|
                0 <= k < acc.model().len() ==> spec_collection_depth(#[trigger] acc.model()[k])
                    <= depth_bound,
            forall|p: int, q: int|
                0 <= p < q < acc.model().len() ==> spec_schemas_incompatible(
                    #[trigger] acc.model()[p],
                    #[trigger] acc.model()[q],
                ),
            forall|k: int|
                0 <= k < j ==> spec_schemas_incompatible(
                    #[trigger] acc.model()[k],
                    cur_candidate.model(),
                ),
        decreases acc@.len(), acc@.len() - j,
    {
        let ghost cur = acc.model();
        let ghost cur_item = cur_candidate.model();
        proof {
            assert(acc@[j as int].model() == cur[j as int]);
        }
        match fuse_two_schemas(&acc[j], &cur_candidate, Ghost(depth_bound)) {
            SchemaFuseOutcome::Incompatible => {
                proof {
                    assert(spec_fuse_two_schemas(cur[j as int], cur_item, depth_bound)
                        == SpecSchemaFuseOutcome::Incompatible);
                    lemma_fuse_two_schemas_incompatible_iff(cur[j as int], cur_item, depth_bound);
                    assert(spec_intersect_push_atomic_scan(cur, cur_item, j as int, depth_bound)
                        == spec_intersect_push_atomic_scan(cur, cur_item, j + 1, depth_bound));
                }
                j += 1;
            },
            SchemaFuseOutcome::Disjoint => {
                proof {
                    assert(spec_fuse_two_schemas(cur[j as int], cur_item, depth_bound)
                        == SpecSchemaFuseOutcome::Disjoint);
                    assert(spec_intersect_push_atomic_scan(cur, cur_item, j as int, depth_bound)
                        == None::<Seq<SpecSchema>>);
                }
                return false;
            },
            SchemaFuseOutcome::Fused(fused) => {
                let _removed = acc.remove(j);
                let ghost after_rem = acc.model();
                let ghost fused_m = fused.model();
                proof {
                    assert(after_rem =~= cur.subrange(0, j as int) + cur.subrange(
                        j + 1,
                        cur.len() as int,
                    ));
                    lemma_remove_at_preserves(cur, after_rem, j as int, depth_bound);
                    assert(spec_fuse_two_schemas(cur[j as int], cur_item, depth_bound)
                        == SpecSchemaFuseOutcome::Fused(fused_m));
                    assert(spec_intersect_push_atomic_scan(cur, cur_item, j as int, depth_bound)
                        == spec_intersect_push_atomic_scan(after_rem, fused_m, 0, depth_bound));
                }
                cur_candidate = fused;
                j = 0;
            },
        }
    }
    let ghost cur = acc.model();
    let ghost cur_item = cur_candidate.model();
    insert_schema_sorted_unique(acc, cur_candidate, Ghost(BranchKind::Intersection));
    proof {
        assert(spec_intersect_push_atomic_scan(cur, cur_item, j as int, depth_bound) == Some(
            spec_insert_schema_sorted(cur, cur_item),
        ));
        lemma_insert_preserves_depth(cur, acc.model(), cur_item, depth_bound);
        lemma_insert_preserves_incompatible(cur, acc.model(), cur_item);
    }
    true
}

/// Insert one schema into an intersection accumulator `acc`, flattening nested
/// `Intersection`s, absorbing `Empty`, and fusing compatible nodes.
///
/// Returns `false` iff the intersection collapsed to `Schema::Empty`.
#[expect(
    clippy::semicolon_if_nothing_returned,
    clippy::unreachable,
    clippy::wildcard_enum_match_arm,
    reason = "Verus Ghost(...) expands to unreachable!() under rustc and non-Intersection/Empty nodes are uniform"
)]
fn intersect_push_exec(
    acc: &mut Vec<Schema>,
    item: Schema,
    Ghost(depth_bound): Ghost<nat>,
) -> (non_empty: bool)
    requires
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] old(acc).model()[k],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> (#[trigger] old(acc).model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < old(acc).model().len() - 1 ==> spec_schema_lt(
                #[trigger] old(acc).model()[k],
                old(acc).model()[k + 1],
            ),
        forall|k: int|
            0 <= k < old(acc).model().len() ==> spec_collection_depth(
                #[trigger] old(acc).model()[k],
            ) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < old(acc).model().len() ==> spec_schemas_incompatible(
                #[trigger] old(acc).model()[p],
                #[trigger] old(acc).model()[q],
            ),
        spec_collection_depth(item.model()) <= depth_bound,
    ensures
        (if non_empty {
            Some(final(acc).model())
        } else {
            None
        }) == spec_intersect_push(old(acc).model(), item.model(), depth_bound),
        non_empty ==> {
            &&& final(acc).model().len() >= 1
            &&& forall|k: int|
                0 <= k < final(acc).model().len() ==> spec_branch_child_allowed(
                    BranchKind::Intersection,
                    #[trigger] final(acc).model()[k],
                )
            &&& forall|k: int|
                0 <= k < final(acc).model().len() ==> (
                #[trigger] final(acc).model()[k]).is_canonical()
            &&& forall|k: int|
                0 <= k < final(acc).model().len() - 1 ==> spec_schema_lt(
                    #[trigger] final(acc).model()[k],
                    final(acc).model()[k + 1],
                )
            &&& forall|k: int|
                0 <= k < final(acc).model().len() ==> spec_collection_depth(
                    #[trigger] final(acc).model()[k],
                ) <= depth_bound
            &&& forall|p: int, q: int|
                0 <= p < q < final(acc).model().len() ==> spec_schemas_incompatible(
                    #[trigger] final(acc).model()[p],
                    #[trigger] final(acc).model()[q],
                )
        },
    decreases depth_bound, spec_schema_size(item.model()), 2nat,
{
    proof {
        use_type_invariant(&item);
    }
    let ghost orig = acc.model();
    let ghost item_m = item.model();
    let ghost item_size = spec_schema_size(item_m);
    match item.node {
        SchemaNode::Empty => false,
        SchemaNode::Intersection(bl) => {
            proof {
                use_type_invariant(&bl);
                assert(bl.items.model() =~= bl.spec_items_model());
            }
            let mut rem = bl.items;
            rem.reverse();
            let ghost all_m = bl.spec_items_model();
            let ghost total = all_m.len();
            let ghost mut processed: int = 0;
            proof {
                assert(all_m.skip(0) =~= all_m);
            }
            while !rem.is_empty()
                invariant
                    orig == old(acc).model(),
                    total == all_m.len(),
                    total >= 2,
                    item_m == item.model(),
                    item_m == SpecSchema::Intersection(all_m),
                    item_size == spec_schema_size(item_m),
                    spec_collection_depth(item_m) <= depth_bound,
                    0 <= processed <= total,
                    processed + rem@.len() == total,
                    forall|k: int|
                        0 <= k < rem@.len() ==> (#[trigger] rem@[k]).model() == all_m[total - 1
                            - k],
                    processed > 0 ==> acc.model().len() >= 1,
                    spec_intersect_fold(orig, all_m, depth_bound) == spec_intersect_fold(
                        acc.model(),
                        all_m.skip(processed),
                        depth_bound,
                    ),
                    forall|k: int|
                        0 <= k < acc.model().len() ==> spec_branch_child_allowed(
                            BranchKind::Intersection,
                            #[trigger] acc.model()[k],
                        ),
                    forall|k: int|
                        0 <= k < acc.model().len() ==> (#[trigger] acc.model()[k]).is_canonical(),
                    forall|k: int|
                        0 <= k < acc.model().len() - 1 ==> spec_schema_lt(
                            #[trigger] acc.model()[k],
                            acc.model()[k + 1],
                        ),
                    forall|k: int|
                        0 <= k < acc.model().len() ==> spec_collection_depth(
                            #[trigger] acc.model()[k],
                        ) <= depth_bound,
                    forall|p: int, q: int|
                        0 <= p < q < acc.model().len() ==> spec_schemas_incompatible(
                            #[trigger] acc.model()[p],
                            #[trigger] acc.model()[q],
                        ),
                decreases rem@.len(),
            {
                let child = crate::kernel::unwrap_proved_some(rem.pop());
                proof {
                    let tail = all_m.skip(processed);
                    assert(tail.len() > 0);
                    assert(tail[0] == all_m[processed]);
                    assert(tail.skip(1) =~= all_m.skip(processed + 1));
                    lemma_seq_max_coll_depth_elem(all_m, processed);
                    lemma_seq_schema_size_elem(all_m, processed);
                    assert(child.model() == all_m[processed]);
                    assert(spec_collection_depth(child.model()) <= depth_bound);
                    assert(spec_schema_size(child.model()) < spec_schema_size(item.model()));
                }
                let ok = intersect_push_exec(acc, child, Ghost(depth_bound));
                if !ok {
                    return false;
                }
                proof {
                    processed = processed + 1;
                }
            }
            proof {
                assert(processed == total);
                assert(all_m.skip(processed).len() == 0);
            }
            true
        },
        node => {
            let candidate = Schema { node };
            proof {
                assert(candidate.model() == item_m);
            }
            intersect_push_atomic_exec(acc, candidate, Ghost(depth_bound))
        },
    }
}

fn wrap_branches_exec(kind: BranchKind, mut items: Vec<Schema>) -> (out: Schema)
    requires
        forall|k: int|
            0 <= k < items.model().len() ==> spec_branch_child_allowed(
                kind,
                #[trigger] items.model()[k],
            ),
        forall|k: int|
            0 <= k < items.model().len() ==> (#[trigger] items.model()[k]).is_canonical(),
        forall|k: int|
            0 <= k < items.model().len() - 1 ==> spec_schema_lt(
                #[trigger] items.model()[k],
                items.model()[k + 1],
            ),
        kind == BranchKind::Intersection ==> forall|p: int, q: int|
            0 <= p < q < items.model().len() ==> spec_schemas_incompatible(
                #[trigger] items.model()[p],
                #[trigger] items.model()[q],
            ),
    ensures
        out.model() == spec_wrap_branches(kind, items.model()),
{
    let len = items.len();
    if len == 0 {
        Schema::empty()
    } else if len == 1 {
        crate::kernel::unwrap_proved_some(items.pop())
    } else {
        let ghost m = items.model();
        proof {
            reveal(spec_branch_models_canonical);
            let ghost cand = BranchList { kind, items };
            assert(cand.spec_items_model() =~= m);
            assert(spec_branch_models_valid(kind, cand.spec_items_model()));
        }
        let bl = BranchList { kind, items };
        proof {
            reveal(SpecSchema::is_canonical);
            assert(bl.spec_items_model() =~= m);
        }
        match kind {
            BranchKind::Union => Schema { node: SchemaNode::Union(bl) },
            BranchKind::Intersection => Schema { node: SchemaNode::Intersection(bl) },
        }
    }
}

#[expect(
    clippy::unreachable,
    reason = "Verus Ghost(...) expands to unreachable!() under rustc"
)]
fn intersect_pair_exec(a: Schema, b: Schema, Ghost(depth_bound): Ghost<nat>) -> (out: Schema)
    requires
        spec_collection_depth(a.model()) <= depth_bound,
        spec_collection_depth(b.model()) <= depth_bound,
    ensures
        out.model() == spec_intersect_pair(a.model(), b.model(), depth_bound),
        spec_collection_depth(out.model()) <= depth_bound,
        forall|v: SpecSchemaValue| #[trigger]
            out.model().denotes(v) <==> (a.model().denotes(v) && b.model().denotes(v)),
    decreases depth_bound, spec_schema_size(a.model()) + spec_schema_size(b.model()), 3nat,
{
    let ghost am = a.model();
    let ghost bm = b.model();
    let mut acc: Vec<Schema> = Vec::new();
    let ghost empty_acc = acc.model();
    proof {
        assert(empty_acc =~= Seq::<SpecSchema>::empty());
    }
    if !intersect_push_exec(&mut acc, a, Ghost(depth_bound)) {
        proof {
            assert forall|v: SpecSchemaValue| !(am.denotes(v) && bm.denotes(v)) by {
                lemma_spec_intersect_pair_denotes(am, bm, depth_bound, v);
            };
        }
        return Schema::empty();
    }
    if !intersect_push_exec(&mut acc, b, Ghost(depth_bound)) {
        proof {
            assert forall|v: SpecSchemaValue| !(am.denotes(v) && bm.denotes(v)) by {
                lemma_spec_intersect_pair_denotes(am, bm, depth_bound, v);
            };
        }
        return Schema::empty();
    }
    let ghost acc_m = acc.model();
    proof {
        lemma_seq_max_coll_depth_bound(acc_m, depth_bound);
    }
    let out = wrap_branches_exec(BranchKind::Intersection, acc);
    proof {
        assert forall|v: SpecSchemaValue| #[trigger]
            out.model().denotes(v) <==> (am.denotes(v) && bm.denotes(v)) by {
            lemma_spec_intersect_pair_denotes(am, bm, depth_bound, v);
        };
    }
    out
}

impl Schema {
    /// Recursive abstract model projection into [`SpecSchema`].
    pub closed spec fn spec_model(self) -> SpecSchema
        decreases self,
    {
        match self.node {
            SchemaNode::Empty => SpecSchema::Empty,
            SchemaNode::Interval(iv) => SpecSchema::Interval(iv.model()),
            SchemaNode::Str { len, unit, alphabet, first } => SpecSchema::Str {
                len: len.model(),
                unit,
                alphabet: alphabet.model(),
                first: first.model(),
            },
            SchemaNode::Regex(pat) => SpecSchema::Regex(pat@),
            SchemaNode::Enumerated(ls) => SpecSchema::Enumerated(ls.model()),
            SchemaNode::Collection { len, element, sorted, unique } => SpecSchema::Collection {
                len: len.model(),
                element: spec_opt_box_schema_model(element),
                sorted,
                unique,
            },
            SchemaNode::Union(bl) => SpecSchema::Union(bl.spec_items_model()),
            SchemaNode::Intersection(bl) => SpecSchema::Intersection(bl.spec_items_model()),
            SchemaNode::Canonicalized { morphism, inner } => SpecSchema::Canonicalized {
                morphism,
                inner: Box::new((*inner).spec_model()),
            },
        }
    }

    /// Type invariant ensuring `Union`/`Intersection` tags agree with their
    /// inner `BranchList::spec_kind()` and that every `Schema` tree satisfies
    /// [`SpecSchema::is_canonical`] (`I_repr = ∅`).
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        (match self.node {
            SchemaNode::Union(bl) => bl.spec_kind() == BranchKind::Union,
            SchemaNode::Intersection(bl) => bl.spec_kind() == BranchKind::Intersection,
            _ => true,
        }) && self.spec_model().is_canonical()
    }

    /// Expose the carried canonicality invariant in Verus proof mode.
    pub proof fn lemma_canonical(tracked &self)
        ensures
            self.model().is_canonical(),
    {
        use_type_invariant(self);
    }

    /// Construct the explicit canonical empty schema (`∅`, `VS-SELF-02`).
    #[inline]
    #[must_use]
    pub const fn empty() -> (s: Self)
        ensures
            s.model() == SpecSchema::Empty,
            forall|v: SpecSchemaValue| !s.model().denotes(v),
    {
        proof {
            reveal(SpecSchema::is_canonical);
        }
        Self { node: SchemaNode::Empty }
    }

    /// Return `true` iff this schema is the explicit empty node (`∅`).
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> (empty: bool)
        ensures
            empty <==> (self.model() == SpecSchema::Empty),
    {
        matches!(self.node, SchemaNode::Empty)
    }

    /// Construct a scalar interval schema from a pre-validated
    /// [`ScalarInterval`] (`I_repr = ∅`).
    #[inline]
    #[must_use]
    pub const fn interval(interval: ScalarInterval) -> (s: Self)
        ensures
            s.model() == SpecSchema::Interval(interval.model()),
    {
        proof {
            match &interval {
                ScalarInterval::Int(iv) => iv.lemma_wf(),
                ScalarInterval::Float(fv) => fv.lemma_wf(),
                ScalarInterval::Decimal(dv) => dv.lemma_wf(),
            }
            reveal(SpecSchema::is_canonical);
        }
        Self { node: SchemaNode::Interval(interval) }
    }

    /// Fallible constructor for an integer-regime interval schema
    /// (`VS-SELF-02`, `ARC-L2-02`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when `lo > hi`.
    pub const fn try_interval(kind: IntScalarKind, lo: Option<i128>, hi: Option<i128>) -> (res:
        Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> match (lo, hi) {
                (Some(l), Some(h)) => l <= h,
                _ => true,
            },
            match res {
                Ok(s) => s.model() == SpecSchema::Interval(
                    SpecScalarInterval::Int(
                        SpecIntInterval {
                            kind,
                            lo: spec_opt_i128_model(lo),
                            hi: spec_opt_i128_model(hi),
                        },
                    ),
                ),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        match IntInterval::try_new(kind, lo, hi) {
            Ok(iv) => Ok(Self::interval(ScalarInterval::Int(iv))),
            Err(err) => Err(err),
        }
    }

    /// Fallible constructor for a per-endpoint reduced decimal interval schema
    /// (`VS-SELF-02`, `ARC-L2-02`).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when both endpoints are `Some`
    /// and `lo > hi` rationally.
    pub const fn try_decimal_interval(lo: Option<DecimalBound>, hi: Option<DecimalBound>) -> (res:
        Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> match (
                spec_opt_decimal_bound_model(lo),
                spec_opt_decimal_bound_model(hi),
            ) {
                (Some(l), Some(h)) => spec_decimal_val_le(l, h),
                _ => true,
            },
            match res {
                Ok(s) => s.model() == SpecSchema::Interval(
                    SpecScalarInterval::Decimal(
                        SpecDecimalInterval {
                            lo: spec_opt_decimal_bound_model(lo),
                            hi: spec_opt_decimal_bound_model(hi),
                        },
                    ),
                ),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        match DecimalInterval::try_new(lo, hi) {
            Ok(iv) => Ok(Self::interval(ScalarInterval::Decimal(iv))),
            Err(err) => Err(err),
        }
    }

    /// Fallible convenience constructor for a decimal interval schema from
    /// shared-scale optional `(lo, hi)` mantissas, reducing each endpoint
    /// independently to its canonical [`DecimalBound`].
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] when `lo > hi`.
    pub const fn try_decimal_interval_scaled(scale: u8, lo: Option<i128>, hi: Option<i128>) -> (res:
        Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> match (lo, hi) {
                (Some(l), Some(h)) => l <= h,
                _ => true,
            },
            match res {
                Ok(s) => s.model() == SpecSchema::Interval(
                    SpecScalarInterval::Decimal(
                        SpecDecimalInterval {
                            lo: match lo {
                                Some(l) => Some(spec_reduce_decimal_bound(l as int, scale)),
                                None => None,
                            },
                            hi: match hi {
                                Some(h) => Some(spec_reduce_decimal_bound(h as int, scale)),
                                None => None,
                            },
                        },
                    ),
                ),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        match DecimalInterval::try_from_scaled(scale, lo, hi) {
            Ok(iv) => Ok(Self::interval(ScalarInterval::Decimal(iv))),
            Err(err) => Err(err),
        }
    }

    /// Fallible constructor for a float interval schema from raw `f64` bounds,
    /// rejecting `NaN` endpoints and inverted bounds and canonicalising `-0.0`
    /// to `+0.0`.
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::NanEndpoint`] if either endpoint is `NaN`, or
    /// [`SchemaError::InvertedInterval`] if `lo > hi`.
    pub const fn try_float_interval(lo: Option<f64>, hi: Option<f64>) -> (res: Result<
        Self,
        SchemaError,
    >)
        ensures
            match res {
                Ok(s) => {
                    let c_lo = match lo {
                        Some(x) => Some(spec_canonicalize_bits(x.model())),
                        None => None,
                    };
                    let c_hi = match hi {
                        Some(x) => Some(spec_canonicalize_bits(x.model())),
                        None => None,
                    };
                    s.model() == SpecSchema::Interval(
                        SpecScalarInterval::Float(SpecFloatInterval { lo: c_lo, hi: c_hi }),
                    )
                },
                Err(SchemaError::NanEndpoint | SchemaError::InvertedInterval) => true,
                Err(_) => false,
            },
    {
        match FloatInterval::try_from_f64(lo, hi) {
            Ok(iv) => Ok(Self::interval(ScalarInterval::Float(iv))),
            Err(err) => Err(err),
        }
    }

    /// Fallible constructor for a float interval schema from canonical
    /// [`NonNanCanonicalF64`] bounds.
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::InvertedInterval`] if `lo > hi`.
    pub const fn try_float_canonical_interval(
        lo: Option<NonNanCanonicalF64>,
        hi: Option<NonNanCanonicalF64>,
    ) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> match (spec_opt_f64_model(lo), spec_opt_f64_model(hi)) {
                (Some(l), Some(h)) => spec_total_order_key(l) <= spec_total_order_key(h),
                _ => true,
            },
            match res {
                Ok(s) => s.model() == SpecSchema::Interval(
                    SpecScalarInterval::Float(
                        SpecFloatInterval {
                            lo: spec_opt_f64_model(lo),
                            hi: spec_opt_f64_model(hi),
                        },
                    ),
                ),
                Err(e) => e == SchemaError::InvertedInterval,
            },
    {
        match FloatInterval::try_new(lo, hi) {
            Ok(iv) => Ok(Self::interval(ScalarInterval::Float(iv))),
            Err(err) => Err(err),
        }
    }

    /// Construct a canonical string schema from its verified length bound,
    /// length unit, canonical alphabet, and optional first-character set.
    ///
    /// - Collapses zero-max bounds (`*len.hi() == 0`) to canonical `{""}`
    ///   (`len: 0..=0, unit: LenUnit::Chars, alphabet: CharSet::full(),
    ///   first: None`).
    /// - When `first == Some(f)`, intersects `f` with `alphabet`:
    ///   - collapses disjoint `f ∩ alphabet == ∅` to canonical `{""}` when
    ///     `len.contains(0)`, or to `Schema::empty()` otherwise;
    ///   - strips redundant `f ∩ alphabet == alphabet` to `first: None`;
    ///   - otherwise keeps `Some(f ∩ alphabet)`.
    #[expect(
        clippy::option_if_let_else,
        reason = "Verus model proof uses explicit Option match rather than closure combinator"
    )]
    #[must_use]
    pub fn string(len: LenBound, unit: LenUnit, alphabet: CharSet, first: Option<CharSet>) -> (s:
        Self)
        ensures
            s.model() == spec_string(len.model(), unit, alphabet.model(), first.model()),
            forall|v: SpecSchemaValue| #[trigger]
                s.model().denotes(v) <==> (SpecSchema::Str {
                    len: len.model(),
                    unit,
                    alphabet: alphabet.model(),
                    first: first.model(),
                }).denotes(v),
    {
        let ghost len_m = len.model();
        let ghost alpha_m = alphabet.model();
        let ghost first_m = first.model();
        let lo = *len.lo();
        let hi = *len.hi();
        proof {
            reveal(SpecSchema::is_canonical);
            len.lemma_wf();
            assert(0 <= lo as int);
            assert(len_m == (lo as int, hi as int));
            alphabet.lemma_wf();
            if let Some(f) = &first {
                f.lemma_wf();
            }
        }
        let out = if hi == 0 {
            let full = CharSet::full();
            proof {
                full.lemma_wf();
            }
            Self {
                node: SchemaNode::Str {
                    len: LenBound::exact(0),
                    unit: LenUnit::Chars,
                    alphabet: full,
                    first: None,
                },
            }
        } else {
            match first {
                None => Self { node: SchemaNode::Str { len, unit, alphabet, first: None } },
                Some(f) => {
                    let f_opt = f.intersection(&alphabet);
                    proof {
                        lemma_charset_intersect_eq(&f, &alphabet, &f_opt);
                    }
                    match f_opt {
                        None => {
                            if lo == 0 {
                                let full = CharSet::full();
                                proof {
                                    full.lemma_wf();
                                }
                                Self {
                                    node: SchemaNode::Str {
                                        len: LenBound::exact(0),
                                        unit: LenUnit::Chars,
                                        alphabet: full,
                                        first: None,
                                    },
                                }
                            } else {
                                Self::empty()
                            }
                        },
                        Some(ff) => {
                            proof {
                                ff.lemma_wf();
                                assert forall|c: char| #[trigger]
                                    spec_ranges_contains(
                                        ff.model(),
                                        c,
                                    ) implies spec_ranges_contains(alphabet.model(), c) by {
                                    assert(ff.spec_contains(c));
                                    assert(alphabet.spec_contains(c));
                                };
                            }
                            let final_first = if ff.verified_eq(&alphabet) {
                                None
                            } else {
                                Some(ff)
                            };
                            Self {
                                node: SchemaNode::Str { len, unit, alphabet, first: final_first },
                            }
                        },
                    }
                },
            }
        };
        proof {
            assert forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (SpecSchema::Str {
                    len: len_m,
                    unit,
                    alphabet: alpha_m,
                    first: first_m,
                }).denotes(v) by {
                lemma_spec_string_denotes(len_m, unit, alpha_m, first_m, v);
            };
        }
        out
    }

    /// Crate-internal raw constructor for a whole-string regex schema
    /// (`\A(?:RE)\z`).
    ///
    /// Restricted to `pub(crate)` so downstream crates cannot forge unvalidated
    /// regex schemas such as `Schema::regex("(")`; external callers must use
    /// validated `Schema::try_regex` (under `feature = "regex"`) or
    /// `Pattern<P>::schema()`.
    ///
    /// Regex denotation belongs to the Layer 4 TCB (`boundary/pattern.rs`) and
    /// is never claimed as SMT-proved exactness (`VS-SCH-01`, `ARC-L2-02`).
    #[cfg_attr(
        not(any(feature = "regex", test)),
        expect(
            dead_code,
            reason = "Regex schemas are constructed only when `feature = \"regex\"` or crate tests are enabled"
        )
    )]
    #[inline]
    #[must_use]
    pub(crate) const fn regex(pattern: &'static str) -> (s: Self)
        ensures
            s.model() == SpecSchema::Regex(pattern@),
    {
        proof {
            reveal(SpecSchema::is_canonical);
        }
        Self { node: SchemaNode::Regex(pattern) }
    }

    /// Construct an enumerated schema from a verified canonical [`LabelSet`].
    #[inline]
    #[must_use]
    pub const fn enumerated(labels: LabelSet) -> (s: Self)
        ensures
            s.model() == SpecSchema::Enumerated(labels.model()),
    {
        proof {
            labels.lemma_wf();
            reveal(SpecSchema::is_canonical);
        }
        Self { node: SchemaNode::Enumerated(labels) }
    }

    /// Fallible confluent constructor for an enumerated schema from owned
    /// labels (sorts and deduplicates, rejecting only empty lists).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::EmptyLabelSet`] when `labels` is empty.
    pub fn try_enumerated(labels: Vec<String>) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> labels.model().len() >= 1,
            match res {
                Ok(s) => forall|v: SpecSchemaValue| #[trigger]
                    s.model().denotes(v) <==> match v {
                        SpecSchemaValue::Str(chars) => spec_labels_contains(labels.model(), chars),
                        _ => false,
                    },
                Err(e) => e == SchemaError::EmptyLabelSet,
            },
    {
        match LabelSet::from_unsorted(labels) {
            Ok(ls) => Ok(Self::enumerated(ls)),
            Err(err) => Err(err),
        }
    }

    /// Fallible confluent constructor for an enumerated schema from borrowed
    /// `&[&str]` labels (sorts and deduplicates, rejecting only empty slices).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::EmptyLabelSet`] when `labels` is empty.
    pub fn try_enumerated_strs(labels: &[&str]) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> labels@.len() >= 1,
            match res {
                Ok(s) => forall|v: SpecSchemaValue| #[trigger]
                    s.model().denotes(v) <==> match v {
                        SpecSchemaValue::Str(chars) => spec_labels_contains(
                            spec_str_slice_model(labels@),
                            chars,
                        ),
                        _ => false,
                    },
                Err(e) => e == SchemaError::EmptyLabelSet,
            },
    {
        match LabelSet::try_from_strs(labels) {
            Ok(ls) => Ok(Self::enumerated(ls)),
            Err(err) => Err(err),
        }
    }

    /// Construct a canonical homogeneous collection schema.
    ///
    /// - Collapses zero-upper-bound collections (`*len.hi() == 0`) to the
    ///   canonical empty-collection singleton `{[]}` (`len: 0..=0,
    ///   element: None, sorted: false, unique: false`).
    /// - Collapses uninhabited element schemas (`element == Some(Empty)`) to
    ///   `{[]}` when `len.contains(0)`, or to `Schema::Empty` otherwise.
    /// - Normalizes `sorted = false, unique = false` whenever `*len.hi() <= 1`,
    ///   since every sequence of length `<= 1` is vacuously sorted and unique.
    #[expect(
        clippy::option_if_let_else,
        reason = "Verus model proof uses explicit Option match rather than closure combinator"
    )]
    #[inline]
    #[must_use]
    pub fn collection(len: LenBound, element: Option<Self>, sorted: bool, unique: bool) -> (s: Self)
        ensures
            s.model() == spec_collection(
                len.model(),
                match element {
                    Some(el) => Some(Box::new(el.model())),
                    None => None,
                },
                sorted,
                unique,
            ),
            forall|v: SpecSchemaValue| #[trigger]
                s.model().denotes(v) <==> (SpecSchema::Collection {
                    len: len.model(),
                    element: match element {
                        Some(el) => Some(Box::new(el.model())),
                        None => None,
                    },
                    sorted,
                    unique,
                }).denotes(v),
    {
        let ghost expected_el = match &element {
            Some(el) => Some(Box::new(el.spec_model())),
            None => None,
        };
        let lo = *len.lo();
        let hi = *len.hi();
        proof {
            reveal(SpecSchema::is_canonical);
            len.lemma_wf();
            assert(0 <= lo as int);
            assert(len.model() == (lo as int, hi as int));
            assert(spec_opt_box_schema_model(None) == None::<Box<SpecSchema>>);
        }
        let out = if hi == 0 {
            let zero = LenBound::exact(0);
            Self {
                node: SchemaNode::Collection {
                    len: zero,
                    element: None,
                    sorted: false,
                    unique: false,
                },
            }
        } else {
            let (canon_sorted, canon_unique) = if hi == 1 {
                (false, false)
            } else {
                (sorted, unique)
            };
            match element {
                Some(el) => {
                    proof {
                        use_type_invariant(&el);
                    }
                    if el.is_empty() {
                        if lo == 0 {
                            let zero = LenBound::exact(0);
                            Self {
                                node: SchemaNode::Collection {
                                    len: zero,
                                    element: None,
                                    sorted: false,
                                    unique: false,
                                },
                            }
                        } else {
                            Self::empty()
                        }
                    } else {
                        let boxed = Some(Box::new(el));
                        proof {
                            assert(spec_opt_box_schema_model(boxed) == expected_el);
                        }
                        Self {
                            node: SchemaNode::Collection {
                                len,
                                element: boxed,
                                sorted: canon_sorted,
                                unique: canon_unique,
                            },
                        }
                    }
                },
                None => Self {
                    node: SchemaNode::Collection {
                        len,
                        element: None,
                        sorted: canon_sorted,
                        unique: canon_unique,
                    },
                },
            }
        };
        proof {
            assert forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (SpecSchema::Collection {
                    len: len.model(),
                    element: expected_el,
                    sorted,
                    unique,
                }).denotes(v) by {
                lemma_spec_collection_denotes(len.model(), expected_el, sorted, unique, v);
            };
        }
        out
    }

    /// Construct a canonicalised schema recording `morphism` over `inner`:
    ///
    /// - Collapses uninhabited or non-string `inner` (`Empty`, `Interval`,
    ///   `Collection`) to `Schema::Empty`.
    /// - Collapses same-morphism nesting `Canonicalized(m, Canonicalized(m, x))`
    ///   to `Canonicalized(m, x)`.
    #[expect(
        clippy::unneeded_field_pattern,
        clippy::wildcard_enum_match_arm,
        reason = "explicit field wildcards satisfy rest_pattern_accessible_field and remaining variants wrap uniformly"
    )]
    #[inline]
    #[must_use]
    pub fn canonicalized(morphism: Morphism, inner: Self) -> (s: Self)
        ensures
            s.model() == spec_canonicalized(morphism, inner.model()),
            forall|v: SpecSchemaValue| #[trigger]
                s.model().denotes(v) <==> (SpecSchema::Canonicalized {
                    morphism,
                    inner: Box::new(inner.model()),
                }).denotes(v),
    {
        let ghost inner_m = inner.model();
        proof {
            reveal(SpecSchema::is_canonical);
            use_type_invariant(&inner);
        }
        let out = match &inner.node {
            SchemaNode::Empty
            | SchemaNode::Interval(_)
            | SchemaNode::Collection { len: _, element: _, sorted: _, unique: _ } => Self::empty(),
            SchemaNode::Canonicalized {
                morphism: inner_morph,
                inner: _,
            } if matches!(cmp_morphism(*inner_morph, morphism), Ordering::Equal) => { inner },
            _ => Self { node: SchemaNode::Canonicalized { morphism, inner: Box::new(inner) } },
        };
        proof {
            assert forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (SpecSchema::Canonicalized {
                    morphism,
                    inner: Box::new(inner_m),
                }).denotes(v) by {
                lemma_spec_canonicalized_denotes(morphism, inner_m, v);
            };
        }
        out
    }

    /// Construct a canonical `Union` directly from an already-valid branch
    /// vector (`len >= 2`, no `Empty`, no nested `Union`, strictly sorted).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::TooFewBranches`], [`SchemaError::DisallowedBranch`],
    /// or [`SchemaError::UnsortedBranch`].
    pub fn try_union_branches(items: Vec<Self>) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> spec_branch_models_valid(BranchKind::Union, items.model()),
            match res {
                Ok(s) => s.model() == SpecSchema::Union(items.model()),
                Err(_) => !spec_branch_models_valid(BranchKind::Union, items.model()),
            },
    {
        match BranchList::try_new(BranchKind::Union, items) {
            Ok(bl) => {
                proof {
                    reveal(SpecSchema::is_canonical);
                    reveal(spec_branch_models_canonical);
                    use_type_invariant(&bl);
                }
                Ok(Self { node: SchemaNode::Union(bl) })
            },
            Err(err) => Err(err),
        }
    }

    /// Construct a canonical `Intersection` directly from an already-valid
    /// branch vector (`len >= 2`, no `Empty`, no nested `Intersection`,
    /// strictly sorted).
    ///
    /// # Errors
    ///
    /// Returns [`SchemaError::TooFewBranches`], [`SchemaError::DisallowedBranch`],
    /// or [`SchemaError::UnsortedBranch`].
    pub fn try_intersection_branches(items: Vec<Self>) -> (res: Result<Self, SchemaError>)
        ensures
            res.is_ok() <==> spec_branch_models_valid(BranchKind::Intersection, items.model()),
            match res {
                Ok(s) => s.model() == SpecSchema::Intersection(items.model()),
                Err(_) => !spec_branch_models_valid(BranchKind::Intersection, items.model()),
            },
    {
        match BranchList::try_new(BranchKind::Intersection, items) {
            Ok(bl) => {
                proof {
                    reveal(SpecSchema::is_canonical);
                    reveal(spec_branch_models_canonical);
                    use_type_invariant(&bl);
                }
                Ok(Self { node: SchemaNode::Intersection(bl) })
            },
            Err(err) => Err(err),
        }
    }

    /// Total, panic-free canonical union of `members`: flattens nested
    /// `Union`s, drops `Empty`, sorts and deduplicates, collapses singletons,
    /// and returns `Schema::empty()` on empty input (`VS-SELF-02`).
    #[must_use]
    pub fn union(members: Vec<Self>) -> (out: Self)
        ensures
            out.model() == spec_schema_union(members.model()),
            forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> exists|i: int|
                    0 <= i < members.model().len() && (#[trigger] members.model()[i]).denotes(v),
    {
        let ghost members_m = members.model();
        let mut acc: Vec<Self> = Vec::new();
        proof {
            assert(acc.model() =~= Seq::<SpecSchema>::empty());
        }
        union_fold_exec(&mut acc, members);
        let out = wrap_branches_exec(BranchKind::Union, acc);
        proof {
            assert forall|v: SpecSchemaValue|
                out.model().denotes(v) <==> exists|i: int|
                    0 <= i < members_m.len() && (#[trigger] members_m[i]).denotes(v) by {
                lemma_spec_schema_union_denotes(members_m, v);
            };
        }
        out
    }

    /// Total, panic-free binary canonical union of `a` and `b`.
    #[expect(
        clippy::vec_init_then_push,
        reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
    )]
    #[must_use]
    pub fn union_pair(a: Self, b: Self) -> (out: Self)
        ensures
            out.model() == spec_schema_union(seq![a.model(), b.model()]),
            forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (a.model().denotes(v) || b.model().denotes(v)),
    {
        let ghost am = a.model();
        let ghost bm = b.model();
        let mut items: Vec<Self> = Vec::with_capacity(2);
        items.push(a);
        items.push(b);
        proof {
            assert(items.model() =~= seq![am, bm]);
        }
        let out = Self::union(items);
        proof {
            let seq_ab = seq![am, bm];
            assert forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (am.denotes(v) || bm.denotes(v)) by {
                if out.model().denotes(v) {
                    let i = choose|i: int|
                        0 <= i < seq_ab.len() && (#[trigger] seq_ab[i]).denotes(v);
                    if i == 0 {
                        assert(am.denotes(v));
                    } else {
                        assert(i == 1);
                        assert(bm.denotes(v));
                    }
                }
                if am.denotes(v) {
                    assert(seq_ab[0].denotes(v));
                } else if bm.denotes(v) {
                    assert(seq_ab[1].denotes(v));
                }
            };
        }
        out
    }

    /// Total, panic-free canonical binary intersection of `a` and `b`
    /// (`VS-SELF-02`, `ARC-L2-02`).
    ///
    /// Absorbs `Empty`, flattens nested `Intersection`s, fuses compatible
    /// intervals / `Enumerated` / `Str` / `Collection` nodes, returns
    /// `Schema::empty()` on any disjoint fusion, and proves exact conjunctive
    /// denotation.
    #[expect(
        clippy::unreachable,
        reason = "Verus Ghost(...) expands to unreachable!() under rustc"
    )]
    #[must_use]
    pub fn intersect(a: Self, b: Self) -> (out: Self)
        ensures
            out.model() == spec_schema_intersect(a.model(), b.model()),
            forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (a.model().denotes(v) && b.model().denotes(v)),
    {
        let ghost da = spec_collection_depth(a.model());
        let ghost db = spec_collection_depth(b.model());
        let ghost bound = if da >= db {
            da
        } else {
            db
        };
        intersect_pair_exec(a, b, Ghost(bound))
    }

    /// Total, panic-free canonical intersection of a non-empty sequence
    /// `(first, rest)` (`VS-SELF-02`, `ARC-L2-02`).
    #[expect(
        clippy::semicolon_if_nothing_returned,
        reason = "Verus proof block syntax forbids trailing semicolon"
    )]
    #[must_use]
    pub fn intersect_nonempty(first: Self, rest: Vec<Self>) -> (out: Self)
        ensures
            out.model() == spec_schema_intersect_nonempty(first.model(), rest.model()),
            forall|v: SpecSchemaValue| #[trigger]
                out.model().denotes(v) <==> (first.model().denotes(v) && forall|i: int|
                    0 <= i < rest.model().len() ==> (#[trigger] rest.model()[i]).denotes(v)),
    {
        let ghost first_m = first.model();
        let ghost rest_m = rest.model();
        let ghost total = rest_m.len();
        let mut acc = first;
        let mut rem = rest;
        rem.reverse();
        let ghost mut processed: int = 0;
        proof {
            assert(rest_m.skip(0) =~= rest_m);
        }
        while !rem.is_empty()
            invariant
                total == rest_m.len(),
                0 <= processed <= total,
                processed + rem@.len() == total,
                forall|k: int|
                    0 <= k < rem@.len() ==> (#[trigger] rem@[k]).model() == rest_m[total - 1 - k],
                spec_schema_intersect_nonempty(first_m, rest_m) == spec_schema_intersect_nonempty(
                    acc.model(),
                    rest_m.skip(processed),
                ),
                forall|v: SpecSchemaValue| #[trigger]
                    acc.model().denotes(v) <==> (first_m.denotes(v) && forall|k: int|
                        0 <= k < processed ==> (#[trigger] rest_m[k]).denotes(v)),
            decreases rem@.len(),
        {
            let next = crate::kernel::unwrap_proved_some(rem.pop());
            proof {
                let tail = rest_m.skip(processed);
                assert(tail.len() > 0);
                assert(tail[0] == rest_m[processed]);
                assert(tail.skip(1) =~= rest_m.skip(processed + 1));
                assert(next.model() == rest_m[processed]);
            }
            acc = Self::intersect(acc, next);
            proof {
                assert forall|v: SpecSchemaValue| #[trigger]
                    acc.model().denotes(v) <==> (first_m.denotes(v) && forall|k: int|
                        0 <= k < processed + 1 ==> (#[trigger] rest_m[k]).denotes(v)) by {
                    if acc.model().denotes(v) {
                        assert forall|k: int| 0 <= k < processed + 1 implies (
                        #[trigger] rest_m[k]).denotes(v) by {
                            if k == processed {
                                assert(rest_m[k] == next.model());
                            }
                        };
                    }
                    if first_m.denotes(v) && forall|k: int|
                        0 <= k < processed + 1 ==> (#[trigger] rest_m[k]).denotes(v) {
                        assert(rest_m[processed].denotes(v));
                        assert(next.model().denotes(v));
                    }
                };
                processed = processed + 1;
            }
        }
        proof {
            assert(processed == total);
            assert(rest_m.skip(processed).len() == 0);
        }
        acc
    }

    /// Fallible n-ary intersection over a `Vec<Schema>`: returns `None` iff
    /// `members` is empty (since the universal set `⊤` is not a schema node),
    /// and `Some(s)` (including `Some(Schema::empty())` for disjoint operands)
    /// otherwise.
    #[must_use]
    pub fn intersect_many(mut members: Vec<Self>) -> (out: Option<Self>)
        ensures
            out.model() == spec_schema_intersect_many(members.model()),
            out.is_some() <==> members.model().len() >= 1,
            match out {
                Some(s) => forall|v: SpecSchemaValue| #[trigger]
                    s.model().denotes(v) <==> forall|i: int|
                        0 <= i < members.model().len() ==> (#[trigger] members.model()[i]).denotes(
                            v,
                        ),
                None => members.model().len() == 0,
            },
    {
        let ghost orig = members.model();
        if members.is_empty() {
            return None;
        }
        let first = members.remove(0);
        let ghost rest_m = members.model();
        proof {
            assert(first.model() == orig[0]);
            assert(rest_m =~= orig.skip(1));
        }
        let s = Self::intersect_nonempty(first, members);
        proof {
            assert forall|v: SpecSchemaValue|
                s.model().denotes(v) <==> forall|i: int|
                    0 <= i < orig.len() ==> (#[trigger] orig[i]).denotes(v) by {
                if s.model().denotes(v) {
                    assert forall|i: int| 0 <= i < orig.len() implies (#[trigger] orig[i]).denotes(
                        v,
                    ) by {
                        if i == 0 {
                            assert(orig[0] == first.model());
                        } else {
                            assert(rest_m[i - 1] == orig[i]);
                        }
                    };
                }
                if forall|i: int| 0 <= i < orig.len() ==> (#[trigger] orig[i]).denotes(v) {
                    assert(orig[0].denotes(v));
                    assert forall|i: int| 0 <= i < rest_m.len() implies (
                    #[trigger] rest_m[i]).denotes(v) by {
                        assert(orig[i + 1] == rest_m[i]);
                    };
                }
            };
        }
        Some(s)
    }

    /// Borrowed read-only view of the canonical root node (`ARC-L2-02`).
    #[expect(
        clippy::manual_map,
        clippy::option_if_let_else,
        reason = "Verus model proof uses explicit Option match rather than closure combinator"
    )]
    #[inline]
    #[must_use]
    pub fn view(&self) -> (v: SchemaView<'_>)
        ensures
            match (&v, self.model()) {
                (SchemaView::Empty, SpecSchema::Empty) => true,
                (SchemaView::Interval(iv), SpecSchema::Interval(m)) => iv.model() == m,
                (
                    SchemaView::Str { len, unit, alphabet, first },
                    SpecSchema::Str { len: ml, unit: mu, alphabet: ma, first: mf },
                ) => len.model() == ml && *unit == mu && alphabet.model() == ma && match (
                    first,
                    mf,
                ) {
                    (Some(f), Some(m_f)) => f.model() == m_f,
                    (None, None) => true,
                    _ => false,
                },
                (SchemaView::Regex(p), SpecSchema::Regex(mp)) => p@ == mp,
                (SchemaView::Enumerated(ls), SpecSchema::Enumerated(mls)) => ls.model() == mls,
                (
                    SchemaView::Collection { len, element, sorted, unique },
                    SpecSchema::Collection { len: ml, element: mel, sorted: ms, unique: mu },
                ) => len.model() == ml && *sorted == ms && *unique == mu && match (element, mel) {
                    (Some(e), Some(me)) => e.model() == *me,
                    (None, None) => true,
                    _ => false,
                },
                (SchemaView::Union(bl), SpecSchema::Union(mbs)) => bl.spec_kind()
                    == BranchKind::Union && bl.spec_items_model() == mbs,
                (SchemaView::Intersection(bl), SpecSchema::Intersection(mbs)) => bl.spec_kind()
                    == BranchKind::Intersection && bl.spec_items_model() == mbs,
                (
                    SchemaView::Canonicalized { morphism, inner },
                    SpecSchema::Canonicalized { morphism: mm, inner: mi },
                ) => *morphism == mm && inner.model() == *mi,
                _ => false,
            },
    {
        proof {
            use_type_invariant(self);
        }
        match &self.node {
            SchemaNode::Empty => SchemaView::Empty,
            SchemaNode::Interval(iv) => SchemaView::Interval(*iv),
            SchemaNode::Str { len, unit, alphabet, first } => {
                let first_ref = match first {
                    Some(cs) => Some(cs),
                    None => None,
                };
                SchemaView::Str { len: *len, unit: *unit, alphabet, first: first_ref }
            },
            SchemaNode::Regex(pat) => SchemaView::Regex(pat),
            SchemaNode::Enumerated(ls) => SchemaView::Enumerated(ls),
            SchemaNode::Collection { len, element, sorted, unique } => {
                let el_ref = match element {
                    Some(el) => Some(&**el),
                    None => None,
                };
                proof {
                    match (el_ref, spec_opt_box_schema_model(*element)) {
                        (Some(e), Some(me)) => assert(e.model() == *me),
                        (None, None) => {},
                        _ => assert(false),
                    }
                }
                SchemaView::Collection {
                    len: *len,
                    element: el_ref,
                    sorted: *sorted,
                    unique: *unique,
                }
            },
            SchemaNode::Union(bl) => SchemaView::Union(bl),
            SchemaNode::Intersection(bl) => SchemaView::Intersection(bl),
            SchemaNode::Canonicalized { morphism, inner } => {
                SchemaView::Canonicalized { morphism: *morphism, inner }
            },
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 7. `SchemaValue`, `SchemaRule` (verbatim `ARC-L2-02`), `SchemaInterval`,
//    and `SchemaChar`
// ═════════════════════════════════════════════════════════════════════════════
/// Carrier projection into the well-typed schema value universe (`ARC-L2-02`).
pub trait SchemaValue: StableModel {
    /// Embed a logical carrier model into [`SpecSchemaValue`].
    spec fn to_schema_val(v: Self::M) -> SpecSchemaValue;

    /// Carrier-intrinsic domain predicate satisfied by every runtime value of
    /// `Self` (for example `i128::MIN <= v <= i128::MAX` for integer carriers,
    /// `encode_utf8(v).len() <= usize::MAX` for strings, and
    /// `v.len() <= usize::MAX` with elementwise domain membership for vectors).
    open spec fn spec_in_domain(_v: Self::M) -> bool {
        true
    }
}

/// Verified schema reflection contract (`VS-SCH-01`, `ARC-L2-02`).
pub trait SchemaRule<T: SchemaValue + 'static>: SpecRule<T> {
    /// Canonical specification schema for this rule.
    spec fn spec_schema() -> SpecSchema;

    /// Executable canonical schema matching `Self::spec_schema`.
    fn schema() -> (s: Schema)
        requires
            Self::rule_wf(),
        ensures
            s.model() == Self::spec_schema(),
    ;

    /// Machine-checked equivalence replacing external Lean export (`VS-SCH-01`).
    proof fn lemma_schema_exact(v: T::M)
        requires
            Self::rule_wf(),
            T::spec_in_domain(v),
        ensures
            Self::spec_schema().denotes(T::to_schema_val(v)) <==> Self::spec_carried(v),
    ;
}

/// A [`SchemaRule`] whose carried set is one plain integer interval
/// (`IntScalarKind::Integer`), feeding `Not`/`Xor` complement schemas
/// (`ARC-L2-02`, `ARC-MIG-01`).
pub trait SchemaInterval<T: SchemaValue + 'static>: SchemaRule<T> {
    /// Abstract inclusive integer endpoints (`None` = unbounded at that end).
    spec fn spec_interval_bounds() -> (Option<int>, Option<int>);

    /// Executable inclusive integer endpoints matching `Self::spec_interval_bounds`.
    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>))
        requires
            Self::rule_wf(),
        ensures
            spec_opt_i128_model(bounds.0) == Self::spec_interval_bounds().0,
            spec_opt_i128_model(bounds.1) == Self::spec_interval_bounds().1,
            match (bounds.0, bounds.1) {
                (Some(lo), Some(hi)) => lo <= hi,
                _ => true,
            },
    ;

    /// Structural link proving `Self::spec_schema()` equals the
    /// `IntScalarKind::Integer` interval over `Self::spec_interval_bounds()`.
    proof fn lemma_interval_schema()
        requires
            Self::rule_wf(),
        ensures
            Self::spec_schema() == SpecSchema::Interval(
                SpecScalarInterval::Int(
                    SpecIntInterval {
                        kind: IntScalarKind::Integer,
                        lo: Self::spec_interval_bounds().0,
                        hi: Self::spec_interval_bounds().1,
                    },
                ),
            ),
    ;
}

/// Build the `IntScalarKind::Integer` [`Schema`] directly from a
/// [`SchemaInterval`] rule's endpoints.
///
/// Inverted `(Some(lo), Some(hi))` bounds (`lo > hi`) collapse to
/// [`Schema::empty`] so `I_repr = ∅` and `SpecSchema::is_canonical` hold
/// unconditionally even in non-Verus callers.
#[must_use]
pub const fn integer_interval_from_bounds(bounds: (Option<i128>, Option<i128>)) -> (s: Schema)
    ensures
        match (bounds.0, bounds.1) {
            (Some(lo), Some(hi)) if lo > hi => s.model() == SpecSchema::Empty,
            _ => s.model() == SpecSchema::Interval(
                SpecScalarInterval::Int(
                    SpecIntInterval {
                        kind: IntScalarKind::Integer,
                        lo: spec_opt_i128_model(bounds.0),
                        hi: spec_opt_i128_model(bounds.1),
                    },
                ),
            ),
        },
{
    match IntInterval::try_new(IntScalarKind::Integer, bounds.0, bounds.1) {
        Ok(iv) => Schema::interval(ScalarInterval::Int(iv)),
        Err(_) => Schema::empty(),
    }
}

/// Build an `IntScalarKind::Duration` [`Schema`] directly from statically
/// proved nanosecond bounds (`lo <= hi`).
#[must_use]
pub(crate) const fn duration_interval_from_bounds(bounds: (Option<i128>, Option<i128>)) -> (s:
    Schema)
    requires
        match (bounds.0, bounds.1) {
            (Some(lo), Some(hi)) => lo <= hi,
            _ => true,
        },
    ensures
        s.model() == SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Duration,
                    lo: spec_opt_i128_model(bounds.0),
                    hi: spec_opt_i128_model(bounds.1),
                },
            ),
        ),
{
    Schema::interval(
        ScalarInterval::Int(
            IntInterval { kind: IntScalarKind::Duration, lo: bounds.0, hi: bounds.1 },
        ),
    )
}

/// A [`CharPredicate`] whose admitted scalar set is expressible as an optional
/// canonical [`CharSet`] with machine-checked exactness (`ARC-L2-02`,
/// `ARC-MIG-01`).
///
/// Returns `None` iff no Unicode scalar matches `Self` (for example
/// `CharExcept<AsciiDigit, AsciiDigit>`), preserving [`CharSet`]'s strict
/// non-emptiness invariant (`I_repr = ∅`) while keeping set-difference
/// predicates total and panic-free.
pub trait SchemaChar: CharPredicate {
    /// Optional canonical sequence of strictly separated `(char, char)` ranges
    /// (`None` denotes the empty character set `∅`).
    spec fn spec_char_set() -> Option<Seq<(char, char)>>;

    /// Executable optional canonical [`CharSet`] matching `Self::spec_char_set`.
    fn char_set() -> (cs: Option<CharSet>)
        ensures
            cs.model() == Self::spec_char_set(),
            match cs {
                Some(c) => spec_canonical_ranges(c.model()),
                None => true,
            },
    ;

    /// Machine-checked exactness and canonicality: `Self::spec_char_set()` is
    /// canonical when `Some` and contains `c` iff `Self::spec_matches(c)`.
    proof fn lemma_char_set_exact(c: char)
        ensures
            match Self::spec_char_set() {
                Some(rs) => spec_canonical_ranges(rs) && (spec_ranges_contains(rs, c)
                    <==> Self::spec_matches(c)),
                None => !Self::spec_matches(c),
            },
    ;
}

// ─── Built-in `SchemaValue` implementations ──────────────────────────────────
impl SchemaValue for NonZeroUsize {
    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
        SpecSchemaValue::Int(v)
    }

    open spec fn spec_in_domain(v: int) -> bool {
        1 <= v && v <= usize::MAX as int
    }
}

impl SchemaValue for Duration {
    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
        SpecSchemaValue::Duration(v)
    }

    open spec fn spec_in_domain(v: int) -> bool {
        0 <= v && v <= crate::primitive::duration::DURATION_MAX_NANOS as int
    }
}

impl SchemaValue for f64 {
    open spec fn to_schema_val(v: u64) -> SpecSchemaValue {
        SpecSchemaValue::Float(v)
    }
}

impl SchemaValue for char {
    open spec fn to_schema_val(v: char) -> SpecSchemaValue {
        SpecSchemaValue::Char(v)
    }
}

impl SchemaValue for String {
    open spec fn to_schema_val(v: Seq<char>) -> SpecSchemaValue {
        SpecSchemaValue::Str(v)
    }

    open spec fn spec_in_domain(v: Seq<char>) -> bool {
        encode_utf8(v).len() <= usize::MAX as int
    }
}

impl SchemaValue for &str {
    open spec fn to_schema_val(v: Seq<char>) -> SpecSchemaValue {
        SpecSchemaValue::Str(v)
    }

    open spec fn spec_in_domain(v: Seq<char>) -> bool {
        encode_utf8(v).len() <= usize::MAX as int
    }
}

impl SchemaValue for Box<str> {
    open spec fn to_schema_val(v: Seq<char>) -> SpecSchemaValue {
        SpecSchemaValue::Str(v)
    }

    open spec fn spec_in_domain(v: Seq<char>) -> bool {
        encode_utf8(v).len() <= usize::MAX as int
    }
}

impl SchemaValue for Cow<'_, str> {
    open spec fn to_schema_val(v: Seq<char>) -> SpecSchemaValue {
        SpecSchemaValue::Str(v)
    }

    open spec fn spec_in_domain(v: Seq<char>) -> bool {
        encode_utf8(v).len() <= usize::MAX as int
    }
}

impl<T: SchemaValue> SchemaValue for Vec<T> {
    open spec fn to_schema_val(v: Seq<T::M>) -> SpecSchemaValue {
        SpecSchemaValue::Collection(Seq::new(v.len(), |i: int| T::to_schema_val(v[i])))
    }

    open spec fn spec_in_domain(v: Seq<T::M>) -> bool {
        v.len() <= usize::MAX as int && forall|i: int|
            0 <= i < v.len() ==> T::spec_in_domain(#[trigger] v[i])
    }
}

impl<T: SchemaValue, R: SpecRule<T>> SchemaValue for Refined<T, R> {
    open spec fn to_schema_val(v: T::M) -> SpecSchemaValue {
        T::to_schema_val(v)
    }

    open spec fn spec_in_domain(v: T::M) -> bool {
        T::spec_in_domain(v)
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 8. Canonical Normal-Form Preservation & Algebraic Idempotence
// ═════════════════════════════════════════════════════════════════════════════
/// Smart constructor canonical preservation for integer-regime intervals.
pub proof fn lemma_spec_int_interval_canonical(
    kind: IntScalarKind,
    lo: Option<int>,
    hi: Option<int>,
)
    requires
        match (lo, hi) {
            (Some(l), Some(h)) => l <= h,
            _ => true,
        },
    ensures
        SpecSchema::Interval(
            SpecScalarInterval::Int(SpecIntInterval { kind, lo, hi }),
        ).is_canonical(),
{
    reveal(SpecSchema::is_canonical);
}

/// Smart constructor canonical preservation for per-endpoint reduced decimal intervals.
pub proof fn lemma_spec_decimal_interval_canonical(
    lo: Option<SpecDecimalBound>,
    hi: Option<SpecDecimalBound>,
)
    requires
        spec_decimal_interval_valid(lo, hi),
    ensures
        SpecSchema::Interval(
            SpecScalarInterval::Decimal(SpecDecimalInterval { lo, hi }),
        ).is_canonical(),
{
    reveal(SpecSchema::is_canonical);
}

/// Smart constructor canonical preservation for [`spec_string`].
pub proof fn lemma_spec_string_canonical(
    len: (int, int),
    unit: LenUnit,
    alphabet: Seq<(char, char)>,
    first: Option<Seq<(char, char)>>,
)
    requires
        0 <= len.0 <= len.1,
        spec_canonical_ranges(alphabet),
        match first {
            Some(f) => spec_canonical_ranges(f),
            None => true,
        },
    ensures
        spec_string(len, unit, alphabet, first).is_canonical(),
        !matches!(spec_string(len, unit, alphabet, first), SpecSchema::Intersection(_)),
        spec_collection_depth(spec_string(len, unit, alphabet, first)) == 0,
{
    reveal(SpecSchema::is_canonical);
    reveal(spec_fuse_str_schemas);
    let full = seq![('\0', '\u{10FFFF}')];
    assert(spec_canonical_ranges(full)) by {
        assert(full.len() == 1);
        assert(CharRange::spec_admits(full[0]));
        assert(spec_strictly_separated_ranges(full));
    };
    if len.1 > 0 {
        if let Some(f) = first {
            lemma_spec_ranges_intersect_raw_props(f, alphabet);
        }
    }
}

/// Smart constructor canonical preservation for [`spec_collection`].
pub proof fn lemma_spec_collection_canonical(
    len: (int, int),
    element: Option<Box<SpecSchema>>,
    sorted: bool,
    unique: bool,
)
    requires
        0 <= len.0 <= len.1,
        match element {
            Some(el) => el.is_canonical(),
            None => true,
        },
    ensures
        spec_collection(len, element, sorted, unique).is_canonical(),
{
    reveal(SpecSchema::is_canonical);
}

/// Smart constructor canonical preservation for [`spec_canonicalized`].
pub proof fn lemma_spec_canonicalized_canonical(morphism: Morphism, inner: SpecSchema)
    requires
        inner.is_canonical(),
    ensures
        spec_canonicalized(morphism, inner).is_canonical(),
{
    reveal(SpecSchema::is_canonical);
}

proof fn lemma_spec_union_push_canonical(acc: Seq<SpecSchema>, item: SpecSchema)
    requires
        item.is_canonical(),
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(BranchKind::Union, #[trigger] acc[k]),
        forall|k: int| 0 <= k < acc.len() ==> (#[trigger] acc[k]).is_canonical(),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
    ensures
        ({
            let out = spec_union_push(acc, item);
            &&& forall|k: int|
                0 <= k < out.len() ==> spec_branch_child_allowed(
                    BranchKind::Union,
                    #[trigger] out[k],
                )
            &&& forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).is_canonical()
            &&& forall|k: int|
                0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
        }),
    decreases item, 1nat,
{
    reveal_with_fuel(spec_union_push, 2);
    match item {
        SpecSchema::Empty => {
            assert(spec_union_push(acc, item) == acc);
        },
        SpecSchema::Union(xs) => {
            reveal(SpecSchema::is_canonical);
            lemma_spec_union_fold_canonical(acc, xs);
            assert(spec_union_push(acc, item) == spec_union_fold(acc, xs));
        },
        _ => {
            lemma_spec_insert_schema_sorted(acc, item, BranchKind::Union);
            let out = spec_insert_schema_sorted(acc, item);
            lemma_insert_preserves_canonical(acc, out, item);
            assert(spec_union_push(acc, item) == out);
        },
    }
}

proof fn lemma_spec_union_fold_canonical(acc: Seq<SpecSchema>, items: Seq<SpecSchema>)
    requires
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(BranchKind::Union, #[trigger] acc[k]),
        forall|k: int| 0 <= k < acc.len() ==> (#[trigger] acc[k]).is_canonical(),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        forall|k: int| 0 <= k < items.len() ==> (#[trigger] items[k]).is_canonical(),
    ensures
        ({
            let out = spec_union_fold(acc, items);
            &&& forall|k: int|
                0 <= k < out.len() ==> spec_branch_child_allowed(
                    BranchKind::Union,
                    #[trigger] out[k],
                )
            &&& forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).is_canonical()
            &&& forall|k: int|
                0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
        }),
    decreases items, 0nat,
{
    reveal_with_fuel(spec_union_fold, 2);
    if items.len() > 0 {
        let mid = spec_union_push(acc, items[0]);
        lemma_spec_union_push_canonical(acc, items[0]);
        let tail = items.skip(1);
        assert forall|k: int| 0 <= k < tail.len() implies (#[trigger] tail[k]).is_canonical() by {
            assert(tail[k] == items[k + 1]);
        };
        lemma_spec_union_fold_canonical(mid, tail);
        assert(spec_union_fold(acc, items) == spec_union_fold(mid, tail));
    } else {
        assert(spec_union_fold(acc, items) == acc);
    }
}

/// Smart constructor canonical preservation for [`spec_schema_union`].
pub proof fn lemma_spec_schema_union_canonical(items: Seq<SpecSchema>)
    requires
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]).is_canonical(),
    ensures
        spec_schema_union(items).is_canonical(),
{
    let empty = Seq::<SpecSchema>::empty();
    lemma_spec_union_fold_canonical(empty, items);
    reveal(SpecSchema::is_canonical);
}

proof fn lemma_spec_int_interval_intersect_valid(a: SpecIntInterval, b: SpecIntInterval)
    requires
        spec_int_interval_valid(a.lo, a.hi),
        spec_int_interval_valid(b.lo, b.hi),
    ensures
        match spec_int_interval_intersect(a, b) {
            Some(iv) => spec_int_interval_valid(iv.lo, iv.hi),
            None => true,
        },
{
}

proof fn lemma_spec_float_interval_intersect_valid(a: SpecFloatInterval, b: SpecFloatInterval)
    requires
        spec_float_interval_valid(a.lo, a.hi),
        spec_float_interval_valid(b.lo, b.hi),
    ensures
        match spec_float_interval_intersect(a, b) {
            Some(iv) => spec_float_interval_valid(iv.lo, iv.hi),
            None => true,
        },
{
}

proof fn lemma_spec_labelset_intersect_seq_valid(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    requires
        forall|k: int| 0 <= k < a.len() - 1 ==> spec_str_lt(#[trigger] a[k], a[k + 1]),
    ensures
        ({
            let out = spec_labelset_intersect_seq(a, b);
            &&& forall|k: int| 0 <= k < out.len() - 1 ==> spec_str_lt(#[trigger] out[k], out[k + 1])
            &&& (out.len() > 0 ==> (a.len() > 0 && (a[0] == out[0] || spec_str_lt(a[0], out[0]))))
        }),
    decreases a.len(),
{
    if a.len() > 0 {
        let tail = a.skip(1);
        assert forall|k: int| 0 <= k < tail.len() - 1 implies spec_str_lt(
            #[trigger] tail[k],
            tail[k + 1],
        ) by {
            assert(tail[k] == a[k + 1] && tail[k + 1] == a[k + 2]);
        };
        lemma_spec_labelset_intersect_seq_valid(tail, b);
        let rest = spec_labelset_intersect_seq(tail, b);
        if rest.len() > 0 {
            assert(tail.len() > 0);
            assert(tail[0] == a[1]);
            assert(spec_str_lt(a[0], a[1]));
            if tail[0] != rest[0] {
                lemma_str_lt_transitive(a[0], tail[0], rest[0]);
            }
            assert(spec_str_lt(a[0], rest[0]));
        }
        if spec_labels_contains(b, a[0]) {
            let out = seq![a[0]] + rest;
            assert forall|k: int| 0 <= k < out.len() - 1 implies spec_str_lt(
                #[trigger] out[k],
                out[k + 1],
            ) by {
                if k == 0 {
                    assert(out[0] == a[0] && out[1] == rest[0]);
                } else {
                    assert(out[k] == rest[k - 1] && out[k + 1] == rest[k]);
                }
            };
        }
    }
}

proof fn lemma_spec_fuse_str_schemas_canonical(
    l1: (int, int),
    u: LenUnit,
    a1: Seq<(char, char)>,
    f1: Option<Seq<(char, char)>>,
    l2: (int, int),
    a2: Seq<(char, char)>,
    f2: Option<Seq<(char, char)>>,
)
    requires
        0 <= l1.0 <= l1.1,
        0 <= l2.0 <= l2.1,
        spec_canonical_ranges(a1),
        spec_canonical_ranges(a2),
        match f1 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        },
        match f2 {
            Some(c) => spec_canonical_ranges(c),
            None => true,
        },
    ensures
        spec_fuse_str_schemas(l1, u, a1, f1, l2, a2, f2).is_canonical(),
        !matches!(spec_fuse_str_schemas(l1, u, a1, f1, l2, a2, f2), SpecSchema::Intersection(_)),
        spec_collection_depth(spec_fuse_str_schemas(l1, u, a1, f1, l2, a2, f2)) == 0,
{
    reveal(SpecSchema::is_canonical);
    reveal(spec_fuse_str_schemas);
    let full = seq![('\0', '\u{10FFFF}')];
    assert(spec_canonical_ranges(full)) by {
        assert(full.len() == 1);
        assert(CharRange::spec_admits(full[0]));
        assert(spec_strictly_separated_ranges(full));
    };
    if let Some(len) = LenBound::spec_intersect(l1, l2) {
        lemma_spec_ranges_intersect_raw_props(a1, a2);
        if let Some(alpha) = spec_charset_intersect(a1, a2) {
            match (f1, f2) {
                (None, None) => lemma_spec_string_canonical(len, u, alpha, None),
                (Some(cs), None) | (None, Some(cs)) => {
                    lemma_spec_string_canonical(len, u, alpha, Some(cs));
                },
                (Some(c1), Some(c2)) => {
                    lemma_spec_ranges_intersect_raw_props(c1, c2);
                    if let Some(c12) = spec_charset_intersect(c1, c2) {
                        lemma_spec_string_canonical(len, u, alpha, Some(c12));
                    }
                },
            }
        }
    }
}

proof fn lemma_spec_fuse_two_schemas_canonical(a: SpecSchema, b: SpecSchema, depth_bound: nat)
    requires
        a.is_canonical(),
        b.is_canonical(),
        spec_collection_depth(a) <= depth_bound,
        spec_collection_depth(b) <= depth_bound,
    ensures
        match spec_fuse_two_schemas(a, b, depth_bound) {
            SpecSchemaFuseOutcome::Fused(s) => {
                &&& s.is_canonical()
                &&& spec_branch_child_allowed(BranchKind::Intersection, s)
                &&& spec_collection_depth(s) <= depth_bound
            },
            _ => true,
        },
    decreases depth_bound, 0nat, 0nat, 0nat,
{
    reveal(SpecSchema::is_canonical);
    match (a, b) {
        (
            SpecSchema::Interval(SpecScalarInterval::Int(i1)),
            SpecSchema::Interval(SpecScalarInterval::Int(i2)),
        ) => {
            lemma_spec_int_interval_intersect_valid(i1, i2);
        },
        (
            SpecSchema::Interval(SpecScalarInterval::Float(f1)),
            SpecSchema::Interval(SpecScalarInterval::Float(f2)),
        ) => {
            lemma_spec_float_interval_intersect_valid(f1, f2);
        },
        (
            SpecSchema::Interval(SpecScalarInterval::Decimal(d1)),
            SpecSchema::Interval(SpecScalarInterval::Decimal(d2)),
        ) => {
            lemma_spec_decimal_interval_intersect_valid(d1, d2);
        },
        (SpecSchema::Enumerated(l1), SpecSchema::Enumerated(l2)) => {
            lemma_spec_labelset_intersect_seq_valid(l1, l2);
        },
        (
            SpecSchema::Str { len: l1, unit: u1, alphabet: a1, first: f1 },
            SpecSchema::Str { len: l2, unit: u2, alphabet: a2, first: f2 },
        ) => {
            if u1 == u2 {
                lemma_spec_fuse_str_schemas_canonical(l1, u1, a1, f1, l2, a2, f2);
            } else {
                let full = seq![('\0', '\u{10FFFF}')];
                assert(spec_canonical_ranges(full)) by {
                    assert(full.len() == 1);
                    assert(CharRange::spec_admits(full[0]));
                    assert(spec_strictly_separated_ranges(full));
                };
                lemma_spec_fuse_str_schemas_canonical(l1, LenUnit::Chars, a1, f1, l2, a2, f2);
            }
        },
        (
            SpecSchema::Collection { len: l1, element: e1, sorted: s1, unique: u1 },
            SpecSchema::Collection { len: l2, element: e2, sorted: s2, unique: u2 },
        ) => {
            if let Some(len) = LenBound::spec_intersect(l1, l2) {
                let sorted = s1 || s2;
                let unique = u1 || u2;
                match (e1, e2) {
                    (None, None) => {
                        lemma_spec_collection_canonical(len, None, sorted, unique);
                    },
                    (Some(el), None) | (None, Some(el)) => {
                        lemma_spec_collection_canonical(len, Some(el), sorted, unique);
                    },
                    (Some(el1), Some(el2)) => {
                        let d1 = spec_collection_depth(*el1);
                        let d2 = spec_collection_depth(*el2);
                        let el_bound = if d1 >= d2 {
                            d1
                        } else {
                            d2
                        };
                        if el_bound < depth_bound {
                            lemma_spec_intersect_pair_canonical(*el1, *el2, el_bound);
                            let fused_el = spec_intersect_pair(*el1, *el2, el_bound);
                            lemma_spec_collection_canonical(
                                len,
                                Some(Box::new(fused_el)),
                                sorted,
                                unique,
                            );
                        }
                    },
                }
            }
        },
        _ => {},
    }
}

proof fn lemma_spec_intersect_push_atomic_scan_canonical(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    j: int,
    depth_bound: nat,
)
    requires
        0 <= j <= acc.len(),
        spec_branch_child_allowed(BranchKind::Intersection, item),
        item.is_canonical(),
        spec_collection_depth(item) <= depth_bound,
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] acc[k],
            ),
        forall|k: int| 0 <= k < acc.len() ==> (#[trigger] acc[k]).is_canonical(),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        forall|k: int|
            0 <= k < acc.len() ==> spec_collection_depth(#[trigger] acc[k]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < acc.len() ==> spec_schemas_incompatible(
                #[trigger] acc[p],
                #[trigger] acc[q],
            ),
        forall|k: int| 0 <= k < j ==> spec_schemas_incompatible(#[trigger] acc[k], item),
    ensures
        match spec_intersect_push_atomic_scan(acc, item, j, depth_bound) {
            None => true,
            Some(out) => {
                &&& out.len() >= 1
                &&& forall|k: int|
                    0 <= k < out.len() ==> spec_branch_child_allowed(
                        BranchKind::Intersection,
                        #[trigger] out[k],
                    )
                &&& forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).is_canonical()
                &&& forall|k: int|
                    0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
                &&& forall|k: int|
                    0 <= k < out.len() ==> spec_collection_depth(#[trigger] out[k]) <= depth_bound
                &&& forall|p: int, q: int|
                    0 <= p < q < out.len() ==> spec_schemas_incompatible(
                        #[trigger] out[p],
                        #[trigger] out[q],
                    )
            },
        },
    decreases depth_bound, 1nat, acc.len(), (acc.len() - j) as nat,
{
    if j >= acc.len() {
        let out = spec_insert_schema_sorted(acc, item);
        lemma_spec_insert_schema_sorted(acc, item, BranchKind::Intersection);
        lemma_insert_preserves_canonical(acc, out, item);
        lemma_insert_preserves_depth(acc, out, item, depth_bound);
        lemma_insert_preserves_incompatible(acc, out, item);
    } else {
        lemma_spec_fuse_two_schemas_canonical(acc[j], item, depth_bound);
        match spec_fuse_two_schemas(acc[j], item, depth_bound) {
            SpecSchemaFuseOutcome::Incompatible => {
                lemma_fuse_two_schemas_incompatible_iff(acc[j], item, depth_bound);
                lemma_spec_intersect_push_atomic_scan_canonical(acc, item, j + 1, depth_bound);
            },
            SpecSchemaFuseOutcome::Disjoint => {},
            SpecSchemaFuseOutcome::Fused(fused) => {
                let after_rem = acc.subrange(0, j) + acc.subrange(j + 1, acc.len() as int);
                lemma_remove_at_preserves(acc, after_rem, j, depth_bound);
                lemma_spec_intersect_push_atomic_scan_canonical(after_rem, fused, 0, depth_bound);
            },
        }
    }
}

proof fn lemma_spec_intersect_push_canonical(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    depth_bound: nat,
)
    requires
        item.is_canonical(),
        spec_collection_depth(item) <= depth_bound,
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] acc[k],
            ),
        forall|k: int| 0 <= k < acc.len() ==> (#[trigger] acc[k]).is_canonical(),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        forall|k: int|
            0 <= k < acc.len() ==> spec_collection_depth(#[trigger] acc[k]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < acc.len() ==> spec_schemas_incompatible(
                #[trigger] acc[p],
                #[trigger] acc[q],
            ),
    ensures
        match spec_intersect_push(acc, item, depth_bound) {
            None => true,
            Some(out) => {
                &&& out.len() >= 1
                &&& forall|k: int|
                    0 <= k < out.len() ==> spec_branch_child_allowed(
                        BranchKind::Intersection,
                        #[trigger] out[k],
                    )
                &&& forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).is_canonical()
                &&& forall|k: int|
                    0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
                &&& forall|k: int|
                    0 <= k < out.len() ==> spec_collection_depth(#[trigger] out[k]) <= depth_bound
                &&& forall|p: int, q: int|
                    0 <= p < q < out.len() ==> spec_schemas_incompatible(
                        #[trigger] out[p],
                        #[trigger] out[q],
                    )
            },
        },
    decreases depth_bound, 2nat, spec_schema_size(item), 0nat,
{
    match item {
        SpecSchema::Empty => {},
        SpecSchema::Intersection(xs) => {
            reveal(SpecSchema::is_canonical);
            assert forall|k: int| 0 <= k < xs.len() implies spec_collection_depth(#[trigger] xs[k])
                <= depth_bound by {
                lemma_seq_max_coll_depth_elem(xs, k);
            };
            lemma_spec_intersect_fold_canonical(acc, xs, depth_bound);
        },
        _ => {
            lemma_spec_intersect_push_atomic_scan_canonical(acc, item, 0, depth_bound);
        },
    }
}

proof fn lemma_spec_intersect_fold_canonical(
    acc: Seq<SpecSchema>,
    items: Seq<SpecSchema>,
    depth_bound: nat,
)
    requires
        forall|k: int|
            0 <= k < acc.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] acc[k],
            ),
        forall|k: int| 0 <= k < acc.len() ==> (#[trigger] acc[k]).is_canonical(),
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        forall|k: int|
            0 <= k < acc.len() ==> spec_collection_depth(#[trigger] acc[k]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < acc.len() ==> spec_schemas_incompatible(
                #[trigger] acc[p],
                #[trigger] acc[q],
            ),
        forall|k: int| 0 <= k < items.len() ==> (#[trigger] items[k]).is_canonical(),
        forall|k: int|
            0 <= k < items.len() ==> spec_collection_depth(#[trigger] items[k]) <= depth_bound,
    ensures
        match spec_intersect_fold(acc, items, depth_bound) {
            None => true,
            Some(out) => {
                &&& (items.len() > 0 || acc.len() > 0) ==> out.len() >= 1
                &&& forall|k: int|
                    0 <= k < out.len() ==> spec_branch_child_allowed(
                        BranchKind::Intersection,
                        #[trigger] out[k],
                    )
                &&& forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).is_canonical()
                &&& forall|k: int|
                    0 <= k < out.len() - 1 ==> spec_schema_lt(#[trigger] out[k], out[k + 1])
                &&& forall|k: int|
                    0 <= k < out.len() ==> spec_collection_depth(#[trigger] out[k]) <= depth_bound
                &&& forall|p: int, q: int|
                    0 <= p < q < out.len() ==> spec_schemas_incompatible(
                        #[trigger] out[p],
                        #[trigger] out[q],
                    )
            },
        },
    decreases depth_bound, 2nat, spec_seq_schema_size(items), 1nat,
{
    if items.len() > 0 {
        lemma_spec_intersect_push_canonical(acc, items[0], depth_bound);
        if let Some(mid) = spec_intersect_push(acc, items[0], depth_bound) {
            let tail = items.skip(1);
            assert forall|k: int| 0 <= k < tail.len() implies ((#[trigger] tail[k]).is_canonical()
                && spec_collection_depth(tail[k]) <= depth_bound) by {
                assert(tail[k] == items[k + 1]);
            };
            lemma_spec_intersect_fold_canonical(mid, tail, depth_bound);
        }
    }
}

proof fn lemma_spec_intersect_pair_canonical(a: SpecSchema, b: SpecSchema, depth_bound: nat)
    requires
        a.is_canonical(),
        b.is_canonical(),
        spec_collection_depth(a) <= depth_bound,
        spec_collection_depth(b) <= depth_bound,
    ensures
        spec_intersect_pair(a, b, depth_bound).is_canonical(),
        spec_collection_depth(spec_intersect_pair(a, b, depth_bound)) <= depth_bound,
    decreases depth_bound, 3nat, 0nat, 0nat,
{
    reveal(SpecSchema::is_canonical);
    let empty = Seq::<SpecSchema>::empty();
    lemma_spec_intersect_push_canonical(empty, a, depth_bound);
    if let Some(after_a) = spec_intersect_push(empty, a, depth_bound) {
        lemma_spec_intersect_push_canonical(after_a, b, depth_bound);
        if let Some(acc) = spec_intersect_push(after_a, b, depth_bound) {
            if acc.len() >= 2 {
                lemma_seq_max_coll_depth_bound(acc, depth_bound);
            }
        }
    }
}

/// Smart constructor canonical preservation for [`spec_schema_intersect`].
pub proof fn lemma_spec_schema_intersect_canonical(a: SpecSchema, b: SpecSchema)
    requires
        a.is_canonical(),
        b.is_canonical(),
    ensures
        spec_schema_intersect(a, b).is_canonical(),
{
    let da = spec_collection_depth(a);
    let db = spec_collection_depth(b);
    let bound = if da >= db {
        da
    } else {
        db
    };
    lemma_spec_intersect_pair_canonical(a, b, bound);
}

/// Smart constructor canonical preservation for [`spec_schema_intersect_nonempty`].
pub proof fn lemma_spec_schema_intersect_nonempty_canonical(
    first: SpecSchema,
    rest: Seq<SpecSchema>,
)
    requires
        first.is_canonical(),
        forall|i: int| 0 <= i < rest.len() ==> (#[trigger] rest[i]).is_canonical(),
    ensures
        spec_schema_intersect_nonempty(first, rest).is_canonical(),
    decreases rest.len(),
{
    if rest.len() > 0 {
        lemma_spec_schema_intersect_canonical(first, rest[0]);
        let next = spec_schema_intersect(first, rest[0]);
        let tail = rest.skip(1);
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).is_canonical() by {
            assert(tail[i] == rest[i + 1]);
        };
        lemma_spec_schema_intersect_nonempty_canonical(next, tail);
    }
}

proof fn lemma_schema_lt_asym(a: SpecSchema, b: SpecSchema)
    requires
        spec_schema_lt(a, b),
    ensures
        !spec_schema_lt(b, a),
        a != b,
{
    if spec_schema_lt(b, a) {
        lemma_schema_lt_transitive(a, b, a);
        lemma_schema_lt_irreflexive(a);
    }
    if a == b {
        lemma_schema_lt_irreflexive(a);
    }
}

proof fn lemma_insert_sorted_append_gt(acc: Seq<SpecSchema>, item: SpecSchema)
    requires
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        acc.len() > 0 ==> spec_schema_lt(acc[acc.len() - 1], item),
    ensures
        spec_insert_schema_sorted(acc, item) =~= acc.push(item),
    decreases acc.len(),
{
    if acc.len() > 0 {
        if acc.len() > 1 {
            lemma_schema_seq_strictly_sorted_pairwise(acc, 0, acc.len() - 1);
            lemma_schema_lt_transitive(acc[0], acc[acc.len() - 1], item);
        }
        assert(spec_schema_lt(acc[0], item));
        lemma_schema_lt_asym(acc[0], item);
        let tail = acc.skip(1);
        assert forall|k: int| 0 <= k < tail.len() - 1 implies spec_schema_lt(
            #[trigger] tail[k],
            tail[k + 1],
        ) by {
            assert(tail[k] == acc[k + 1] && tail[k + 1] == acc[k + 2]);
        };
        if tail.len() > 0 {
            assert(tail[tail.len() - 1] == acc[acc.len() - 1]);
        }
        lemma_insert_sorted_append_gt(tail, item);
        assert(spec_insert_schema_sorted(acc, item) =~= seq![acc[0]] + tail.push(item));
    }
}

proof fn lemma_insert_sorted_present(acc: Seq<SpecSchema>, item: SpecSchema)
    requires
        forall|k: int| 0 <= k < acc.len() - 1 ==> spec_schema_lt(#[trigger] acc[k], acc[k + 1]),
        exists|idx: int| 0 <= idx < acc.len() && (#[trigger] acc[idx]) == item,
    ensures
        spec_insert_schema_sorted(acc, item) =~= acc,
    decreases acc.len(),
{
    let idx = choose|idx: int| 0 <= idx < acc.len() && (#[trigger] acc[idx]) == item;
    if idx == 0 {
        assert(acc[0] == item);
        lemma_schema_lt_irreflexive(item);
    } else {
        lemma_schema_seq_strictly_sorted_pairwise(acc, 0, idx);
        assert(spec_schema_lt(acc[0], item));
        lemma_schema_lt_asym(acc[0], item);
        let tail = acc.skip(1);
        assert forall|k: int| 0 <= k < tail.len() - 1 implies spec_schema_lt(
            #[trigger] tail[k],
            tail[k + 1],
        ) by {
            assert(tail[k] == acc[k + 1] && tail[k + 1] == acc[k + 2]);
        };
        assert(tail[idx - 1] == item);
        lemma_insert_sorted_present(tail, item);
        assert(seq![acc[0]] + tail =~= acc);
    }
}

proof fn lemma_insert_sorted_remove_reinsert(xs: Seq<SpecSchema>, idx: int)
    requires
        0 <= idx < xs.len(),
        forall|k: int| 0 <= k < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[k], xs[k + 1]),
    ensures
        spec_insert_schema_sorted(
            xs.subrange(0, idx) + xs.subrange(idx + 1, xs.len() as int),
            xs[idx],
        ) =~= xs,
    decreases idx,
{
    let after = xs.subrange(0, idx) + xs.subrange(idx + 1, xs.len() as int);
    if idx == 0 {
        assert(after =~= xs.skip(1));
        if after.len() > 0 {
            assert(spec_schema_lt(xs[0], after[0]));
            assert(spec_insert_schema_sorted(after, xs[0]) =~= seq![xs[0]] + after);
        }
        assert(spec_insert_schema_sorted(after, xs[0]) =~= xs);
    } else {
        lemma_schema_seq_strictly_sorted_pairwise(xs, 0, idx);
        assert(after[0] == xs[0]);
        assert(spec_schema_lt(after[0], xs[idx]));
        lemma_schema_lt_asym(after[0], xs[idx]);
        let tail = xs.skip(1);
        assert forall|k: int| 0 <= k < tail.len() - 1 implies spec_schema_lt(
            #[trigger] tail[k],
            tail[k + 1],
        ) by {
            assert(tail[k] == xs[k + 1] && tail[k + 1] == xs[k + 2]);
        };
        assert(after.skip(1) =~= tail.subrange(0, idx - 1) + tail.subrange(idx, tail.len() as int));
        assert(tail[idx - 1] == xs[idx]);
        lemma_insert_sorted_remove_reinsert(tail, idx - 1);
        assert(seq![xs[0]] + tail =~= xs);
    }
}

proof fn lemma_union_fold_canonical_branches_init(xs: Seq<SpecSchema>, k: int)
    requires
        0 <= k <= xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> spec_branch_child_allowed(BranchKind::Union, #[trigger] xs[i]),
        forall|i: int| 0 <= i < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[i], xs[i + 1]),
    ensures
        spec_union_fold(xs.take(k), xs.skip(k)) =~= xs,
    decreases xs.len() - k,
{
    if k == xs.len() {
        assert(xs.take(k) =~= xs);
        assert(xs.skip(k).len() == 0);
    } else {
        let prefix = xs.take(k);
        let tail = xs.skip(k);
        assert(tail.len() > 0 && tail[0] == xs[k]);
        assert(tail.skip(1) =~= xs.skip(k + 1));
        assert(spec_branch_child_allowed(BranchKind::Union, xs[k]));
        assert(spec_union_push(prefix, xs[k]) == spec_insert_schema_sorted(prefix, xs[k]));
        assert forall|i: int| 0 <= i < prefix.len() - 1 implies spec_schema_lt(
            #[trigger] prefix[i],
            prefix[i + 1],
        ) by {
            assert(prefix[i] == xs[i] && prefix[i + 1] == xs[i + 1]);
        };
        if prefix.len() > 0 {
            assert(prefix[prefix.len() - 1] == xs[k - 1]);
            assert(spec_schema_lt(xs[k - 1], xs[k]));
        }
        lemma_insert_sorted_append_gt(prefix, xs[k]);
        assert(prefix.push(xs[k]) =~= xs.take(k + 1));
        lemma_union_fold_canonical_branches_init(xs, k + 1);
    }
}

proof fn lemma_union_fold_canonical_branches_self(xs: Seq<SpecSchema>, k: int)
    requires
        0 <= k <= xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> spec_branch_child_allowed(BranchKind::Union, #[trigger] xs[i]),
        forall|i: int| 0 <= i < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[i], xs[i + 1]),
    ensures
        spec_union_fold(xs, xs.skip(k)) =~= xs,
    decreases xs.len() - k,
{
    if k < xs.len() {
        let tail = xs.skip(k);
        assert(tail.len() > 0 && tail[0] == xs[k]);
        assert(tail.skip(1) =~= xs.skip(k + 1));
        assert(spec_branch_child_allowed(BranchKind::Union, xs[k]));
        assert(spec_union_push(xs, xs[k]) == spec_insert_schema_sorted(xs, xs[k]));
        assert(xs[k] == xs[k]);
        lemma_insert_sorted_present(xs, xs[k]);
        lemma_union_fold_canonical_branches_self(xs, k + 1);
    }
}

/// Algebraic idempotence of [`spec_schema_union`] on every canonical schema:
/// `s ∪ s == s`.
pub proof fn lemma_spec_schema_union_idempotent(s: SpecSchema)
    requires
        s.is_canonical(),
    ensures
        spec_schema_union(seq![s, s]) == s,
{
    reveal(SpecSchema::is_canonical);
    reveal_with_fuel(spec_union_fold, 3);
    let pair = seq![s, s];
    let tail1 = pair.skip(1);
    let tail2 = tail1.skip(1);
    assert(pair[0] == s && tail1.len() == 1 && tail1[0] == s && tail2.len() == 0);
    let empty = Seq::<SpecSchema>::empty();
    let mid = spec_union_push(empty, s);
    let fin = spec_union_push(mid, s);
    assert(spec_union_fold(empty, pair) == fin);
    match s {
        SpecSchema::Empty => {
            assert(mid == empty && fin == empty);
        },
        SpecSchema::Union(xs) => {
            assert(xs.take(0) =~= empty && xs.skip(0) =~= xs);
            lemma_union_fold_canonical_branches_init(xs, 0);
            assert(mid =~= xs);
            lemma_union_fold_canonical_branches_self(xs, 0);
            assert(fin =~= xs);
            assert(xs.len() >= 2);
        },
        _ => {
            lemma_schema_lt_irreflexive(s);
            assert(mid =~= seq![s]);
            assert(fin =~= seq![s]);
        },
    }
}

proof fn lemma_int_interval_intersect_self(iv: SpecIntInterval)
    requires
        spec_int_interval_valid(iv.lo, iv.hi),
    ensures
        spec_int_interval_intersect(iv, iv) == Some(iv),
{
}

proof fn lemma_float_interval_intersect_self(fv: SpecFloatInterval)
    requires
        spec_float_interval_valid(fv.lo, fv.hi),
    ensures
        spec_float_interval_intersect(fv, fv) == Some(fv),
{
}

proof fn lemma_labelset_intersect_seq_subseq_self(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    requires
        forall|k: int| 0 <= k < a.len() ==> spec_labels_contains(b, #[trigger] a[k]),
    ensures
        spec_labelset_intersect_seq(a, b) =~= a,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(spec_labels_contains(b, a[0]));
        let tail = a.skip(1);
        assert forall|k: int| 0 <= k < tail.len() implies spec_labels_contains(
            b,
            #[trigger] tail[k],
        ) by {
            assert(tail[k] == a[k + 1]);
        };
        lemma_labelset_intersect_seq_subseq_self(tail, b);
        assert(seq![a[0]] + tail =~= a);
    }
}

proof fn lemma_labelset_intersect_self(ls: Seq<Seq<char>>)
    requires
        spec_label_set_valid(ls),
    ensures
        spec_labelset_intersect(ls, ls) == Some(ls),
{
    assert forall|k: int| 0 <= k < ls.len() implies spec_labels_contains(ls, #[trigger] ls[k]) by {
        assert(0 <= k < ls.len() && ls[k] == ls[k]);
    };
    lemma_labelset_intersect_seq_subseq_self(ls, ls);
    assert(spec_labelset_intersect_seq(ls, ls) =~= ls);
}

proof fn lemma_canonical_ranges_extensional(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        forall|k: int| 0 <= k < a.len() ==> CharRange::spec_admits(#[trigger] a[k]),
        spec_strictly_separated_ranges(a),
        forall|k: int| 0 <= k < b.len() ==> CharRange::spec_admits(#[trigger] b[k]),
        spec_strictly_separated_ranges(b),
        forall|c: char| #[trigger] spec_ranges_contains(a, c) <==> spec_ranges_contains(b, c),
    ensures
        a =~= b,
{
    if a.len() == 0 {
        if b.len() > 0 {
            let c0 = b[0].0;
            assert(b[0].0 <= c0 && c0 <= b[0].1);
            assert(spec_ranges_contains(b, c0));
            assert(spec_ranges_contains(a, c0));
        }
    } else if b.len() == 0 {
        let c0 = a[0].0;
        assert(a[0].0 <= c0 && c0 <= a[0].1);
        assert(spec_ranges_contains(a, c0));
        assert(spec_ranges_contains(b, c0));
    } else {
        lemma_canonical_unique(a, b);
    }
}

proof fn lemma_charset_intersect_subset_eq(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        spec_canonical_ranges(a),
        spec_canonical_ranges(b),
        forall|c: char| #[trigger] spec_ranges_contains(a, c) ==> spec_ranges_contains(b, c),
    ensures
        spec_charset_intersect(a, b) == Some(a),
{
    lemma_spec_ranges_intersect_raw_props(a, b);
    let out = spec_ranges_intersect_raw(a, b);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(out, c) <==> spec_ranges_contains(a, c) by {};
    lemma_canonical_ranges_extensional(out, a);
    assert(out == a);
}

proof fn lemma_intersect_scan_all_incompatible(
    acc: Seq<SpecSchema>,
    item: SpecSchema,
    j: int,
    depth_bound: nat,
)
    requires
        0 <= j <= acc.len(),
        item.is_canonical(),
        spec_collection_depth(item) <= depth_bound,
        forall|k: int| 0 <= k < acc.len() ==> (#[trigger] acc[k]).is_canonical(),
        forall|k: int|
            0 <= k < acc.len() ==> spec_collection_depth(#[trigger] acc[k]) <= depth_bound,
        forall|r: int| j <= r < acc.len() ==> spec_schemas_incompatible(#[trigger] acc[r], item),
    ensures
        spec_intersect_push_atomic_scan(acc, item, j, depth_bound) == Some(
            spec_insert_schema_sorted(acc, item),
        ),
    decreases acc.len() - j,
{
    if j < acc.len() {
        lemma_fuse_two_schemas_incompatible_iff(acc[j], item, depth_bound);
        assert(spec_fuse_two_schemas(acc[j], item, depth_bound)
            == SpecSchemaFuseOutcome::Incompatible);
        lemma_intersect_scan_all_incompatible(acc, item, j + 1, depth_bound);
    }
}

proof fn lemma_intersect_fold_canonical_branches_init(xs: Seq<SpecSchema>, k: int, depth_bound: nat)
    requires
        0 <= k <= xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] xs[i],
            ),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).is_canonical(),
        forall|i: int| 0 <= i < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[i], xs[i + 1]),
        forall|i: int| 0 <= i < xs.len() ==> spec_collection_depth(#[trigger] xs[i]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < xs.len() ==> spec_schemas_incompatible(#[trigger] xs[p], #[trigger] xs[q]),
    ensures
        spec_intersect_fold(xs.take(k), xs.skip(k), depth_bound) == Some(xs),
    decreases xs.len() - k,
{
    if k == xs.len() {
        assert(xs.take(k) =~= xs);
        assert(xs.skip(k).len() == 0);
    } else {
        let prefix = xs.take(k);
        let tail = xs.skip(k);
        assert(tail.len() > 0 && tail[0] == xs[k]);
        assert(tail.skip(1) =~= xs.skip(k + 1));
        assert(spec_branch_child_allowed(BranchKind::Intersection, xs[k]));
        assert(spec_intersect_push(prefix, xs[k], depth_bound) == spec_intersect_push_atomic_scan(
            prefix,
            xs[k],
            0,
            depth_bound,
        ));
        assert forall|r: int| 0 <= r < prefix.len() implies ((#[trigger] prefix[r]).is_canonical()
            && spec_collection_depth(prefix[r]) <= depth_bound && spec_schemas_incompatible(
            prefix[r],
            xs[k],
        )) by {
            assert(prefix[r] == xs[r]);
            assert(0 <= r < k < xs.len());
        };
        lemma_intersect_scan_all_incompatible(prefix, xs[k], 0, depth_bound);
        assert forall|i: int| 0 <= i < prefix.len() - 1 implies spec_schema_lt(
            #[trigger] prefix[i],
            prefix[i + 1],
        ) by {
            assert(prefix[i] == xs[i] && prefix[i + 1] == xs[i + 1]);
        };
        if prefix.len() > 0 {
            assert(prefix[prefix.len() - 1] == xs[k - 1]);
        }
        lemma_insert_sorted_append_gt(prefix, xs[k]);
        assert(prefix.push(xs[k]) =~= xs.take(k + 1));
        lemma_intersect_fold_canonical_branches_init(xs, k + 1, depth_bound);
    }
}

proof fn lemma_fuse_two_schemas_self(s: SpecSchema, depth_bound: nat)
    requires
        s.is_canonical(),
        spec_branch_child_allowed(BranchKind::Intersection, s),
        spec_collection_depth(s) <= depth_bound,
    ensures
        spec_fuse_two_schemas(s, s, depth_bound) == SpecSchemaFuseOutcome::Fused(s)
            || spec_fuse_two_schemas(s, s, depth_bound) == SpecSchemaFuseOutcome::Incompatible,
    decreases depth_bound, 0nat, 0nat,
{
    reveal(SpecSchema::is_canonical);
    match s {
        SpecSchema::Interval(SpecScalarInterval::Int(iv)) => {
            lemma_int_interval_intersect_self(iv);
        },
        SpecSchema::Interval(SpecScalarInterval::Float(fv)) => {
            lemma_float_interval_intersect_self(fv);
        },
        SpecSchema::Interval(SpecScalarInterval::Decimal(dv)) => {
            lemma_decimal_interval_intersect_self(dv);
        },
        SpecSchema::Enumerated(ls) => {
            lemma_labelset_intersect_self(ls);
        },
        SpecSchema::Str { len, unit, alphabet, first } => {
            reveal(spec_fuse_str_schemas);
            lemma_charset_intersect_subset_eq(alphabet, alphabet);
            assert(LenBound::spec_intersect(len, len) == Some(len));
            if len.1 == 0 {
                assert(len == (0, 0));
            }
            if let Some(f) = first {
                lemma_charset_intersect_subset_eq(f, f);
                lemma_charset_intersect_subset_eq(f, alphabet);
            }
            assert(spec_fuse_str_schemas(len, unit, alphabet, first, len, alphabet, first) == s);
        },
        SpecSchema::Collection { len, element, sorted, unique } => {
            assert(LenBound::spec_intersect(len, len) == Some(len));
            if let Some(el) = element {
                let el_bound = spec_collection_depth(*el);
                assert(spec_collection_depth(s) == 1 + el_bound);
                assert(el_bound < depth_bound);
                lemma_spec_intersect_pair_self(*el, el_bound);
                assert(spec_intersect_pair(*el, *el, el_bound) == *el);
                assert(spec_collection(len, Some(Box::new(*el)), sorted, unique) == s);
            } else {
                assert(spec_collection(len, None, sorted, unique) == s);
            }
        },
        SpecSchema::Regex(_) | SpecSchema::Canonicalized { .. } | SpecSchema::Union(_) => {},
        SpecSchema::Empty | SpecSchema::Intersection(_) => {},
    }
}

proof fn lemma_intersect_scan_branch_self(xs: Seq<SpecSchema>, idx: int, j: int, depth_bound: nat)
    requires
        0 <= j <= idx < xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] xs[i],
            ),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).is_canonical(),
        forall|i: int| 0 <= i < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[i], xs[i + 1]),
        forall|i: int| 0 <= i < xs.len() ==> spec_collection_depth(#[trigger] xs[i]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < xs.len() ==> spec_schemas_incompatible(#[trigger] xs[p], #[trigger] xs[q]),
        spec_fuse_two_schemas(xs[idx], xs[idx], depth_bound) == SpecSchemaFuseOutcome::Fused(
            xs[idx],
        ) || spec_fuse_two_schemas(xs[idx], xs[idx], depth_bound)
            == SpecSchemaFuseOutcome::Incompatible,
    ensures
        spec_intersect_push_atomic_scan(xs, xs[idx], j, depth_bound) == Some(xs),
    decreases idx - j,
{
    if j < idx {
        lemma_fuse_two_schemas_incompatible_iff(xs[j], xs[idx], depth_bound);
        assert(spec_fuse_two_schemas(xs[j], xs[idx], depth_bound)
            == SpecSchemaFuseOutcome::Incompatible);
        lemma_intersect_scan_branch_self(xs, idx, j + 1, depth_bound);
    } else {
        assert(j == idx);
        match spec_fuse_two_schemas(xs[idx], xs[idx], depth_bound) {
            SpecSchemaFuseOutcome::Fused(fused) => {
                assert(fused == xs[idx]);
                let after = xs.subrange(0, idx) + xs.subrange(idx + 1, xs.len() as int);
                assert forall|r: int| 0 <= r < after.len() implies ((
                #[trigger] after[r]).is_canonical() && spec_collection_depth(after[r])
                    <= depth_bound && spec_schemas_incompatible(after[r], xs[idx])) by {
                    if r < idx {
                        assert(after[r] == xs[r]);
                        assert(0 <= r < idx < xs.len());
                    } else {
                        assert(after[r] == xs[r + 1]);
                        assert(0 <= idx < r + 1 < xs.len());
                        lemma_schemas_incompatible_sym(xs[idx], xs[r + 1]);
                    }
                };
                lemma_intersect_scan_all_incompatible(after, xs[idx], 0, depth_bound);
                lemma_insert_sorted_remove_reinsert(xs, idx);
            },
            SpecSchemaFuseOutcome::Incompatible => {
                assert forall|r: int| idx + 1 <= r < xs.len() implies spec_schemas_incompatible(
                    #[trigger] xs[r],
                    xs[idx],
                ) by {
                    assert(0 <= idx < r < xs.len());
                    lemma_schemas_incompatible_sym(xs[idx], xs[r]);
                };
                lemma_intersect_scan_all_incompatible(xs, xs[idx], idx + 1, depth_bound);
                assert(xs[idx] == xs[idx]);
                lemma_insert_sorted_present(xs, xs[idx]);
            },
            SpecSchemaFuseOutcome::Disjoint => {},
        }
    }
}

proof fn lemma_intersect_fold_canonical_branches_self(xs: Seq<SpecSchema>, k: int, depth_bound: nat)
    requires
        0 <= k <= xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> spec_branch_child_allowed(
                BranchKind::Intersection,
                #[trigger] xs[i],
            ),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).is_canonical(),
        forall|i: int| 0 <= i < xs.len() - 1 ==> spec_schema_lt(#[trigger] xs[i], xs[i + 1]),
        forall|i: int| 0 <= i < xs.len() ==> spec_collection_depth(#[trigger] xs[i]) <= depth_bound,
        forall|p: int, q: int|
            0 <= p < q < xs.len() ==> spec_schemas_incompatible(#[trigger] xs[p], #[trigger] xs[q]),
        forall|i: int|
            0 <= i < xs.len() ==> (spec_fuse_two_schemas(#[trigger] xs[i], xs[i], depth_bound)
                == SpecSchemaFuseOutcome::Fused(xs[i]) || spec_fuse_two_schemas(
                xs[i],
                xs[i],
                depth_bound,
            ) == SpecSchemaFuseOutcome::Incompatible),
    ensures
        spec_intersect_fold(xs, xs.skip(k), depth_bound) == Some(xs),
    decreases xs.len() - k,
{
    if k < xs.len() {
        let tail = xs.skip(k);
        assert(tail.len() > 0 && tail[0] == xs[k]);
        assert(tail.skip(1) =~= xs.skip(k + 1));
        assert(spec_branch_child_allowed(BranchKind::Intersection, xs[k]));
        assert(spec_intersect_push(xs, xs[k], depth_bound) == spec_intersect_push_atomic_scan(
            xs,
            xs[k],
            0,
            depth_bound,
        ));
        lemma_intersect_scan_branch_self(xs, k, 0, depth_bound);
        lemma_intersect_fold_canonical_branches_self(xs, k + 1, depth_bound);
    }
}

proof fn lemma_spec_intersect_pair_self(s: SpecSchema, depth_bound: nat)
    requires
        s.is_canonical(),
        spec_collection_depth(s) <= depth_bound,
    ensures
        spec_intersect_pair(s, s, depth_bound) == s,
    decreases depth_bound, 1nat, 0nat,
{
    reveal(SpecSchema::is_canonical);
    let empty = Seq::<SpecSchema>::empty();
    match s {
        SpecSchema::Empty => {},
        SpecSchema::Intersection(xs) => {
            assert(xs.len() >= 2);
            assert forall|i: int| 0 <= i < xs.len() implies (spec_collection_depth(#[trigger] xs[i])
                <= depth_bound && (spec_fuse_two_schemas(xs[i], xs[i], depth_bound)
                == SpecSchemaFuseOutcome::Fused(xs[i]) || spec_fuse_two_schemas(
                xs[i],
                xs[i],
                depth_bound,
            ) == SpecSchemaFuseOutcome::Incompatible)) by {
                lemma_seq_max_coll_depth_elem(xs, i);
                lemma_fuse_two_schemas_self(xs[i], depth_bound);
            };
            assert(xs.take(0) =~= empty && xs.skip(0) =~= xs);
            lemma_intersect_fold_canonical_branches_init(xs, 0, depth_bound);
            assert(spec_intersect_push(empty, s, depth_bound) == Some(xs));
            lemma_intersect_fold_canonical_branches_self(xs, 0, depth_bound);
            assert(spec_intersect_push(xs, s, depth_bound) == Some(xs));
        },
        _ => {
            assert(spec_intersect_push(empty, s, depth_bound) == Some(seq![s]));
            lemma_fuse_two_schemas_self(s, depth_bound);
            match spec_fuse_two_schemas(s, s, depth_bound) {
                SpecSchemaFuseOutcome::Fused(fused) => {
                    assert(fused == s);
                    let after_rem = seq![s].subrange(0, 0) + seq![s].subrange(1, 1);
                    assert(after_rem =~= empty);
                    assert(spec_intersect_push_atomic_scan(seq![s], s, 0, depth_bound) == Some(
                        seq![s],
                    ));
                },
                SpecSchemaFuseOutcome::Incompatible => {
                    lemma_schema_lt_irreflexive(s);
                    assert(spec_intersect_push_atomic_scan(seq![s], s, 0, depth_bound) == Some(
                        spec_insert_schema_sorted(seq![s], s),
                    ));
                    assert(spec_insert_schema_sorted(seq![s], s) =~= seq![s]);
                },
                SpecSchemaFuseOutcome::Disjoint => {},
            }
        },
    }
}

/// Algebraic idempotence of [`spec_schema_intersect`] on every canonical
/// schema: `s ∩ s == s`.
pub proof fn lemma_spec_schema_intersect_idempotent(s: SpecSchema)
    requires
        s.is_canonical(),
    ensures
        spec_schema_intersect(s, s) == s,
{
    lemma_spec_intersect_pair_self(s, spec_collection_depth(s));
}

} // verus!
macro_rules! impl_schema_value_int {
    ($($ty:ty),+ $(,)?) => {
        $(
            verus! {
                impl SchemaValue for $ty {
                    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
                        SpecSchemaValue::Int(v)
                    }

                    open spec fn spec_in_domain(v: int) -> bool {
                        <$ty>::MIN as int <= v && v <= <$ty>::MAX as int
                    }
                }
            }
            )+
    };
}

impl_schema_value_int!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, usize);

// ═════════════════════════════════════════════════════════════════════════════
// 8. Standard Trait Implementations (`Clone`, `Eq`, `Ord`, `Hash`, `Display`)
// ═════════════════════════════════════════════════════════════════════════════

impl PartialOrd for IntInterval {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntInterval {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl PartialOrd for FloatInterval {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FloatInterval {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl PartialOrd for DecimalBound {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for DecimalBound {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl PartialOrd for DecimalInterval {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for DecimalInterval {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl PartialOrd for ScalarInterval {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ScalarInterval {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl Clone for LabelSet {
    #[inline]
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl PartialEq for LabelSet {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.verified_eq(other)
    }
}

impl Eq for LabelSet {}

impl PartialOrd for LabelSet {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for LabelSet {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl Hash for LabelSet {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.items.hash(state);
    }
}

impl Clone for BranchList {
    #[inline]
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl PartialEq for BranchList {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.verified_eq(other)
    }
}

impl Eq for BranchList {}

impl PartialOrd for BranchList {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BranchList {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl Hash for BranchList {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.kind.hash(state);
        self.items.hash(state);
    }
}

impl Clone for Schema {
    #[inline]
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl PartialEq for Schema {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.verified_eq(other)
    }
}

impl Eq for Schema {}

impl PartialOrd for Schema {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Schema {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl Hash for Schema {
    fn hash<H: Hasher>(&self, state: &mut H) {
        core::mem::discriminant(&self.node).hash(state);
        match &self.node {
            SchemaNode::Empty => {}
            SchemaNode::Interval(iv) => iv.hash(state),
            SchemaNode::Str {
                len,
                unit,
                alphabet,
                first,
            } => {
                len.hash(state);
                unit.hash(state);
                alphabet.hash(state);
                first.hash(state);
            }
            SchemaNode::Regex(pat) => pat.hash(state),
            SchemaNode::Enumerated(ls) => ls.hash(state),
            SchemaNode::Collection {
                len,
                element,
                sorted,
                unique,
            } => {
                len.hash(state);
                element.hash(state);
                sorted.hash(state);
                unique.hash(state);
            }
            SchemaNode::Union(bl) | SchemaNode::Intersection(bl) => bl.hash(state),
            SchemaNode::Canonicalized { morphism, inner } => {
                morphism.hash(state);
                inner.hash(state);
            }
        }
    }
}

impl Display for SchemaError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvertedInterval => {
                f.write_str("interval lower bound must not exceed upper bound")
            }
            Self::NanEndpoint => f.write_str("float interval endpoint must not be NaN"),
            Self::TooFewBranches { actual } => {
                write!(f, "branch list requires at least 2 branches, got {actual}")
            }
            Self::DisallowedBranch { index } => write!(
                f,
                "branch at index {index} is disallowed (empty or same-kind nested combinator)"
            ),
            Self::UnsortedBranch { index } => write!(
                f,
                "branch at index {index} is not strictly greater than its predecessor"
            ),
            Self::EmptyLabelSet => {
                f.write_str("enumerated label set must contain at least one label")
            }
            Self::UnsortedLabel { index } => write!(
                f,
                "label at index {index} is not strictly greater than its predecessor"
            ),
        }
    }
}

impl Error for SchemaError {}

impl Display for LenUnit {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Chars => f.write_str("chars"),
            Self::Bytes => f.write_str("bytes"),
        }
    }
}

impl Display for Morphism {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Trim => f.write_str("trim"),
            Self::AsciiLowercase => f.write_str("ascii-lowercase"),
            Self::AsciiUppercase => f.write_str("ascii-uppercase"),
        }
    }
}

impl Display for LabelSet {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        for (index, label) in self.as_slice().iter().enumerate() {
            if index > 0 {
                f.write_str(", ")?;
            }
            write!(f, "\"{}\"", label.escape_debug())?;
        }
        Ok(())
    }
}

impl Display for Schema {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        fmt_schema_at(self, f, 0)
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "schema nesting depth is bounded far below usize::MAX in memory"
)]
fn fmt_schema_at(schema: &Schema, f: &mut Formatter<'_>, depth: usize) -> fmt::Result {
    for _ in 0..depth {
        f.write_str("  ")?;
    }
    match schema.view() {
        SchemaView::Empty => f.write_str("empty"),
        SchemaView::Interval(iv) => fmt_scalar_interval(f, iv),
        SchemaView::Str {
            len,
            unit,
            alphabet,
            first,
        } => {
            write!(
                f,
                "string(len {}..={} {unit}, chars {alphabet}",
                len.lo(),
                len.hi(),
            )?;
            if let Some(first_cs) = first {
                write!(f, ", first {first_cs}")?;
            }
            f.write_str(")")
        }
        SchemaView::Regex(pattern) => write!(f, "whole string matches /{pattern}/"),
        SchemaView::Enumerated(labels) => write!(f, "one of {labels}"),
        SchemaView::Collection {
            len,
            element,
            sorted,
            unique,
        } => {
            write!(f, "collection(len {}..={}", len.lo(), len.hi())?;
            if sorted {
                f.write_str(", sorted")?;
            }
            if unique {
                f.write_str(", unique")?;
            }
            f.write_str(")")?;
            match element {
                Some(el) => {
                    f.write_str("\n")?;
                    fmt_schema_at(el, f, depth + 1)
                }
                None => Ok(()),
            }
        }
        SchemaView::Union(bl) => fmt_branches(f, "any of", bl.as_slice(), depth),
        SchemaView::Intersection(bl) => fmt_branches(f, "all of", bl.as_slice(), depth),
        SchemaView::Canonicalized { morphism, inner } => {
            writeln!(f, "canonicalized by {morphism}")?;
            fmt_schema_at(inner, f, depth + 1)
        }
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "schema nesting depth is bounded far below usize::MAX in memory"
)]
fn fmt_branches(
    f: &mut Formatter<'_>,
    header: &str,
    members: &[Schema],
    depth: usize,
) -> fmt::Result {
    f.write_str(header)?;
    for member in members {
        f.write_str("\n")?;
        fmt_schema_at(member, f, depth + 1)?;
    }
    Ok(())
}

fn fmt_scalar_interval(f: &mut Formatter<'_>, interval: ScalarInterval) -> fmt::Result {
    match interval {
        ScalarInterval::Int(iv) => {
            let kind = iv.kind();
            let prefix = match kind {
                IntScalarKind::Integer => "int in ",
                IntScalarKind::Duration => "duration(ns) in ",
                IntScalarKind::Date => "date(days from CE) in ",
                IntScalarKind::DateTime => "datetime(ticks/2e9s) in ",
            };
            f.write_str(prefix)?;
            if let Some(lo) = iv.lo() {
                fmt_int_endpoint(f, kind, lo)?;
            }
            f.write_str("..")?;
            if let Some(hi) = iv.hi() {
                f.write_str("=")?;
                fmt_int_endpoint(f, kind, hi)?;
            }
        }
        ScalarInterval::Float(iv) => {
            f.write_str("float in ")?;
            if let Some(lo) = iv.lo() {
                write!(f, "{lo}")?;
            }
            f.write_str("..")?;
            if let Some(hi) = iv.hi() {
                write!(f, "={hi}")?;
            }
        }
        ScalarInterval::Decimal(iv) => {
            f.write_str("decimal in ")?;
            if let Some(lo) = iv.lo() {
                fmt_scaled_decimal(f, lo.mantissa(), lo.scale())?;
            }
            f.write_str("..")?;
            if let Some(hi) = iv.hi() {
                f.write_str("=")?;
                fmt_scaled_decimal(f, hi.mantissa(), hi.scale())?;
            }
        }
    }
    Ok(())
}

fn fmt_int_endpoint(f: &mut Formatter<'_>, kind: IntScalarKind, value: i128) -> fmt::Result {
    match kind {
        IntScalarKind::DateTime => fmt_datetime_ticks(f, value),
        IntScalarKind::Integer | IntScalarKind::Duration | IntScalarKind::Date => {
            write!(f, "{value}")
        }
    }
}

fn fmt_datetime_ticks(f: &mut Formatter<'_>, ticks: i128) -> fmt::Result {
    let secs = ticks.div_euclid(DATETIME_TICKS_PER_SECOND);
    let nanos = ticks.rem_euclid(DATETIME_TICKS_PER_SECOND);
    if nanos == 0 {
        write!(f, "{secs}")
    } else {
        write!(f, "{secs}s+{nanos}ns")
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "digits.len() > scale is checked directly before subtraction"
)]
fn fmt_scaled_decimal(f: &mut Formatter<'_>, mantissa: i128, scale: u8) -> fmt::Result {
    if scale == 0 {
        return write!(f, "{mantissa}");
    }
    if mantissa < 0 {
        f.write_str("-")?;
    }
    let digits = format!("{}", mantissa.unsigned_abs());
    let scale = usize::from(scale);
    if digits.len() <= scale {
        write!(f, "0.{digits:0>scale$}")
    } else {
        let (int_part, frac_part) = digits.split_at(digits.len() - scale);
        write!(f, "{int_part}.{frac_part}")
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 9. `admitted_set!` Residual-States Reporting (`VS-SCH-01`, `ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════

/// Zero-sized type-level probe driving [`crate::admitted_set!`] autoref
/// dispatch (`VS-SCH-01`, `ARC-L2-02`).
///
/// Rules implementing [`SchemaRule`] resolve through [`DescribeAdmitted`] and
/// render their canonical [`Schema`]; hand-written rules without [`SchemaRule`]
/// resolve through [`DescribeOpaque`] and render
/// `"opaque (hand-written refine)"`.
pub struct AdmittedSet<T, R>(RuleMarker<(T, R)>);

impl<T, R> Debug for AdmittedSet<T, R> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("AdmittedSet")
    }
}

impl<T, R> Default for AdmittedSet<T, R> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T, R> AdmittedSet<T, R> {
    /// Construct a zero-sized probe for carrier `T` and rule `R`.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self(RuleMarker::new())
    }
}

/// Primary autoref dispatch arm for rules implementing [`SchemaRule`].
pub trait DescribeAdmitted {
    /// Render the canonical [`Schema`] description of `Self`'s admitted set.
    fn describe_admitted(&self) -> String;
}

impl<T, R> DescribeAdmitted for AdmittedSet<T, R>
where
    T: SchemaValue + 'static,
    R: SchemaRule<T>,
{
    fn describe_admitted(&self) -> String {
        R::schema().to_string()
    }
}

/// Fallback autoref dispatch arm for hand-written rules lacking [`SchemaRule`].
pub trait DescribeOpaque {
    /// Render `"opaque (hand-written refine)"` from the absence of [`SchemaRule`].
    fn describe_admitted(&self) -> String;
}

impl<T, R> DescribeOpaque for &AdmittedSet<T, R> {
    fn describe_admitted(&self) -> String {
        String::from("opaque (hand-written refine)")
    }
}

/// Render a human-readable residual-states description for carrier `$T` and
/// rule `$R` (`VS-SCH-01`, `ARC-L2-02`).
///
/// Uses autoref specialization: if `$R: SchemaRule<$T>`, renders
/// `<$R as SchemaRule<$T>>::schema().to_string()`; otherwise renders
/// `"opaque (hand-written refine)"` directly from the absence of a
/// [`SchemaRule`] implementation.
///
/// # Examples
///
/// ```
/// use vs_core::{Model, Rule, SpecRule, StableModel, admitted_set};
///
/// struct Even;
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct Odd;
///
/// impl Model for Odd {
///     type M = Self;
/// }
///
/// impl SpecRule<i32> for Even {
///     type Error = Odd;
/// }
///
/// impl Rule<i32> for Even {
///     fn refine(raw: i32) -> Result<i32, Odd> {
///         if raw % 2 == 0 { Ok(raw) } else { Err(Odd) }
///     }
/// }
///
/// assert_eq!(admitted_set!(i32, Even), "opaque (hand-written refine)");
/// ```
#[macro_export]
macro_rules! admitted_set {
    ($T:ty, $R:ty) => {{
        #[expect(
            unused_imports,
            reason = "exactly one of the two dispatch traits resolves per call site"
        )]
        use $crate::algebra::schema::{DescribeAdmitted as _, DescribeOpaque as _};
        (&$crate::algebra::schema::AdmittedSet::<$T, $R>::new()).describe_admitted()
    }};
}

// ═════════════════════════════════════════════════════════════════════════════
// 10. Formal Proof Witnesses (Replacing Retired `spike03_witnesses.rs`)
// ═════════════════════════════════════════════════════════════════════════════
#[cfg(any(test, verus_only))]
verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct WitnessIntRangeErr;

impl Model for WitnessIntRangeErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

struct WitnessIntRange<const LO: i128, const HI: i128>;

impl<const LO: i128, const HI: i128> SpecRule<i64> for WitnessIntRange<LO, HI> {
    type Error = WitnessIntRangeErr;

    open spec fn rule_wf() -> bool {
        LO <= HI
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        (LO as int) <= raw && raw <= (HI as int)
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        (LO as int) <= val && val <= (HI as int)
    }

    closed spec fn spec_error(_raw: int) -> WitnessIntRangeErr {
        WitnessIntRangeErr
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<const LO: i128, const HI: i128> SchemaRule<i64> for WitnessIntRange<LO, HI> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Integer,
                    lo: Some(LO as int),
                    hi: Some(HI as int),
                },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(Self::interval_bounds())
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

impl<const LO: i128, const HI: i128> SchemaInterval<i64> for WitnessIntRange<LO, HI> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (Some(LO as int), Some(HI as int))
    }

    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        (Some(LO), Some(HI))
    }

    proof fn lemma_interval_schema() {
    }
}

struct WitnessSurrogateBridge;

impl CharPredicate for WitnessSurrogateBridge {
    open spec fn spec_matches(c: char) -> bool {
        ('\u{D700}' as u32) <= (c as u32) && (c as u32) <= ('\u{E0FF}' as u32)
    }

    #[expect(
        clippy::as_conversions,
        reason = "char -> u32 Unicode scalar widening is lossless"
    )]
    fn test(c: char) -> (ok: bool) {
        ('\u{D700}' as u32) <= (c as u32) && (c as u32) <= ('\u{E0FF}' as u32)
    }
}

impl SchemaChar for WitnessSurrogateBridge {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('\u{D700}', '\u{E0FF}')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(
            CharSet::from_range(
                crate::algebra::char_range::CharRange::from_proven('\u{D700}', '\u{E0FF}'),
            ),
        )
    }

    proof fn lemma_char_set_exact(c: char) {
        let ranges = seq![('\u{D700}', '\u{E0FF}')];
        if spec_ranges_contains(ranges, c) {
            let idx = choose|i: int|
                0 <= i < ranges.len() && crate::algebra::char_range::CharRange::spec_contains(
                    #[trigger] ranges[i],
                    c,
                );
            assert(idx == 0);
        }
        if ('\u{D700}' as u32) <= (c as u32) && (c as u32) <= ('\u{E0FF}' as u32) {
            assert(crate::algebra::char_range::CharRange::spec_contains(ranges[0], c));
        }
    }
}

/// Proof witness: disjoint integer intervals intersect cleanly to `Schema::Empty`
/// and overlapping intervals fuse to `[5, 10]`, both with exact denotation.
fn witness_interval_intersections() -> (out: (Schema, Schema, Schema))
    ensures
        out.0.model() == SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(5), hi: Some(10) },
            ),
        ),
        forall|v: SpecSchemaValue| !out.1.model().denotes(v),
        out.2.model().denotes(SpecSchemaValue::Int(7)),
        !out.2.model().denotes(SpecSchemaValue::Int(3)),
{
    let a = WitnessIntRange::<0, 10>::schema();
    proof {
        WitnessIntRange::<0, 10>::lemma_schema_exact(0);
        assert(a.model().denotes(SpecSchemaValue::Int(0)));
    }
    let b = WitnessIntRange::<5, 15>::schema();
    let c = WitnessIntRange::<20, 30>::schema();
    let overlap = Schema::intersect(a.verified_clone(), b);
    let disjoint = Schema::intersect(a, c);
    let iv_a = IntInterval { kind: IntScalarKind::Integer, lo: Some(0), hi: Some(10) };
    let iv_b = IntInterval { kind: IntScalarKind::Integer, lo: Some(5), hi: Some(15) };
    let fused = crate::kernel::unwrap_proved_some(iv_a.intersect_same_kind(&iv_b));
    proof {
        WitnessIntRange::<0, 10>::lemma_schema_exact(7);
        WitnessIntRange::<5, 15>::lemma_schema_exact(7);
        WitnessIntRange::<0, 10>::lemma_schema_exact(3);
        WitnessIntRange::<5, 15>::lemma_schema_exact(3);
        assert(iv_a.model().lo == Some(0int));
        assert(overlap.model().denotes(SpecSchemaValue::Int(7)));
        assert(!overlap.model().denotes(SpecSchemaValue::Int(3)));
        assert(fused.model() == (SpecIntInterval {
            kind: IntScalarKind::Integer,
            lo: Some(5),
            hi: Some(10),
        }));
    }
    (Schema::interval(ScalarInterval::Int(fused)), disjoint, overlap)
}

/// Proof witness: nested `Union([IntRange(0, 5), Intersection([Regex("a"), Regex("b")])])`
/// preserves `BranchList` flatness, strict canonical order, and exact denotation,
/// and per-endpoint decimal reduction strips trailing zeros independently.
fn witness_recursive_branch_list_and_decimal_scale() -> (out: (Schema, Result<Schema, SchemaError>))
    ensures
        out.0.model().denotes(SpecSchemaValue::Int(0)),
        out.0.model().denotes(SpecSchemaValue::Int(3)),
        !out.0.model().denotes(SpecSchemaValue::Int(9)),
        match out.1 {
            Ok(s) => s.model() == SpecSchema::Interval(
                SpecScalarInterval::Decimal(
                    SpecDecimalInterval {
                        lo: Some(SpecDecimalBound { mantissa: 0, scale: 0 }),
                        hi: Some(SpecDecimalBound { mantissa: 100, scale: 0 }),
                    },
                ),
            ),
            Err(_) => false,
        },
{
    let s_int = WitnessIntRange::<0, 5>::schema();
    let r_a = Schema::regex("a");
    let r_b = Schema::regex("b");
    let inter = Schema::intersect(r_a, r_b);
    let u = Schema::union_pair(s_int, inter);
    let dec = Schema::try_decimal_interval_scaled(2, Some(0), Some(10_000));
    proof {
        reveal_with_fuel(spec_reduce_decimal_bound, 3);
        assert(spec_reduce_decimal_bound(0, 2) == (SpecDecimalBound { mantissa: 0, scale: 0 }));
        assert(spec_reduce_decimal_bound(10_000, 2) == (SpecDecimalBound {
            mantissa: 100,
            scale: 0,
        }));
    }
    (u, dec)
}

/// Proof witness: `spec_collection`, `spec_canonicalized`, and
/// `spec_fuse_two_schemas` collapse zero-max collections and uninhabited
/// `Collection`/`Canonicalized` nodes canonically, preserving associativity on
/// `LenItems<1, 5> ∩ AllItems<EqualTo<0>> ∩ AllItems<EqualTo<1>>`.
proof fn witness_canonical_collection_and_canonicalized() {
    reveal(SpecSchema::is_canonical);
    let empty_coll = SpecSchema::Collection {
        len: (0, 0),
        element: None,
        sorted: false,
        unique: false,
    };
    assert(empty_coll.is_canonical());
    assert(spec_collection((0, 5), Some(Box::new(SpecSchema::Empty)), true, true) == empty_coll);
    assert(spec_collection((1, 5), Some(Box::new(SpecSchema::Empty)), false, false)
        == SpecSchema::Empty);
    assert(spec_collection((0, 0), Some(Box::new(SpecSchema::Regex(seq!['a']))), true, true)
        == empty_coll);
    assert(spec_canonicalized(Morphism::Trim, SpecSchema::Empty) == SpecSchema::Empty);

    // Even on a raw non-canonical `Collection { element: Some(Empty) }` spec
    // value, `spec_fuse_two_schemas`'s `(Some(el), None) | (None, Some(el))`
    // arm collapses uninhabited elements to `Disjoint` or canonical `{[]}`.
    let raw_uninhabited = SpecSchema::Collection {
        len: (0, 5),
        element: Some(Box::new(SpecSchema::Empty)),
        sorted: false,
        unique: false,
    };
    let len_1_5 = SpecSchema::Collection {
        len: (1, 5),
        element: None,
        sorted: false,
        unique: false,
    };
    let len_0_5 = SpecSchema::Collection {
        len: (0, 5),
        element: None,
        sorted: false,
        unique: false,
    };
    assert(spec_fuse_two_schemas(len_1_5, raw_uninhabited, 2) == SpecSchemaFuseOutcome::Disjoint);
    assert(spec_fuse_two_schemas(raw_uninhabited, len_1_5, 2) == SpecSchemaFuseOutcome::Disjoint);
    assert(spec_fuse_two_schemas(len_0_5, raw_uninhabited, 2) == SpecSchemaFuseOutcome::Fused(
        empty_coll,
    ));

    // Associativity witness for F-03:
    // `(LenItems<1, 5> ∩ AllItems<EqualTo<0>>) ∩ AllItems<EqualTo<1>>`
    // equals `LenItems<1, 5> ∩ (AllItems<EqualTo<0>> ∩ AllItems<EqualTo<1>>)` == `Empty`.
    let eq0 = SpecSchema::Interval(
        SpecScalarInterval::Int(
            SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(0), hi: Some(0) },
        ),
    );
    let eq1 = SpecSchema::Interval(
        SpecScalarInterval::Int(
            SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(1), hi: Some(1) },
        ),
    );
    let all_eq0 = spec_collection((0, usize::MAX as int), Some(Box::new(eq0)), false, false);
    let all_eq1 = spec_collection((0, usize::MAX as int), Some(Box::new(eq1)), false, false);
    assert(spec_int_interval_intersect(
        SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(0), hi: Some(0) },
        SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(1), hi: Some(1) },
    ).is_none());
    assert(spec_schema_intersect(eq0, eq1) == SpecSchema::Empty);
    assert(spec_schema_intersect(all_eq0, all_eq1) == empty_coll);
    assert(spec_schema_intersect(len_1_5, spec_schema_intersect(all_eq0, all_eq1))
        == SpecSchema::Empty);
    assert(spec_schema_intersect(spec_schema_intersect(len_1_5, all_eq0), all_eq1)
        == SpecSchema::Empty);
}

/// Proof witness (`N-04`): `spec_string` collapses zero-max strings, disjoint
/// `first ∩ alphabet`, and redundant `first == alphabet` canonically.
proof fn witness_canonical_string_n04() {
    reveal(SpecSchema::is_canonical);
    reveal_with_fuel(spec_ranges_intersect_raw, 5);
    let digits = seq![('0', '9')];
    let alpha = seq![('A', 'Z'), ('a', 'z')];
    let alnum = seq![('0', '9'), ('A', 'Z'), ('a', 'z')];
    let empty_str = SpecSchema::Str {
        len: (0, 0),
        unit: LenUnit::Chars,
        alphabet: seq![('\0', '\u{10FFFF}')],
        first: None,
    };
    assert(spec_canonical_ranges(seq![('\0', '\u{10FFFF}')]));
    assert(empty_str.is_canonical());
    assert(spec_string((0, 0), LenUnit::Bytes, digits, Some(alpha)) == empty_str);
    assert(spec_ranges_intersect_raw(alpha, digits) =~= Seq::<(char, char)>::empty());
    assert(spec_string((1, 5), LenUnit::Chars, digits, Some(alpha)) == SpecSchema::Empty);
    assert(spec_string((0, 5), LenUnit::Chars, digits, Some(alpha)) == empty_str);
    assert(spec_ranges_intersect_raw(alnum, digits) =~= digits);
    assert(spec_string((1, 5), LenUnit::Chars, digits, Some(alnum)) == SpecSchema::Str {
        len: (1, 5),
        unit: LenUnit::Chars,
        alphabet: digits,
        first: None,
    });
}

/// Proof witness (`N-05`): same-morphism nested `Canonicalized`, non-string
/// inner `Canonicalized`, `hi <= 1` vacuous `sorted`/`unique`, and disjoint
/// carrier-domain `spec_fuse_two_schemas` collapse canonically.
proof fn witness_canonical_n05_corners() {
    reveal(SpecSchema::is_canonical);
    let rx_a = SpecSchema::Regex(seq!['a']);
    let eq0 = SpecSchema::Interval(
        SpecScalarInterval::Int(
            SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(0), hi: Some(0) },
        ),
    );
    let dur0 = SpecSchema::Interval(
        SpecScalarInterval::Int(
            SpecIntInterval { kind: IntScalarKind::Duration, lo: Some(0), hi: Some(10) },
        ),
    );
    let len_1_5 = SpecSchema::Collection {
        len: (1, 5),
        element: None,
        sorted: false,
        unique: false,
    };
    let trim_a = spec_canonicalized(Morphism::Trim, rx_a);
    assert(spec_canonicalized(Morphism::Trim, trim_a) == trim_a);
    assert(spec_canonicalized(Morphism::Trim, eq0) == SpecSchema::Empty);
    assert(spec_canonicalized(Morphism::Trim, len_1_5) == SpecSchema::Empty);
    let c_0_1 = spec_collection((0, 1), None, true, true);
    assert(c_0_1 == SpecSchema::Collection {
        len: (0, 1),
        element: None,
        sorted: false,
        unique: false,
    });
    assert(c_0_1.is_canonical());
    assert(spec_fuse_two_schemas(eq0, dur0, 0) == SpecSchemaFuseOutcome::Disjoint);
    assert(spec_fuse_two_schemas(eq0, rx_a, 0) == SpecSchemaFuseOutcome::Disjoint);
    assert(spec_fuse_two_schemas(eq0, len_1_5, 1) == SpecSchemaFuseOutcome::Disjoint);
    assert(spec_fuse_two_schemas(rx_a, len_1_5, 1) == SpecSchemaFuseOutcome::Disjoint);
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::char_range::CharRange;
    use alloc::vec;
    use core::fmt::Write as _;

    struct FnvHasher(u64);

    impl Hasher for FnvHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 ^= u64::from(b);
                self.0 = self.0.wrapping_mul(0x0000_0100_0000_01B3);
            }
        }
    }

    struct BudgetWriter {
        remaining: usize,
        out: String,
    }

    impl fmt::Write for BudgetWriter {
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "s.len() <= self.remaining is checked on the preceding line"
        )]
        fn write_str(&mut self, s: &str) -> fmt::Result {
            if s.len() > self.remaining {
                return Err(fmt::Error);
            }
            self.remaining -= s.len();
            self.out.push_str(s);
            Ok(())
        }
    }

    fn sweep_display_budgets<T: Display>(value: &T, expected: &str) {
        let rendered = value.to_string();
        assert_eq!(rendered, expected);
        for budget in 0..rendered.len() {
            let mut w = BudgetWriter {
                remaining: budget,
                out: String::new(),
            };
            assert!(
                write!(w, "{value}").is_err(),
                "expected Err at budget {budget} for {rendered:?}"
            );
        }
        let mut full = BudgetWriter {
            remaining: rendered.len(),
            out: String::new(),
        };
        write!(full, "{value}").expect("sufficient budget");
        assert_eq!(full.out, expected);
    }

    fn hash_of<T: Hash>(value: &T) -> u64 {
        let mut hasher = FnvHasher(0xCBF2_9CE4_8422_2325);
        value.hash(&mut hasher);
        hasher.finish()
    }

    fn range(lo: char, hi: char) -> CharRange {
        CharRange::try_new(lo, hi).expect("valid char range")
    }

    fn cs(ranges: Vec<CharRange>) -> CharSet {
        CharSet::try_new(ranges).expect("valid char set")
    }

    fn lb(lo: usize, hi: usize) -> LenBound {
        LenBound::try_new(lo, hi).expect("valid len bound")
    }

    #[expect(
        clippy::unneeded_field_pattern,
        reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
    )]
    const fn view_tag(view: &SchemaView<'_>) -> &'static str {
        match view {
            SchemaView::Empty => "empty",
            SchemaView::Interval(_) => "interval",
            SchemaView::Str {
                len: _,
                unit: _,
                alphabet: _,
                first: None,
            } => "str:no-first",
            SchemaView::Str {
                len: _,
                unit: _,
                alphabet: _,
                first: Some(_),
            } => "str:first",
            SchemaView::Regex(_) => "regex",
            SchemaView::Enumerated(_) => "enumerated",
            SchemaView::Collection {
                len: _,
                element: None,
                sorted: _,
                unique: _,
            } => "collection:no-el",
            SchemaView::Collection {
                len: _,
                element: Some(_),
                sorted: _,
                unique: _,
            } => "collection:el",
            SchemaView::Union(_) => "union",
            SchemaView::Intersection(_) => "intersection",
            SchemaView::Canonicalized {
                morphism: _,
                inner: _,
            } => "canonicalized",
        }
    }

    fn f64c(v: f64) -> NonNanCanonicalF64 {
        NonNanCanonicalF64::try_new(v).expect("non-NaN float")
    }

    #[test]
    fn schema_error_eq_clone_display_and_error_trait() {
        let variants = [
            (
                SchemaError::InvertedInterval,
                "interval lower bound must not exceed upper bound",
            ),
            (
                SchemaError::NanEndpoint,
                "float interval endpoint must not be NaN",
            ),
            (
                SchemaError::TooFewBranches { actual: 1 },
                "branch list requires at least 2 branches, got 1",
            ),
            (
                SchemaError::DisallowedBranch { index: 0 },
                "branch at index 0 is disallowed (empty or same-kind nested combinator)",
            ),
            (
                SchemaError::UnsortedBranch { index: 2 },
                "branch at index 2 is not strictly greater than its predecessor",
            ),
            (
                SchemaError::EmptyLabelSet,
                "enumerated label set must contain at least one label",
            ),
            (
                SchemaError::UnsortedLabel { index: 3 },
                "label at index 3 is not strictly greater than its predecessor",
            ),
        ];

        for (i, (err, expected)) in variants.iter().enumerate() {
            assert!(err.verified_eq(&err.verified_clone()));
            assert!(err.source().is_none());
            sweep_display_budgets(err, expected);
            for (j, (other, _)) in variants.iter().enumerate() {
                assert_eq!(err.verified_eq(other), i == j);
            }
        }
        assert!(
            !SchemaError::TooFewBranches { actual: 0 }
                .verified_eq(&SchemaError::TooFewBranches { actual: 1 })
        );
        assert!(
            !SchemaError::UnsortedLabel { index: 1 }
                .verified_eq(&SchemaError::UnsortedLabel { index: 2 })
        );
    }

    #[test]
    fn supporting_enums_ordering_clone_eq_and_display() {
        let kinds = [
            IntScalarKind::Integer,
            IntScalarKind::Duration,
            IntScalarKind::Date,
            IntScalarKind::DateTime,
        ];
        for (i, a) in kinds.iter().enumerate() {
            for (j, b) in kinds.iter().enumerate() {
                assert_eq!(cmp_int_scalar_kind(*a, *b), i.cmp(&j));
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a == b, i == j);
            }
        }

        let units = [LenUnit::Chars, LenUnit::Bytes];
        for (i, a) in units.iter().enumerate() {
            for (j, b) in units.iter().enumerate() {
                assert_eq!(cmp_len_unit(*a, *b), i.cmp(&j));
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a == b, i == j);
            }
        }
        sweep_display_budgets(&LenUnit::Chars, "chars");
        sweep_display_budgets(&LenUnit::Bytes, "bytes");

        let morphisms = [
            (Morphism::Trim, "trim"),
            (Morphism::AsciiLowercase, "ascii-lowercase"),
            (Morphism::AsciiUppercase, "ascii-uppercase"),
        ];
        for (i, (a, expected)) in morphisms.iter().enumerate() {
            sweep_display_budgets(a, expected);
            for (j, (b, _)) in morphisms.iter().enumerate() {
                assert_eq!(cmp_morphism(*a, *b), i.cmp(&j));
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a == b, i == j);
            }
        }

        let bkinds = [BranchKind::Union, BranchKind::Intersection];
        for (i, a) in bkinds.iter().enumerate() {
            for (j, b) in bkinds.iter().enumerate() {
                assert_eq!(cmp_branch_kind(*a, *b), i.cmp(&j));
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a == b, i == j);
            }
        }
    }

    #[test]
    fn int_interval_construction_and_decimal_reduction() {
        assert_eq!(
            IntInterval::try_new(IntScalarKind::Integer, Some(10), Some(5)),
            Err(SchemaError::InvertedInterval)
        );

        let unbounded =
            IntInterval::try_new(IntScalarKind::Integer, None, None).expect("unbounded");
        assert_eq!(unbounded.kind(), IntScalarKind::Integer);
        assert_eq!(unbounded.bounds(), (None, None));
        assert!(unbounded.contains_raw(i128::MIN));
        assert!(unbounded.contains_raw(i128::MAX));

        let bounded =
            IntInterval::try_new(IntScalarKind::Integer, Some(-5), Some(10)).expect("bounded");
        assert_eq!(bounded.lo(), Some(-5));
        assert_eq!(bounded.hi(), Some(10));
        assert!(!bounded.contains_raw(-6));
        assert!(bounded.contains_raw(-5));
        assert!(bounded.contains_raw(10));
        assert!(!bounded.contains_raw(11));
    }

    #[test]
    fn decimal_bound_reduction_and_ordering() {
        // Canonical reduction of `DecimalBound`.
        let zero_a = DecimalBound::new(0, 0);
        let zero_b = DecimalBound::new(0, 5);
        assert_eq!(zero_a, zero_b);
        assert_eq!((zero_b.mantissa(), zero_b.scale()), (0, 0));

        let neg_one = DecimalBound::new(-100, 2);
        assert_eq!((neg_one.mantissa(), neg_one.scale()), (-1, 0));

        let ten_five = DecimalBound::new(1050, 2);
        assert_eq!((ten_five.mantissa(), ten_five.scale()), (105, 1));

        let irred = DecimalBound::new(105, 2);
        assert_eq!((irred.mantissa(), irred.scale()), (105, 2));

        let tiny = DecimalBound::new(1, 30);
        assert_eq!((tiny.mantissa(), tiny.scale()), (1, 30));

        let bound_ladder = [
            DecimalBound::new(i128::MIN, 0),
            DecimalBound::new(-1_000_000_000, 0),
            neg_one,
            DecimalBound::new(-1, 255),
            zero_a,
            tiny,
            irred,
            ten_five,
            DecimalBound::new(i128::MAX, 0),
        ];
        for (i, a) in bound_ladder.iter().enumerate() {
            assert!(a.verified_eq(&a.verified_clone()));
            assert_eq!(hash_of(a), hash_of(&a.verified_clone()));
            for (j, b) in bound_ladder.iter().enumerate() {
                assert_eq!(a.cmp_value(*b), i.cmp(&j));
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a.verified_eq(b), i == j);
            }
        }
    }

    #[test]
    fn decimal_interval_construction_and_contains() {
        // Inverted bounds rejected in both `try_new` and `try_from_scaled`.
        assert_eq!(
            DecimalInterval::try_new(
                Some(DecimalBound::new(2, 0)),
                Some(DecimalBound::new(199, 2)),
            ),
            Err(SchemaError::InvertedInterval)
        );
        assert_eq!(
            DecimalInterval::try_from_scaled(2, Some(10), Some(5)),
            Err(SchemaError::InvertedInterval)
        );

        let dec_unbounded = DecimalInterval::try_from_scaled(4, None, None).expect("ok");
        assert_eq!(dec_unbounded.bounds(), (None, None));
        assert!(dec_unbounded.contains_scaled(i128::MIN, 0));
        assert!(dec_unbounded.contains_scaled(0, 0));
        assert!(dec_unbounded.contains_scaled(i128::MAX, 255));

        let dec_both_full =
            DecimalInterval::try_from_scaled(2, Some(-100), Some(2500)).expect("ok");
        assert_eq!(dec_both_full.lo(), Some(DecimalBound::new(-1, 0)));
        assert_eq!(dec_both_full.hi(), Some(DecimalBound::new(25, 0)));

        let dec_both_partial =
            DecimalInterval::try_from_scaled(2, Some(1050), Some(2500)).expect("ok");
        assert_eq!(
            dec_both_partial.bounds(),
            (
                Some(DecimalBound::new(105, 1)),
                Some(DecimalBound::new(25, 0))
            )
        );
        assert!(!dec_both_partial.contains_scaled(1049, 2));
        assert!(dec_both_partial.contains_scaled(1050, 2));
        assert!(dec_both_partial.contains_scaled(25_000, 3));
        assert!(!dec_both_partial.contains_scaled(2501, 2));

        let dec_lo_only = DecimalInterval::try_from_scaled(2, Some(300), None).expect("ok");
        assert_eq!(dec_lo_only.bounds(), (Some(DecimalBound::new(3, 0)), None));
        assert!(!dec_lo_only.contains_scaled(299, 2));
        assert!(dec_lo_only.contains_scaled(3, 0));

        let dec_hi_only = DecimalInterval::try_from_scaled(2, None, Some(400)).expect("ok");
        assert_eq!(dec_hi_only.bounds(), (None, Some(DecimalBound::new(4, 0))));
        assert!(dec_hi_only.contains_scaled(4, 0));
        assert!(!dec_hi_only.contains_scaled(401, 2));
    }

    #[test]
    fn decimal_interval_ordering_and_intersection() {
        let dec_unbounded = DecimalInterval::try_from_scaled(4, None, None).expect("ok");
        let dec_both_full =
            DecimalInterval::try_from_scaled(2, Some(-100), Some(2500)).expect("ok");
        let dec_both_partial =
            DecimalInterval::try_from_scaled(2, Some(1050), Some(2500)).expect("ok");
        let dec_lo_only = DecimalInterval::try_from_scaled(2, Some(300), None).expect("ok");
        let dec_hi_only = DecimalInterval::try_from_scaled(2, None, Some(400)).expect("ok");

        assert_eq!(
            dec_lo_only.intersect(&dec_hi_only),
            Some(DecimalInterval::try_from_scaled(0, Some(3), Some(4)).expect("ok"))
        );
        assert_eq!(
            dec_hi_only.intersect(&dec_lo_only),
            Some(DecimalInterval::try_from_scaled(0, Some(3), Some(4)).expect("ok"))
        );
        assert_eq!(dec_unbounded.intersect(&dec_unbounded), Some(dec_unbounded));
        assert_eq!(
            dec_both_full.intersect(&dec_both_partial),
            Some(dec_both_partial)
        );
        assert_eq!(
            dec_both_partial.intersect(&dec_both_full),
            Some(dec_both_partial)
        );
        assert_eq!(
            DecimalInterval::try_from_scaled(0, Some(1), Some(2))
                .expect("ok")
                .intersect(&dec_lo_only),
            None
        );

        let d_ladder = [
            dec_unbounded,
            dec_hi_only,
            dec_both_full,
            dec_lo_only,
            DecimalInterval::try_from_scaled(0, Some(3), Some(4)).expect("ok"),
            dec_both_partial,
        ];
        for (i, a) in d_ladder.iter().enumerate() {
            assert!(a.verified_eq(&a.verified_clone()));
            for (j, b) in d_ladder.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a.verified_eq(b), i == j);
            }
        }
    }

    #[test]
    fn int_interval_ordering_and_intersection() {
        let unbounded =
            IntInterval::try_new(IntScalarKind::Integer, None, None).expect("unbounded");
        let bounded =
            IntInterval::try_new(IntScalarKind::Integer, Some(-5), Some(10)).expect("bounded");
        let lo_only = IntInterval::try_new(IntScalarKind::Integer, Some(3), None).expect("ok");
        let hi_only = IntInterval::try_new(IntScalarKind::Integer, None, Some(8)).expect("ok");
        let mid = IntInterval::try_new(IntScalarKind::Integer, Some(5), Some(7)).expect("ok");
        assert_eq!(
            lo_only.intersect_same_kind(&hi_only),
            Some(IntInterval::try_new(IntScalarKind::Integer, Some(3), Some(8)).expect("ok"))
        );
        assert_eq!(
            hi_only.intersect_same_kind(&lo_only),
            Some(IntInterval::try_new(IntScalarKind::Integer, Some(3), Some(8)).expect("ok"))
        );
        assert_eq!(unbounded.intersect_same_kind(&unbounded), Some(unbounded));
        assert_eq!(bounded.intersect_same_kind(&mid), Some(mid));
        assert_eq!(mid.intersect_same_kind(&bounded), Some(mid));
        assert_eq!(
            IntInterval::try_new(IntScalarKind::Integer, Some(0), Some(2))
                .expect("ok")
                .intersect_same_kind(&mid),
            None
        );

        let ladder = [
            unbounded,
            hi_only,
            bounded,
            lo_only,
            IntInterval::try_new(IntScalarKind::Integer, Some(3), Some(8)).expect("ok"),
            IntInterval::try_new(IntScalarKind::Duration, None, None).expect("ok"),
            IntInterval::try_new(IntScalarKind::Date, None, None).expect("ok"),
            IntInterval::try_new(IntScalarKind::DateTime, None, None).expect("ok"),
        ];
        for (i, a) in ladder.iter().enumerate() {
            assert!(a.verified_eq(&a.verified_clone()));
            for (j, b) in ladder.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a.verified_eq(b), i == j);
            }
        }
    }

    #[test]
    fn float_interval_construction_and_intersection() {
        assert_eq!(
            FloatInterval::try_from_f64(Some(f64::NAN), None),
            Err(SchemaError::NanEndpoint)
        );
        assert_eq!(
            FloatInterval::try_from_f64(None, Some(f64::NAN)),
            Err(SchemaError::NanEndpoint)
        );
        assert_eq!(
            FloatInterval::try_from_f64(Some(2.0), Some(1.0)),
            Err(SchemaError::InvertedInterval)
        );

        let neg_zero = FloatInterval::try_from_f64(Some(-0.0), Some(-0.0)).expect("canonical");
        assert_eq!(neg_zero.lo(), Some(f64c(0.0)));
        assert_eq!(neg_zero.hi(), Some(f64c(0.0)));
        assert_eq!(neg_zero.bounds(), (Some(f64c(0.0)), Some(f64c(0.0))));
        assert!(neg_zero.contains(f64c(-0.0)));
        assert!(!neg_zero.contains(f64c(1.0)));
        assert!(!neg_zero.contains(f64c(-1.0)));

        let unbounded = FloatInterval::try_new(None, None).expect("unbounded");
        assert!(unbounded.contains(f64c(f64::NEG_INFINITY)));
        assert!(unbounded.contains(f64c(f64::INFINITY)));

        let lo_only = FloatInterval::try_from_f64(Some(0.0), None).expect("ok");
        let hi_only = FloatInterval::try_from_f64(None, Some(10.0)).expect("ok");
        let mid = FloatInterval::try_from_f64(Some(2.5), Some(7.5)).expect("ok");
        let wide = FloatInterval::try_from_f64(Some(1.0), Some(9.0)).expect("ok");
        let disjoint = FloatInterval::try_from_f64(Some(20.0), Some(30.0)).expect("ok");

        assert_eq!(
            lo_only.intersect(&hi_only),
            Some(FloatInterval::try_from_f64(Some(0.0), Some(10.0)).expect("ok"))
        );
        assert_eq!(
            hi_only.intersect(&lo_only),
            Some(FloatInterval::try_from_f64(Some(0.0), Some(10.0)).expect("ok"))
        );
        assert_eq!(unbounded.intersect(&unbounded), Some(unbounded));
        assert_eq!(mid.intersect(&lo_only), Some(mid));
        assert_eq!(mid.intersect(&wide), Some(mid));
        assert_eq!(wide.intersect(&mid), Some(mid));
        assert_eq!(mid.intersect(&disjoint), None);
    }

    #[test]
    fn float_and_scalar_interval_ordering() {
        let unbounded = FloatInterval::try_new(None, None).expect("unbounded");
        let hi_only = FloatInterval::try_from_f64(None, Some(10.0)).expect("ok");
        let lo_only = FloatInterval::try_from_f64(Some(0.0), None).expect("ok");
        let neg_zero = FloatInterval::try_from_f64(Some(-0.0), Some(-0.0)).expect("canonical");
        let mid = FloatInterval::try_from_f64(Some(2.5), Some(7.5)).expect("ok");
        let disjoint = FloatInterval::try_from_f64(Some(20.0), Some(30.0)).expect("ok");

        let f_ladder = [unbounded, hi_only, lo_only, neg_zero, mid, disjoint];
        for (i, a) in f_ladder.iter().enumerate() {
            assert!(a.verified_eq(&a.verified_clone()));
            for (j, b) in f_ladder.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a.verified_eq(b), i == j);
            }
        }

        let s_int = ScalarInterval::Int(
            IntInterval::try_new(IntScalarKind::Integer, Some(0), Some(1)).expect("ok"),
        );
        let s_flt = ScalarInterval::Float(mid);
        let s_dec = ScalarInterval::Decimal(
            DecimalInterval::try_from_scaled(0, Some(0), Some(1)).expect("ok"),
        );
        let s_ladder = [s_int, s_flt, s_dec];
        for (i, a) in s_ladder.iter().enumerate() {
            assert!(a.verified_eq(&a.verified_clone()));
            for (j, b) in s_ladder.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a.verified_eq(b), i == j);
            }
        }
    }

    #[test]
    fn label_set_constructors_and_lookup() {
        assert_eq!(LabelSet::try_new(vec![]), Err(SchemaError::EmptyLabelSet));
        assert_eq!(
            LabelSet::try_new(vec!["b".to_owned(), "a".to_owned()]),
            Err(SchemaError::UnsortedLabel { index: 1 })
        );
        assert_eq!(
            LabelSet::try_new(vec!["a".to_owned(), "a".to_owned()]),
            Err(SchemaError::UnsortedLabel { index: 1 })
        );
        assert_eq!(
            LabelSet::from_unsorted(vec![]),
            Err(SchemaError::EmptyLabelSet)
        );
        assert_eq!(
            LabelSet::try_from_strs(&[]),
            Err(SchemaError::EmptyLabelSet)
        );

        let ls1 = LabelSet::try_from_strs(&["c", "a", "e", "c", "b"]).expect("valid");
        assert_eq!(ls1.len(), 4);
        assert_eq!(
            ls1.as_slice(),
            &[
                "a".to_owned(),
                "b".to_owned(),
                "c".to_owned(),
                "e".to_owned(),
            ]
        );
        assert!(ls1.contains("a"));
        assert!(ls1.contains("b"));
        assert!(ls1.contains("c"));
        assert!(ls1.contains("e"));
        assert!(!ls1.contains(""));
        assert!(!ls1.contains("d"));
        assert!(!ls1.contains("z"));
    }

    #[test]
    fn label_set_intersection_ordering_and_hash() {
        let ls1 = LabelSet::try_from_strs(&["a", "b", "c", "e"]).expect("valid");
        let ls2 =
            LabelSet::try_new(vec!["b".to_owned(), "d".to_owned(), "e".to_owned()]).expect("valid");
        let ls_inter = ls1.intersect(&ls2).expect("overlap");
        assert_eq!(ls_inter.as_slice(), &["b".to_owned(), "e".to_owned()]);
        assert_eq!(ls2.intersect(&ls1), Some(ls_inter));

        let ls3 = LabelSet::try_from_strs(&["x", "y"]).expect("valid");
        assert_eq!(ls1.intersect(&ls3), None);
        assert_eq!(ls3.intersect(&ls1), None);

        let a_only = LabelSet::try_from_strs(&["a"]).expect("valid");
        let ab = LabelSet::try_from_strs(&["a", "b"]).expect("valid");
        let ac = LabelSet::try_from_strs(&["a", "c"]).expect("valid");
        let ladder = [a_only, ab, ac, ls3];
        for (i, x) in ladder.iter().enumerate() {
            let cloned = x.clone();
            assert_eq!(x, &cloned);
            assert_eq!(hash_of(x), hash_of(&cloned));
            for (j, y) in ladder.iter().enumerate() {
                assert_eq!(x.cmp(y), i.cmp(&j));
                assert_eq!(x.partial_cmp(y), Some(i.cmp(&j)));
                assert_eq!(x == y, i == j);
            }
        }
        assert_ne!(hash_of(&ladder[0]), hash_of(&ladder[1]));
    }

    #[test]
    fn branch_list_invariants_and_ordering() {
        assert_eq!(
            BranchList::try_new(BranchKind::Union, vec![]),
            Err(SchemaError::TooFewBranches { actual: 0 })
        );
        assert_eq!(
            BranchList::try_new(BranchKind::Union, vec![Schema::regex("a")]),
            Err(SchemaError::TooFewBranches { actual: 1 })
        );
        assert_eq!(
            BranchList::try_new(BranchKind::Union, vec![Schema::empty(), Schema::regex("a")]),
            Err(SchemaError::DisallowedBranch { index: 0 })
        );

        let r_a = Schema::regex("a");
        let r_b = Schema::regex("b");
        let r_c = Schema::regex("c");
        let u_ab = Schema::try_union_branches(vec![r_a.clone(), r_b.clone()]).expect("valid");
        let i_ab =
            Schema::try_intersection_branches(vec![r_a.clone(), r_b.clone()]).expect("valid");

        assert_eq!(
            Schema::try_union_branches(vec![r_c.clone(), u_ab.clone()]),
            Err(SchemaError::DisallowedBranch { index: 1 })
        );
        assert_eq!(
            Schema::try_intersection_branches(vec![r_c.clone(), i_ab.clone()]),
            Err(SchemaError::DisallowedBranch { index: 1 })
        );
        assert_eq!(
            BranchList::try_new(BranchKind::Union, vec![r_b.clone(), r_a.clone()]),
            Err(SchemaError::UnsortedBranch { index: 1 })
        );
        assert_eq!(
            BranchList::try_new(BranchKind::Union, vec![r_a.clone(), r_a.clone()]),
            Err(SchemaError::UnsortedBranch { index: 1 })
        );

        // Cross-kind nesting + all allowed variants accepted
        let all_allowed = BranchList::try_new(
            BranchKind::Union,
            vec![
                Schema::try_interval(IntScalarKind::Integer, Some(0), Some(1)).expect("ok"),
                Schema::string(lb(1, 2), LenUnit::Chars, CharSet::single('a'), None),
                r_a.clone(),
                Schema::try_enumerated_strs(&["k"]).expect("ok"),
                Schema::collection(lb(0, 1), None, false, false),
                i_ab,
                Schema::canonicalized(Morphism::Trim, r_a.clone()),
            ],
        )
        .expect("all non-empty non-union variants allowed in Union");
        assert_eq!(all_allowed.kind(), BranchKind::Union);
        assert_eq!(all_allowed.len(), 7);
        assert_eq!(all_allowed.as_slice().len(), 7);

        let bl_u2 =
            BranchList::try_new(BranchKind::Union, vec![r_a.clone(), r_b.clone()]).expect("valid");
        let bl_u3 = BranchList::try_new(
            BranchKind::Union,
            vec![r_a.clone(), r_b.clone(), r_c.clone()],
        )
        .expect("valid");
        let bl_u2_ac =
            BranchList::try_new(BranchKind::Union, vec![r_a.clone(), r_c.clone()]).expect("valid");
        let bl_inter_pair =
            BranchList::try_new(BranchKind::Intersection, vec![r_a, r_b]).expect("valid");
        let bl_i_with_u =
            BranchList::try_new(BranchKind::Intersection, vec![r_c, u_ab]).expect("valid");
        assert_eq!(bl_i_with_u.kind(), BranchKind::Intersection);

        let ladder = [bl_u2, bl_u3, bl_u2_ac, bl_inter_pair];
        for (i, a) in ladder.iter().enumerate() {
            let cloned = a.clone();
            assert_eq!(a, &cloned);
            assert_eq!(hash_of(a), hash_of(&cloned));
            for (j, b) in ladder.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a == b, i == j);
            }
        }
        assert_ne!(hash_of(&ladder[0]), hash_of(&ladder[3]));
    }

    fn build_schema_ladder() -> Vec<Schema> {
        let s_empty = Schema::empty();
        let s_int = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let s_flt =
            Schema::try_float_canonical_interval(Some(f64c(0.0)), Some(f64c(1.0))).expect("ok");
        let s_dec = Schema::try_decimal_interval_scaled(2, Some(0), Some(100)).expect("ok");
        let ab = cs(vec![range('a', 'b')]);
        let s_str1 = Schema::string(lb(1, 5), LenUnit::Chars, CharSet::single('a'), None);
        let s_str2 = Schema::string(
            lb(1, 5),
            LenUnit::Chars,
            ab.clone(),
            Some(CharSet::single('a')),
        );
        let s_str3 = Schema::string(lb(1, 5), LenUnit::Chars, ab, Some(CharSet::single('b')));
        let s_str4 = Schema::string(lb(1, 5), LenUnit::Bytes, CharSet::single('a'), None);
        let s_str5 = Schema::string(lb(2, 5), LenUnit::Chars, CharSet::single('a'), None);
        let s_rx1 = Schema::regex("a");
        let s_rx2 = Schema::regex("b");
        let s_enum = Schema::try_enumerated(vec!["x".to_owned(), "a".to_owned()]).expect("ok");
        let s_col1 = Schema::collection(lb(0, 5), None, false, false);
        let s_col2 = Schema::collection(lb(0, 5), Some(s_int.clone()), false, false);
        let s_col3 = Schema::collection(lb(0, 5), Some(s_flt.clone()), false, false);
        let s_col4 = Schema::collection(lb(0, 5), None, false, true);
        let s_col5 = Schema::collection(lb(0, 5), None, true, false);
        let s_col6 = Schema::collection(lb(1, 5), None, false, false);
        let s_union = Schema::try_union_branches(vec![s_rx1.clone(), s_rx2.clone()]).expect("ok");
        let s_inter =
            Schema::try_intersection_branches(vec![s_rx1.clone(), s_rx2.clone()]).expect("ok");
        let s_can1 = Schema::canonicalized(Morphism::Trim, s_rx1.clone());
        let s_can2 = Schema::canonicalized(Morphism::Trim, s_rx2.clone());
        let s_can3 = Schema::canonicalized(Morphism::AsciiLowercase, s_rx1.clone());

        vec![
            s_empty, s_int, s_flt, s_dec, s_str1, s_str2, s_str3, s_str4, s_str5, s_rx1, s_rx2,
            s_enum, s_col1, s_col2, s_col3, s_col4, s_col5, s_col6, s_union, s_inter, s_can1,
            s_can2, s_can3,
        ]
    }

    #[test]
    fn schema_fallible_constructors_and_full_ordering_hash() {
        assert_eq!(
            Schema::try_interval(IntScalarKind::Integer, Some(5), Some(1)),
            Err(SchemaError::InvertedInterval)
        );
        assert_eq!(
            Schema::try_float_interval(Some(f64::NAN), None),
            Err(SchemaError::NanEndpoint)
        );
        assert_eq!(
            Schema::try_float_canonical_interval(Some(f64c(5.0)), Some(f64c(1.0))),
            Err(SchemaError::InvertedInterval)
        );
        assert_eq!(
            Schema::try_decimal_interval(
                Some(DecimalBound::new(5, 0)),
                Some(DecimalBound::new(1, 0)),
            ),
            Err(SchemaError::InvertedInterval)
        );
        assert_eq!(
            Schema::try_decimal_interval_scaled(2, Some(5), Some(1)),
            Err(SchemaError::InvertedInterval)
        );
        assert_eq!(
            Schema::try_enumerated(vec![]),
            Err(SchemaError::EmptyLabelSet)
        );
        assert_eq!(
            Schema::try_enumerated_strs(&[]),
            Err(SchemaError::EmptyLabelSet)
        );

        let ladder = build_schema_ladder();
        for (i, a) in ladder.iter().enumerate() {
            let cloned = a.clone();
            assert_eq!(a, &cloned);
            assert_eq!(hash_of(a), hash_of(&cloned));
            assert_eq!(a.is_empty(), i == 0);
            for (j, b) in ladder.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(a == b, i == j);
            }
        }

        let mut hashes: Vec<u64> = ladder.iter().map(hash_of).collect();
        hashes.sort_unstable();
        hashes.dedup();
        assert_eq!(hashes.len(), ladder.len());

        // Also cover `cmp_opt_charset(None, Some(_))` and `cmp_opt_charset(Some(_), None)`
        // with matching `(len, unit, alphabet)`.
        let ab = cs(vec![range('a', 'b')]);
        let ab_none = Schema::string(lb(1, 5), LenUnit::Chars, ab.clone(), None);
        let ab_first = Schema::string(lb(1, 5), LenUnit::Chars, ab, Some(CharSet::single('a')));
        assert_eq!(ab_none.cmp(&ab_first), Ordering::Less);
        assert_eq!(ab_first.cmp(&ab_none), Ordering::Greater);
    }

    #[test]
    #[expect(clippy::indexing_slicing, reason = "fixed-length test ladder")]
    fn schema_view_covers_every_variant() {
        let ladder = build_schema_ladder();
        assert_eq!(view_tag(&ladder[0].view()), "empty");
        assert_eq!(view_tag(&ladder[1].view()), "interval");
        assert_eq!(view_tag(&ladder[3].view()), "interval");
        assert_eq!(view_tag(&ladder[4].view()), "str:no-first");
        assert_eq!(view_tag(&ladder[5].view()), "str:first");
        assert_eq!(view_tag(&ladder[9].view()), "regex");
        assert_eq!(view_tag(&ladder[11].view()), "enumerated");
        assert_eq!(view_tag(&ladder[12].view()), "collection:no-el");
        assert_eq!(view_tag(&ladder[13].view()), "collection:el");
        assert_eq!(view_tag(&ladder[18].view()), "union");
        assert_eq!(view_tag(&ladder[19].view()), "intersection");
        assert_eq!(view_tag(&ladder[20].view()), "canonicalized");
    }

    #[test]
    fn schema_union_flattens_dedups_absorbs_empty_and_is_confluent() {
        assert_eq!(Schema::union(vec![]), Schema::empty());
        assert_eq!(
            Schema::union(vec![Schema::empty(), Schema::empty()]),
            Schema::empty()
        );

        let r_a = Schema::regex("a");
        let r_b = Schema::regex("b");
        let r_c = Schema::regex("c");

        assert_eq!(Schema::union_pair(Schema::empty(), r_a.clone()), r_a);
        assert_eq!(Schema::union_pair(r_a.clone(), r_a.clone()), r_a);

        let u_ab = Schema::union_pair(r_b.clone(), r_a.clone());
        let u_ba = Schema::union_pair(r_a.clone(), r_b.clone());
        assert_eq!(u_ab, u_ba);

        let nested = Schema::union(vec![r_c.clone(), u_ab, Schema::empty(), r_b.clone()]);
        assert_eq!(
            nested,
            Schema::try_union_branches(vec![r_a, r_b, r_c]).expect("flat sorted union")
        );
    }

    #[test]
    fn schema_intersect_intervals_and_decimals() {
        assert_eq!(Schema::intersect_many(vec![]), None);

        let int_a = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let int_b = Schema::try_interval(IntScalarKind::Integer, Some(5), Some(15)).expect("ok");
        let int_c = Schema::try_interval(IntScalarKind::Integer, Some(20), Some(30)).expect("ok");
        assert_eq!(
            Schema::intersect_many(vec![int_a.clone()]),
            Some(int_a.clone())
        );
        assert_eq!(
            Schema::intersect(int_a.clone(), int_b.clone()),
            Schema::try_interval(IntScalarKind::Integer, Some(5), Some(10)).expect("ok")
        );
        assert_eq!(
            Schema::intersect(int_a.clone(), int_b.clone()),
            Schema::intersect(int_b, int_a.clone())
        );
        assert_eq!(Schema::intersect(int_a.clone(), int_c), Schema::empty());
        assert_eq!(
            Schema::intersect(Schema::empty(), int_a.clone()),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(int_a.clone(), Schema::empty()),
            Schema::empty()
        );

        let dur1 = Schema::try_interval(IntScalarKind::Duration, Some(10), Some(50)).expect("ok");
        let dur2 = Schema::try_interval(IntScalarKind::Duration, Some(30), Some(80)).expect("ok");
        assert_eq!(
            Schema::intersect(dur1.clone(), dur2),
            Schema::try_interval(IntScalarKind::Duration, Some(30), Some(50)).expect("ok")
        );
        assert_eq!(
            Schema::intersect(
                dur1.clone(),
                Schema::try_interval(IntScalarKind::Duration, Some(60), Some(90)).expect("ok"),
            ),
            Schema::empty()
        );
        assert_eq!(Schema::intersect(int_a, dur1), Schema::empty());

        let d_s1 = Schema::try_decimal_interval_scaled(1, Some(15), Some(55)).expect("ok");
        let d_s1b = Schema::try_decimal_interval_scaled(1, Some(25), Some(65)).expect("ok");
        assert_eq!(
            Schema::intersect(d_s1.clone(), d_s1b),
            Schema::try_decimal_interval_scaled(1, Some(25), Some(55)).expect("ok")
        );
        assert_eq!(
            Schema::intersect(
                d_s1.clone(),
                Schema::try_decimal_interval_scaled(1, Some(75), Some(85)).expect("ok"),
            ),
            Schema::empty()
        );

        let d_s2 = Schema::try_decimal_interval_scaled(2, Some(225), Some(475)).expect("ok");
        assert_eq!(
            Schema::intersect(d_s1.clone(), d_s2.clone()),
            Schema::try_decimal_interval_scaled(2, Some(225), Some(475)).expect("ok")
        );
        assert_eq!(
            Schema::intersect(d_s2.clone(), d_s1.clone()),
            Schema::intersect(d_s1.clone(), d_s2.clone())
        );
        let d_lo_only = Schema::try_decimal_interval_scaled(1, Some(25), None).expect("ok");
        let d_hi_only = Schema::try_decimal_interval_scaled(2, None, Some(375)).expect("ok");
        assert_eq!(
            Schema::intersect(d_lo_only, d_hi_only),
            Schema::try_decimal_interval_scaled(2, Some(250), Some(375)).expect("ok")
        );
        let d_hi_disjoint =
            Schema::try_decimal_interval_scaled(2, Some(600), Some(700)).expect("ok");
        assert_eq!(Schema::intersect(d_s1, d_hi_disjoint), Schema::empty());
        let d_big_lo = Schema::try_decimal_interval_scaled(0, Some(i128::MAX), None).expect("ok");
        let d_big_hi = Schema::try_decimal_interval_scaled(0, None, Some(i128::MAX)).expect("ok");
        // `[i128::MAX, +inf)@s0` lies strictly above `[2.25, 4.75]@s2` -> disjoint (`Empty`),
        // while `(-inf, i128::MAX]@s0` strictly contains `[2.25, 4.75]@s2` -> fuses to `d_s2`.
        assert_eq!(Schema::intersect(d_big_lo, d_s2.clone()), Schema::empty());
        assert_eq!(
            Schema::intersect(d_big_hi, d_s2),
            Schema::try_decimal_interval_scaled(2, Some(225), Some(475)).expect("ok")
        );
    }

    #[test]
    fn schema_intersect_decimal_cross_scale_overflow_disjoint_and_associative() {
        // Exact Fable M5 witness:
        // X = Decimal{0}[-1e9, +inf), Y = Decimal{0}(-inf, 5], Z = Decimal{30}(-inf, 1].
        // With reduced per-endpoint scales, both associations fuse to the exact same
        // single canonical `DecimalInterval`.
        let m5_x = Schema::try_decimal_interval_scaled(0, Some(-1_000_000_000), None).expect("ok");
        let m5_y = Schema::try_decimal_interval_scaled(0, None, Some(5)).expect("ok");
        let m5_z = Schema::try_decimal_interval_scaled(30, None, Some(1)).expect("ok");
        let m5_expected = Schema::try_decimal_interval(
            Some(DecimalBound::new(-1_000_000_000, 0)),
            Some(DecimalBound::new(1, 30)),
        )
        .expect("ok");
        assert_eq!(
            Schema::intersect(Schema::intersect(m5_x.clone(), m5_y.clone()), m5_z.clone()),
            m5_expected
        );
        assert_eq!(
            Schema::intersect(m5_x.clone(), Schema::intersect(m5_y, m5_z.clone())),
            m5_expected
        );
        assert_eq!(Schema::intersect(m5_x.clone(), m5_z.clone()), m5_expected);
        assert_eq!(Schema::intersect(m5_z, m5_x), m5_expected);

        // Exact counterexample surfaced by `fuzz_schema_proptest` (`FM-04`):
        let a = Schema::try_decimal_interval_scaled(
            1,
            Some(85_404_201_893_882_594_751_592_058_335_816_335_424),
            Some(85_404_201_893_882_594_751_592_058_335_816_335_424),
        )
        .expect("ok");
        let b = Schema::try_decimal_interval_scaled(
            4,
            Some(-6),
            Some(145_454_031_350_518_580_846_454_704_124_408_643_648),
        )
        .expect("ok");
        let c = Schema::try_decimal_interval_scaled(0, None, Some(7)).expect("ok");
        assert_eq!(Schema::intersect(a.clone(), b.clone()), Schema::empty());
        assert_eq!(
            Schema::intersect(Schema::intersect(a.clone(), b.clone()), c.clone()),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(a, Schema::intersect(b, c)),
            Schema::empty()
        );

        // Extreme cross-scale intersections always fuse without overflow or `Incompatible`.
        let hi_pos = Schema::try_decimal_interval_scaled(0, Some(i128::MAX), None).expect("ok");
        let wide_lo_only = Schema::try_decimal_interval_scaled(2, Some(1), None).expect("ok");
        assert_eq!(
            Schema::intersect(hi_pos.clone(), wide_lo_only.clone()),
            hi_pos
        );

        let lo_neg = Schema::try_decimal_interval_scaled(0, None, Some(i128::MIN)).expect("ok");
        let wide_hi_only = Schema::try_decimal_interval_scaled(2, None, Some(475)).expect("ok");
        assert_eq!(
            Schema::intersect(lo_neg.clone(), wide_lo_only.clone()),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(lo_neg.clone(), wide_hi_only.clone()),
            lo_neg
        );

        let open_from_min =
            Schema::try_decimal_interval_scaled(0, Some(i128::MIN), None).expect("ok");
        assert_eq!(
            Schema::intersect(open_from_min.clone(), wide_lo_only.clone()),
            wide_lo_only
        );
        assert_eq!(
            Schema::intersect(open_from_min, wide_hi_only),
            Schema::try_decimal_interval(
                Some(DecimalBound::new(i128::MIN, 0)),
                Some(DecimalBound::new(475, 2)),
            )
            .expect("ok")
        );

        let open_to_max =
            Schema::try_decimal_interval_scaled(0, None, Some(i128::MAX)).expect("ok");
        assert_eq!(
            Schema::intersect(open_to_max, wide_lo_only),
            Schema::try_decimal_interval(
                Some(DecimalBound::new(1, 2)),
                Some(DecimalBound::new(i128::MAX, 0)),
            )
            .expect("ok")
        );

        // Real 96-bit `rust_decimal::Decimal` range extremes across scales 0 and 10.
        let max_dec = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_i128;
        let d_max_s0 =
            Schema::try_decimal_interval_scaled(0, Some(max_dec), Some(max_dec)).expect("ok");
        let d_small_s10 =
            Schema::try_decimal_interval_scaled(10, Some(1), Some(10_000_000_001)).expect("ok");
        assert_eq!(Schema::intersect(d_max_s0, d_small_s10), Schema::empty());
    }

    #[test]
    fn schema_intersect_decimal_cross_scale_overflow_subsumption() {
        let sub_a =
            Schema::try_decimal_interval_scaled(1, None, Some(i128::from(i64::MAX))).expect("ok");
        let sub_b =
            Schema::try_decimal_interval_scaled(0, None, Some(i128::from(i64::MIN))).expect("ok");
        let sub_c = Schema::try_decimal_interval_scaled(0, Some(i128::MIN), Some(5)).expect("ok");
        let sub_expected =
            Schema::try_decimal_interval_scaled(0, Some(i128::MIN), Some(i128::from(i64::MIN)))
                .expect("ok");
        assert_eq!(
            Schema::intersect(
                Schema::intersect(sub_a.clone(), sub_b.clone()),
                sub_c.clone()
            ),
            sub_expected
        );
        assert_eq!(
            Schema::intersect(sub_a, Schema::intersect(sub_b, sub_c)),
            sub_expected
        );

        let wide_hi_s2 = Schema::try_decimal_interval_scaled(2, None, Some(201)).expect("ok");
        let wide_lo_s2 = Schema::try_decimal_interval_scaled(2, Some(201), None).expect("ok");
        let narrow_sub_hi =
            Schema::try_decimal_interval_scaled(0, Some(i128::MIN), Some(2)).expect("ok");
        let narrow_over_hi =
            Schema::try_decimal_interval_scaled(0, Some(i128::MIN), Some(5)).expect("ok");
        let narrow_sub_lo =
            Schema::try_decimal_interval_scaled(0, Some(3), Some(i128::MAX)).expect("ok");
        let narrow_under_lo =
            Schema::try_decimal_interval_scaled(0, Some(1), Some(i128::MAX)).expect("ok");
        assert_eq!(
            Schema::intersect(narrow_sub_hi.clone(), wide_hi_s2.clone()),
            narrow_sub_hi
        );
        assert_eq!(
            Schema::intersect(narrow_over_hi, wide_hi_s2),
            Schema::try_decimal_interval(
                Some(DecimalBound::new(i128::MIN, 0)),
                Some(DecimalBound::new(201, 2)),
            )
            .expect("ok")
        );
        assert_eq!(
            Schema::intersect(narrow_sub_lo.clone(), wide_lo_s2.clone()),
            narrow_sub_lo
        );
        assert_eq!(
            Schema::intersect(narrow_under_lo, wide_lo_s2),
            Schema::try_decimal_interval(
                Some(DecimalBound::new(201, 2)),
                Some(DecimalBound::new(i128::MAX, 0)),
            )
            .expect("ok")
        );
    }

    #[test]
    fn schema_intersect_floats_enums_nesting_and_many() {
        let int_a = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let int_b = Schema::try_interval(IntScalarKind::Integer, Some(5), Some(15)).expect("ok");
        let int_c = Schema::try_interval(IntScalarKind::Integer, Some(20), Some(30)).expect("ok");

        let flt1 = Schema::try_float_interval(Some(0.0), Some(5.0)).expect("ok");
        let flt2 = Schema::try_float_interval(Some(2.0), Some(8.0)).expect("ok");
        let flt3 = Schema::try_float_interval(Some(10.0), Some(20.0)).expect("ok");
        assert_eq!(
            Schema::intersect(flt1.clone(), flt2),
            Schema::try_float_interval(Some(2.0), Some(5.0)).expect("ok")
        );
        assert_eq!(Schema::intersect(flt1, flt3), Schema::empty());

        let e1 = Schema::try_enumerated_strs(&["a", "b", "c"]).expect("ok");
        let e2 = Schema::try_enumerated_strs(&["b", "c", "d"]).expect("ok");
        let e3 = Schema::try_enumerated_strs(&["x"]).expect("ok");
        assert_eq!(
            Schema::intersect(e1.clone(), e2),
            Schema::try_enumerated_strs(&["b", "c"]).expect("ok")
        );
        assert_eq!(Schema::intersect(e1, e3), Schema::empty());

        let r_a = Schema::regex("a");
        let r_b = Schema::regex("b");
        let r_c = Schema::regex("c");
        let s_chars = Schema::string(lb(1, 5), LenUnit::Chars, CharSet::full(), None);
        let s_bytes = Schema::string(lb(1, 5), LenUnit::Bytes, CharSet::full(), None);
        let inter_ab = Schema::intersect(r_a.clone(), r_b.clone());
        let inter_flat = Schema::intersect(inter_ab.clone(), r_c.clone());
        assert_eq!(
            inter_flat,
            Schema::try_intersection_branches(vec![r_a.clone(), r_b, r_c]).expect("flat")
        );
        assert_eq!(Schema::intersect(inter_ab, int_a.clone()), Schema::empty());
        assert_eq!(
            Schema::intersect(inter_flat.clone(), int_c.clone()),
            Schema::empty()
        );
        assert_eq!(Schema::intersect(int_c, inter_flat), Schema::empty());
        assert_eq!(Schema::intersect(r_a.clone(), r_a.clone()), r_a);
        assert_eq!(
            Schema::intersect_many(vec![s_chars.clone(), s_bytes.clone(), r_a.clone()]),
            Some(
                Schema::try_intersection_branches(vec![s_chars, s_bytes, r_a.clone()]).expect("ok")
            )
        );
        assert_eq!(
            Schema::intersect_many(vec![int_a, int_b, r_a]),
            Some(Schema::empty())
        );
    }

    #[test]
    fn schema_intersect_string_fusion_cases() {
        let az = cs(vec![range('a', 'z')]);
        let digits = cs(vec![range('0', '9')]);
        let am = cs(vec![range('a', 'm')]);
        let mz = cs(vec![range('m', 'z')]);
        let only_m = CharSet::single('m');

        let s_chars = Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), None);
        let s_bytes = Schema::string(lb(1, 5), LenUnit::Bytes, az.clone(), None);
        // Pure-ASCII cross-unit strings have identical char/byte lengths and fuse directly.
        assert_eq!(Schema::intersect(s_chars.clone(), s_bytes.clone()), s_chars);
        assert_eq!(Schema::intersect(s_bytes, s_chars.clone()), s_chars);
        assert_eq!(
            Schema::intersect(
                s_chars.clone(),
                Schema::string(lb(6, 10), LenUnit::Chars, az.clone(), None),
            ),
            Schema::empty()
        );

        let empty_str_chars =
            Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None);
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Chars, az.clone(), None),
                Schema::string(lb(0, 5), LenUnit::Chars, digits.clone(), None),
            ),
            empty_str_chars
        );
        assert_eq!(
            Schema::intersect(
                s_chars.clone(),
                Schema::string(lb(1, 5), LenUnit::Chars, digits.clone(), None),
            ),
            Schema::empty()
        );

        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, am.clone(), None),
                Schema::string(lb(1, 5), LenUnit::Chars, mz, None),
            ),
            Schema::string(lb(1, 5), LenUnit::Chars, only_m, None)
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(az.clone())),
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), None),
            ),
            s_chars
        );
        assert_eq!(
            Schema::intersect(
                s_chars,
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(am.clone())),
            ),
            Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(am))
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Chars, az.clone(), Some(digits.clone())),
                Schema::string(lb(0, 5), LenUnit::Chars, az.clone(), None),
            ),
            empty_str_chars
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(digits)),
                Schema::string(lb(1, 5), LenUnit::Chars, az, None),
            ),
            Schema::empty()
        );
    }

    #[test]
    fn schema_intersect_string_dual_first_and_zero_len() {
        let az = cs(vec![range('a', 'z')]);
        let digits = cs(vec![range('0', '9')]);
        let am = cs(vec![range('a', 'm')]);
        let mz = cs(vec![range('m', 'z')]);
        let only_m = CharSet::single('m');
        let empty_str_chars =
            Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None);

        assert_eq!(
            Schema::intersect(
                Schema::string(
                    lb(0, 5),
                    LenUnit::Chars,
                    az.clone(),
                    Some(CharSet::single('a'))
                ),
                Schema::string(
                    lb(0, 5),
                    LenUnit::Chars,
                    az.clone(),
                    Some(CharSet::single('z'))
                ),
            ),
            empty_str_chars
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(
                    lb(1, 5),
                    LenUnit::Chars,
                    az.clone(),
                    Some(CharSet::single('a'))
                ),
                Schema::string(
                    lb(1, 5),
                    LenUnit::Chars,
                    az.clone(),
                    Some(CharSet::single('z'))
                ),
            ),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Chars, az.clone(), Some(digits.clone())),
                Schema::string(lb(0, 5), LenUnit::Chars, az.clone(), Some(digits.clone())),
            ),
            empty_str_chars
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(digits.clone())),
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(digits)),
            ),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(am.clone())),
                Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(mz)),
            ),
            Schema::string(lb(1, 5), LenUnit::Chars, az.clone(), Some(only_m))
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 0), LenUnit::Chars, am, Some(CharSet::single('a'))),
                Schema::string(lb(0, 5), LenUnit::Chars, az, None),
            ),
            empty_str_chars
        );
    }

    #[test]
    fn schema_intersect_collection_fusion_cases() {
        let e_low = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let e_mid = Schema::try_interval(IntScalarKind::Integer, Some(5), Some(15)).expect("ok");
        let e_high = Schema::try_interval(IntScalarKind::Integer, Some(20), Some(30)).expect("ok");
        let empty_coll = Schema::collection(LenBound::exact(0), None, false, false);

        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(0, 2), None, false, false),
                Schema::collection(lb(3, 5), None, false, false),
            ),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(1, 5), None, true, false),
                Schema::collection(lb(2, 4), None, false, true),
            ),
            Schema::collection(lb(2, 4), None, true, true)
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(1, 5), Some(e_low.clone()), false, false),
                Schema::collection(lb(2, 4), None, true, false),
            ),
            Schema::collection(lb(2, 4), Some(e_low.clone()), true, false)
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(1, 5), None, false, true),
                Schema::collection(lb(2, 4), Some(e_low.clone()), false, false),
            ),
            Schema::collection(lb(2, 4), Some(e_low.clone()), false, true)
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(1, 5), Some(e_low.clone()), false, false),
                Schema::collection(lb(1, 5), Some(e_mid), false, false),
            ),
            Schema::collection(
                lb(1, 5),
                Some(Schema::try_interval(IntScalarKind::Integer, Some(5), Some(10)).expect("ok")),
                false,
                false,
            )
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(0, 5), Some(e_low.clone()), true, true),
                Schema::collection(lb(0, 5), Some(e_high.clone()), false, false),
            ),
            empty_coll
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(1, 5), Some(e_low.clone()), false, false),
                Schema::collection(lb(1, 5), Some(e_high), false, false),
            ),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(0, 0), Some(e_low.clone()), true, true),
                Schema::collection(lb(0, 5), None, false, false),
            ),
            empty_coll
        );
        assert_eq!(
            Schema::intersect(
                Schema::collection(lb(0, 5), Some(e_low), true, true),
                Schema::collection(lb(0, 0), None, false, false),
            ),
            empty_coll
        );
    }

    #[test]
    fn schema_collection_and_canonicalized_canonical_empty_cases() {
        let within_1_5 =
            Schema::try_interval(IntScalarKind::Integer, Some(1), Some(5)).expect("ok");
        let empty_coll = Schema::collection(LenBound::exact(0), None, false, false);
        assert_eq!(
            empty_coll.view(),
            SchemaView::Collection {
                len: LenBound::exact(0),
                element: None,
                sorted: false,
                unique: false,
            }
        );

        let zero_to_five_empty_el = Schema::collection(lb(0, 5), Some(Schema::empty()), true, true);
        assert_eq!(zero_to_five_empty_el, empty_coll);
        assert!(!zero_to_five_empty_el.is_empty());
        assert_eq!(
            zero_to_five_empty_el.view(),
            SchemaView::Collection {
                len: LenBound::exact(0),
                element: None,
                sorted: false,
                unique: false,
            }
        );

        let one_to_five_empty_el =
            Schema::collection(lb(1, 5), Some(Schema::empty()), false, false);
        assert_eq!(one_to_five_empty_el, Schema::empty());
        assert!(one_to_five_empty_el.is_empty());

        let exact_zero_with_el =
            Schema::collection(LenBound::exact(0), Some(within_1_5), true, true);
        assert_eq!(exact_zero_with_el, empty_coll);
        assert_eq!(
            exact_zero_with_el.view(),
            SchemaView::Collection {
                len: LenBound::exact(0),
                element: None,
                sorted: false,
                unique: false,
            }
        );

        let exact_zero_no_el = Schema::collection(LenBound::exact(0), None, true, true);
        assert_eq!(exact_zero_no_el, empty_coll);
        assert_eq!(
            exact_zero_no_el.view(),
            SchemaView::Collection {
                len: LenBound::exact(0),
                element: None,
                sorted: false,
                unique: false,
            }
        );

        let canon_trim_empty = Schema::canonicalized(Morphism::Trim, Schema::empty());
        assert_eq!(canon_trim_empty, Schema::empty());
        assert!(canon_trim_empty.is_empty());
        assert_eq!(
            Schema::canonicalized(Morphism::AsciiLowercase, Schema::empty()),
            Schema::empty()
        );
        assert_eq!(
            Schema::canonicalized(Morphism::AsciiUppercase, Schema::empty()),
            Schema::empty()
        );
    }

    #[test]
    fn schema_string_canonicalization_cases() {
        let digits = cs(vec![range('0', '9')]);
        let alpha = cs(vec![range('A', 'Z'), range('a', 'z')]);
        let alnum = cs(vec![range('0', '9'), range('A', 'Z'), range('a', 'z')]);
        let am = cs(vec![range('a', 'm')]);
        let gz = cs(vec![range('g', 'z')]);
        let gm = cs(vec![range('g', 'm')]);
        let nz = cs(vec![range('n', 'z')]);
        let az = cs(vec![range('a', 'z')]);
        let empty_str = Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None);

        // Disjoint first ∩ alphabet with lo >= 1 -> Empty.
        assert_eq!(
            Schema::string(
                lb(1, 5),
                LenUnit::Chars,
                digits.clone(),
                Some(alpha.clone())
            ),
            Schema::empty()
        );
        // Disjoint first ∩ alphabet with lo == 0 -> canonical `{""}` regardless of unit.
        assert_eq!(
            Schema::string(
                lb(0, 5),
                LenUnit::Chars,
                digits.clone(),
                Some(alpha.clone())
            ),
            empty_str
        );
        assert_eq!(
            Schema::string(
                lb(0, 5),
                LenUnit::Bytes,
                digits.clone(),
                Some(alpha.clone())
            ),
            empty_str
        );
        // Zero-max collapses unit, alphabet, and first to canonical `{""}`.
        assert_eq!(
            Schema::string(lb(0, 0), LenUnit::Bytes, digits.clone(), Some(alpha)),
            empty_str
        );
        // Redundant first (alnum ∩ digit == digit) strips `first` to `None`.
        assert_eq!(
            Schema::string(
                lb(1, 5),
                LenUnit::Chars,
                digits.clone(),
                Some(alnum.clone())
            ),
            Schema::string(lb(1, 5), LenUnit::Chars, digits.clone(), None)
        );
        // Proper subset first is retained; overlapping superset first is intersected with alphabet.
        assert_eq!(
            Schema::string(lb(1, 5), LenUnit::Chars, am.clone(), Some(gz)),
            Schema::string(lb(1, 5), LenUnit::Chars, am.clone(), Some(gm))
        );
        assert_eq!(
            view_tag(&Schema::string(lb(1, 5), LenUnit::Chars, alnum, Some(digits)).view()),
            "str:first"
        );
        // Canonical inputs fusing via `fuse_str_schemas` where `first` becomes disjoint from `a1 ∩ a2`.
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Chars, az.clone(), Some(am.clone())),
                Schema::string(lb(0, 5), LenUnit::Chars, nz.clone(), None),
            ),
            empty_str
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, az, Some(am)),
                Schema::string(lb(1, 5), LenUnit::Chars, nz, None),
            ),
            Schema::empty()
        );
        // Cross-unit empty-string collapse: `Str(0..=0, Chars)` denotes `{""}` regardless of unit.
        let bytes_1_4 = Schema::string(lb(1, 4), LenUnit::Bytes, CharSet::full(), None);
        let bytes_0_4 = Schema::string(lb(0, 4), LenUnit::Bytes, CharSet::full(), None);
        assert_eq!(
            Schema::intersect(empty_str.clone(), bytes_1_4.clone()),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(bytes_1_4, empty_str.clone()),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(empty_str.clone(), bytes_0_4.clone()),
            empty_str
        );
        assert_eq!(Schema::intersect(bytes_0_4, empty_str.clone()), empty_str);
    }

    #[test]
    fn schema_intersect_cross_unit_str_disjoint() {
        let full = CharSet::full();

        // Fable L1 witnesses: uninhabited cross-unit intersections collapse to `Empty`.
        // (1) `4 * c_hi < b_lo`: exact(1) Chars (<= 4 bytes) ∩ exact(5) Bytes == Empty.
        let c_exact_1 = Schema::string(LenBound::exact(1), LenUnit::Chars, full.clone(), None);
        let b_exact_5 = Schema::string(LenBound::exact(5), LenUnit::Bytes, full.clone(), None);
        assert_eq!(
            Schema::intersect(c_exact_1.clone(), b_exact_5.clone()),
            Schema::empty()
        );
        assert_eq!(Schema::intersect(b_exact_5, c_exact_1), Schema::empty());

        // (2) `b_hi < c_lo`: exact(3) Chars (>= 3 bytes) ∩ 0..=2 Bytes == Empty.
        let c_exact_3 = Schema::string(LenBound::exact(3), LenUnit::Chars, full.clone(), None);
        let b_0_2 = Schema::string(lb(0, 2), LenUnit::Bytes, full.clone(), None);
        assert_eq!(
            Schema::intersect(c_exact_3.clone(), b_0_2.clone()),
            Schema::empty()
        );
        assert_eq!(Schema::intersect(b_0_2, c_exact_3), Schema::empty());

        // Tight boundaries remain inhabited (`4 * c_hi == b_lo` and `b_hi == c_lo`).
        let b_exact_4 = Schema::string(LenBound::exact(4), LenUnit::Bytes, full.clone(), None);
        assert_eq!(
            view_tag(
                &Schema::intersect(
                    Schema::string(LenBound::exact(1), LenUnit::Chars, full.clone(), None),
                    b_exact_4,
                )
                .view()
            ),
            "intersection"
        );
        assert_eq!(
            view_tag(
                &Schema::intersect(
                    Schema::string(LenBound::exact(2), LenUnit::Chars, full.clone(), None),
                    Schema::string(lb(0, 2), LenUnit::Bytes, full.clone(), None),
                )
                .view()
            ),
            "intersection"
        );

        // Overflow guard in `cross_unit_str_disjoint`: `c_hi > usize::MAX / 4` stays inhabited,
        // while `c_hi == usize::MAX / 4` with `b_lo == c_hi * 4 + 1` collapses to `Empty`.
        let q = usize::MAX >> 2;
        assert_eq!(
            view_tag(
                &Schema::intersect(
                    Schema::string(lb(1, usize::MAX), LenUnit::Chars, full.clone(), None),
                    Schema::string(lb(1, 5), LenUnit::Bytes, full.clone(), None),
                )
                .view()
            ),
            "intersection"
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, q), LenUnit::Chars, full.clone(), None),
                Schema::string(lb(q * 4 + 1, usize::MAX), LenUnit::Bytes, full, None),
            ),
            Schema::empty()
        );
    }

    #[test]
    fn schema_intersect_cross_unit_str_alphabet_and_ascii_fusion() {
        let empty_str = Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None);
        let greek_alpha = cs(vec![range('α', 'γ')]);
        let greek_delta = cs(vec![range('δ', 'ζ')]);
        let ascii_max = cs(vec![range('\u{0000}', '\u{007F}')]);
        let latin1_edge = cs(vec![range('\u{0000}', '\u{0080}')]);

        // Disjoint cross-unit alphabets collapse to `{""}` when 0 is allowed by both, else `Empty`.
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Chars, greek_alpha.clone(), None),
                Schema::string(lb(0, 5), LenUnit::Bytes, greek_delta.clone(), None),
            ),
            empty_str
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Bytes, greek_delta.clone(), None),
                Schema::string(lb(0, 5), LenUnit::Chars, greek_alpha.clone(), None),
            ),
            empty_str
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 5), LenUnit::Chars, greek_alpha.clone(), None),
                Schema::string(lb(0, 5), LenUnit::Bytes, greek_delta.clone(), None),
            ),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(0, 5), LenUnit::Chars, greek_alpha, None),
                Schema::string(lb(1, 5), LenUnit::Bytes, greek_delta, None),
            ),
            Schema::empty()
        );

        // Pure-ASCII intersected alphabet fuses cross-unit `Chars` + `Bytes` into `Chars`.
        let mixed_chars = Schema::string(lb(1, 5), LenUnit::Chars, latin1_edge.clone(), None);
        let ascii_bytes = Schema::string(lb(2, 4), LenUnit::Bytes, ascii_max.clone(), None);
        let expected_ascii = Schema::string(lb(2, 4), LenUnit::Chars, ascii_max, None);
        assert_eq!(
            Schema::intersect(mixed_chars.clone(), ascii_bytes.clone()),
            expected_ascii
        );
        assert_eq!(Schema::intersect(ascii_bytes, mixed_chars), expected_ascii);

        // Max scalar `'\u{0080}'` is 2-byte UTF-8 (NOT pure-ASCII) -> stays `Intersection`.
        assert_eq!(
            view_tag(
                &Schema::intersect(
                    Schema::string(lb(1, 5), LenUnit::Chars, latin1_edge.clone(), None),
                    Schema::string(lb(2, 4), LenUnit::Bytes, latin1_edge, None),
                )
                .view()
            ),
            "intersection"
        );

        // Pure-ASCII cross-unit with disjoint lengths collapses to `Empty`.
        let az = cs(vec![range('a', 'z')]);
        assert_eq!(
            Schema::intersect(
                Schema::string(lb(1, 2), LenUnit::Chars, az.clone(), None),
                Schema::string(lb(3, 5), LenUnit::Bytes, az, None),
            ),
            Schema::empty()
        );
    }

    #[test]
    fn schema_canonicalized_and_collection_hi1_cases() {
        let within = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let flt = Schema::try_float_interval(Some(0.0), Some(1.0)).expect("ok");
        let str_s = Schema::string(lb(1, 5), LenUnit::Chars, CharSet::full(), None);
        let canon_s = Schema::canonicalized(Morphism::Trim, str_s.clone());
        let coll_s = Schema::collection(lb(1, 3), None, false, false);

        // Same-morphism nested `Canonicalized` collapses; cross-morphism stays nested.
        assert_eq!(
            Schema::canonicalized(Morphism::Trim, canon_s.clone()),
            canon_s
        );
        let lower_s = Schema::canonicalized(Morphism::AsciiLowercase, str_s.clone());
        assert_eq!(
            Schema::canonicalized(Morphism::AsciiLowercase, lower_s.clone()),
            lower_s
        );
        assert_ne!(
            Schema::canonicalized(Morphism::Trim, lower_s),
            Schema::canonicalized(Morphism::AsciiLowercase, str_s)
        );

        // Non-string inner schemas inside `Canonicalized` collapse to `Empty`.
        assert_eq!(
            Schema::canonicalized(Morphism::Trim, within.clone()),
            Schema::empty()
        );
        assert_eq!(Schema::canonicalized(Morphism::Trim, flt), Schema::empty());
        assert_eq!(
            Schema::canonicalized(Morphism::Trim, coll_s),
            Schema::empty()
        );

        // `hi <= 1` collections strip vacuous `sorted` and `unique` flags.
        let c_0_1_plain = Schema::collection(lb(0, 1), None, false, false);
        assert_eq!(Schema::collection(lb(0, 1), None, true, false), c_0_1_plain);
        assert_eq!(Schema::collection(lb(0, 1), None, false, true), c_0_1_plain);
        assert_eq!(Schema::collection(lb(0, 1), None, true, true), c_0_1_plain);
        assert_eq!(
            Schema::collection(lb(1, 1), Some(within.clone()), true, true),
            Schema::collection(lb(1, 1), Some(within), false, false)
        );
    }

    #[test]
    fn schema_cross_domain_disjoint_intersections() {
        let within = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let dur = Schema::try_interval(IntScalarKind::Duration, Some(0), Some(10)).expect("ok");
        let date = Schema::try_interval(IntScalarKind::Date, Some(0), Some(10)).expect("ok");
        let dt = Schema::try_interval(IntScalarKind::DateTime, Some(0), Some(10)).expect("ok");
        let dec = Schema::try_decimal_interval_scaled(2, Some(0), Some(100)).expect("ok");
        let flt = Schema::try_float_interval(Some(0.0), Some(1.0)).expect("ok");
        let str_s = Schema::string(lb(1, 5), LenUnit::Chars, CharSet::full(), None);
        let rx_s = Schema::regex("a");
        let enum_s = Schema::try_enumerated_strs(&["a"]).expect("ok");
        let canon_s = Schema::canonicalized(Morphism::Trim, str_s.clone());
        let coll_s = Schema::collection(lb(1, 3), None, false, false);

        // Disjoint `IntScalarKind` families collapse to `Empty`.
        let int_kinds = [within.clone(), dur, date, dt];
        for (i, a) in int_kinds.iter().enumerate() {
            for (j, b) in int_kinds.iter().enumerate() {
                if i != j {
                    assert_eq!(Schema::intersect(a.clone(), b.clone()), Schema::empty());
                }
            }
        }

        // Disjoint coarse carrier domains collapse to `Empty` symmetrically.
        let disjoint_groups = [
            vec![within.clone()],
            vec![flt.clone()],
            vec![dec],
            vec![str_s, rx_s.clone(), enum_s, canon_s],
            vec![coll_s.clone()],
        ];
        for (gi, group_a) in disjoint_groups.iter().enumerate() {
            for (gj, group_b) in disjoint_groups.iter().enumerate() {
                if gi != gj {
                    for a in group_a {
                        for b in group_b {
                            assert_eq!(Schema::intersect(a.clone(), b.clone()), Schema::empty());
                        }
                    }
                }
            }
        }

        // `Union` has no single carrier domain, so intersecting with `Union` stays `Intersection`.
        let u_mixed = Schema::union_pair(within.clone(), rx_s);
        let u_other = Schema::union_pair(flt, coll_s);
        for (a, b) in [
            (u_mixed.clone(), within.clone()),
            (within, u_mixed.clone()),
            (u_mixed, u_other),
        ] {
            assert_eq!(view_tag(&Schema::intersect(a, b).view()), "intersection");
        }
    }

    #[test]
    fn schema_display_intervals_and_budget_error_propagation() {
        let cases: Vec<(Schema, &str)> = vec![
            (Schema::empty(), "empty"),
            (
                Schema::try_interval(IntScalarKind::Integer, Some(-5), Some(10)).expect("ok"),
                "int in -5..=10",
            ),
            (
                Schema::try_interval(IntScalarKind::Integer, Some(0), None).expect("ok"),
                "int in 0..",
            ),
            (
                Schema::try_interval(IntScalarKind::Integer, None, Some(42)).expect("ok"),
                "int in ..=42",
            ),
            (
                Schema::try_interval(IntScalarKind::Integer, None, None).expect("ok"),
                "int in ..",
            ),
            (
                Schema::try_interval(IntScalarKind::Duration, Some(0), Some(1_000)).expect("ok"),
                "duration(ns) in 0..=1000",
            ),
            (
                Schema::try_interval(IntScalarKind::Date, Some(719_163), Some(730_000))
                    .expect("ok"),
                "date(days from CE) in 719163..=730000",
            ),
            (
                Schema::try_interval(
                    IntScalarKind::DateTime,
                    Some(2 * DATETIME_TICKS_PER_SECOND),
                    Some(2 * DATETIME_TICKS_PER_SECOND + 500),
                )
                .expect("ok"),
                "datetime(ticks/2e9s) in 2..=2s+500ns",
            ),
            (
                Schema::try_decimal_interval_scaled(0, Some(-5), Some(10)).expect("ok"),
                "decimal in -5..=10",
            ),
            (
                Schema::try_decimal_interval_scaled(2, Some(-5), Some(12_345)).expect("ok"),
                "decimal in -0.05..=123.45",
            ),
            (
                Schema::try_decimal_interval_scaled(2, Some(0), Some(25)).expect("ok"),
                "decimal in 0..=0.25",
            ),
            (
                Schema::try_decimal_interval_scaled(3, Some(-1234), Some(5)).expect("ok"),
                "decimal in -1.234..=0.005",
            ),
            (
                Schema::try_decimal_interval(Some(DecimalBound::new(5, 1)), None).expect("ok"),
                "decimal in 0.5..",
            ),
            (
                Schema::try_decimal_interval(None, Some(DecimalBound::new(125, 2))).expect("ok"),
                "decimal in ..=1.25",
            ),
            (
                Schema::try_decimal_interval(None, None).expect("ok"),
                "decimal in ..",
            ),
            (
                Schema::try_float_interval(Some(-1.5), Some(2.5)).expect("ok"),
                "float in -1.5..=2.5",
            ),
            (
                Schema::try_float_interval(None, None).expect("ok"),
                "float in ..",
            ),
        ];

        for (schema, expected) in &cases {
            sweep_display_budgets(schema, expected);
        }
    }

    #[test]
    fn schema_display_compound_nodes_and_budget_error_propagation() {
        let cases: Vec<(Schema, &str)> = vec![
            (
                Schema::string(
                    lb(1, 32),
                    LenUnit::Chars,
                    cs(vec![range('_', '_'), range('a', 'z')]),
                    Some(cs(vec![range('a', 'z')])),
                ),
                "string(len 1..=32 chars, chars ['_', 'a'-'z'], first ['a'-'z'])",
            ),
            (
                Schema::string(lb(0, 8), LenUnit::Bytes, CharSet::single('x'), None),
                "string(len 0..=8 bytes, chars ['x'])",
            ),
            (Schema::regex("^[a-z]+$"), "whole string matches /^[a-z]+$/"),
            (
                Schema::try_enumerated_strs(&["beta", "alpha"]).expect("ok"),
                "one of \"alpha\", \"beta\"",
            ),
            (
                Schema::collection(lb(0, 10), None, false, false),
                "collection(len 0..=10)",
            ),
            (
                Schema::collection(
                    lb(1, 4),
                    Some(
                        Schema::try_interval(IntScalarKind::Integer, Some(1), Some(9)).expect("ok"),
                    ),
                    true,
                    true,
                ),
                "collection(len 1..=4, sorted, unique)\n  int in 1..=9",
            ),
            (
                Schema::canonicalized(
                    Morphism::Trim,
                    Schema::union_pair(
                        Schema::regex("a"),
                        Schema::intersect(Schema::regex("b"), Schema::regex("c")),
                    ),
                ),
                "canonicalized by trim\n  any of\n    whole string matches /a/\n    all of\n      whole string matches /b/\n      whole string matches /c/",
            ),
        ];

        for (schema, expected) in &cases {
            sweep_display_budgets(schema, expected);
        }
    }

    #[test]
    fn witnesses_reflection_traits_and_admitted_set_dispatch() {
        struct OpaqueOnlyRule;

        let err_a = WitnessIntRangeErr;
        let err_b = err_a;
        assert_eq!(err_a, err_b);
        assert_eq!(format!("{err_a:?}"), "WitnessIntRangeErr");

        let (fused, disjoint, overlap) = witness_interval_intersections();
        assert_eq!(fused, overlap);
        assert_eq!(
            fused,
            Schema::try_interval(IntScalarKind::Integer, Some(5), Some(10)).expect("ok")
        );
        assert!(disjoint.is_empty());

        let (nested_u, dec_res) = witness_recursive_branch_list_and_decimal_scale();
        assert_eq!(view_tag(&nested_u.view()), "union");
        assert_eq!(
            dec_res,
            Ok(Schema::try_decimal_interval_scaled(0, Some(0), Some(100)).expect("ok"))
        );

        assert!(WitnessSurrogateBridge::test('\u{D7FF}'));
        assert!(WitnessSurrogateBridge::test('\u{E000}'));
        assert!(!WitnessSurrogateBridge::test('a'));
        assert_eq!(
            WitnessSurrogateBridge::char_set(),
            Some(CharSet::from_range(range('\u{D700}', '\u{E0FF}')))
        );

        assert_eq!(
            integer_interval_from_bounds((None, Some(5))),
            Schema::try_interval(IntScalarKind::Integer, None, Some(5)).expect("ok")
        );
        assert_eq!(
            integer_interval_from_bounds((Some(10), Some(5))),
            Schema::empty(),
        );

        let witness_set = AdmittedSet::<i64, WitnessIntRange<0, 10>>::default();
        assert_eq!(format!("{witness_set:?}"), "AdmittedSet");
        assert_eq!(admitted_set!(i64, WitnessIntRange<0, 10>), "int in 0..=10");
        assert_eq!(
            admitted_set!(i64, OpaqueOnlyRule),
            "opaque (hand-written refine)"
        );
    }

    #[test]
    fn schema_intersect_cascading_rescan_and_idempotence() {
        let greek_alpha = cs(vec![range('α', 'γ')]);
        let greek_delta = cs(vec![range('δ', 'ζ')]);
        let letters = cs(vec![range('a', 'z')]);
        let empty_str = Schema::string(lb(0, 0), LenUnit::Chars, CharSet::full(), None);

        // Cascading collapse to Empty:
        // (Str(Chars, 0..=10, greek_alpha) ∩ Str(Bytes, 1..=5, greek_alpha))
        //   ∩ Str(Chars, 0..=10, greek_delta)
        // fuses the two Chars branches into `empty_str` (0..=0), which must then
        // re-scan against `Str(Bytes, 1..=5, greek_alpha)` and collapse to `Schema::empty()`.
        let s_chars_alpha = Schema::string(lb(0, 10), LenUnit::Chars, greek_alpha.clone(), None);
        let s_bytes_alpha = Schema::string(lb(1, 5), LenUnit::Bytes, greek_alpha, None);
        let s_chars_delta = Schema::string(lb(0, 10), LenUnit::Chars, greek_delta, None);
        let ab = Schema::intersect(s_chars_alpha, s_bytes_alpha);
        assert_eq!(view_tag(&ab.view()), "intersection");
        let abc = Schema::intersect(ab, s_chars_delta);
        assert_eq!(abc, Schema::empty());

        // Cascading collapse to canonical `{""}`:
        // (Str(Bytes, 0..=5) ∩ Str(Chars, 0..=10)) ∩ Str(Chars, 0..=0) == empty_str.
        let s_bytes_0_5 = Schema::string(lb(0, 5), LenUnit::Bytes, CharSet::full(), None);
        let s_chars_0_10 = Schema::string(lb(0, 10), LenUnit::Chars, CharSet::full(), None);
        let bc = Schema::intersect(s_bytes_0_5, s_chars_0_10);
        assert_eq!(view_tag(&bc.view()), "intersection");
        assert_eq!(Schema::intersect(bc, empty_str.clone()), empty_str);

        // Executable idempotence checks across every canonical Schema variant.
        let dec = Schema::try_decimal_interval_scaled(2, Some(105), Some(251)).expect("ok");
        let flt = Schema::try_float_interval(Some(0.0), Some(1.5)).expect("ok");
        let str_with_first = Schema::string(
            lb(1, 8),
            LenUnit::Chars,
            letters,
            Some(CharSet::single('a')),
        );
        let rx_a = Schema::regex("a+");
        let rx_b = Schema::regex("b+");
        let enums = Schema::try_enumerated(vec!["alpha".into(), "beta".into()]).expect("ok");
        let coll = Schema::collection(lb(0, 3), Some(dec.clone()), true, true);
        let canon = Schema::canonicalized(Morphism::Trim, str_with_first.clone());
        let uni = Schema::union(vec![rx_a.clone(), rx_b.clone()]);
        let inter = Schema::intersect(rx_a.clone(), rx_b);

        let samples = vec![
            Schema::empty(),
            dec,
            flt,
            empty_str,
            str_with_first,
            rx_a,
            enums,
            coll,
            canon,
            uni,
            inter,
        ];
        for s in samples {
            assert_eq!(Schema::union(vec![s.clone(), s.clone()]), s);
            assert_eq!(Schema::intersect(s.clone(), s.clone()), s);
        }
    }

    #[test]
    fn branch_list_intersection_enforces_pairwise_incompatibility() {
        let int_a = Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("ok");
        let int_b = Schema::try_interval(IntScalarKind::Integer, Some(5), Some(15)).expect("ok");
        let dec_min = Schema::try_decimal_interval_scaled(0, Some(i128::MIN), None).expect("ok");
        let dec_s2 = Schema::try_decimal_interval_scaled(2, None, Some(1)).expect("ok");
        let flt_a = Schema::try_float_interval(Some(0.0), Some(2.0)).expect("ok");
        let flt_b = Schema::try_float_interval(Some(1.0), Some(3.0)).expect("ok");
        let enum_a = Schema::try_enumerated(vec!["a".into(), "b".into()]).expect("ok");
        let enum_b = Schema::try_enumerated(vec!["b".into(), "c".into()]).expect("ok");
        let coll_a = Schema::collection(lb(0, 2), None, false, false);
        let coll_b = Schema::collection(lb(1, 3), None, false, false);
        let str_empty = Schema::string(lb(0, 0), LenUnit::Chars, CharSet::full(), None);
        let str_chars_a = Schema::string(lb(1, 5), LenUnit::Chars, CharSet::full(), None);
        let str_chars_b = Schema::string(lb(2, 6), LenUnit::Chars, CharSet::full(), None);
        let str_bytes_a = Schema::string(lb(1, 5), LenUnit::Bytes, CharSet::full(), None);
        let str_bytes_b = Schema::string(lb(2, 6), LenUnit::Bytes, CharSet::full(), None);
        let str_chars_1 = Schema::string(LenBound::exact(1), LenUnit::Chars, CharSet::full(), None);
        let str_bytes_5 = Schema::string(LenBound::exact(5), LenUnit::Bytes, CharSet::full(), None);
        let str_chars_ascii =
            Schema::string(lb(1, 5), LenUnit::Chars, cs(vec![range('a', 'z')]), None);
        let str_bytes_ascii =
            Schema::string(lb(1, 5), LenUnit::Bytes, cs(vec![range('a', 'z')]), None);
        let str_chars_alpha =
            Schema::string(lb(0, 5), LenUnit::Chars, cs(vec![range('α', 'γ')]), None);
        let str_bytes_delta =
            Schema::string(lb(0, 5), LenUnit::Bytes, cs(vec![range('δ', 'ζ')]), None);
        let rx_a = Schema::regex("a");
        let rx_b = Schema::regex("b");
        let rx_c = Schema::regex("c");
        let rx_d = Schema::regex("d");
        let u_ab = Schema::union(vec![rx_a.clone(), rx_b]);
        let u_cd = Schema::union(vec![rx_c, rx_d]);

        // Rejected pairs (fusable or statically disjoint, including ALL Decimal pairs
        // and uninhabited / pure-ASCII / disjoint-alphabet cross-unit Str pairs).
        let rejected = [
            (int_a.clone(), int_b),
            (flt_a.clone(), flt_b),
            (dec_s2.clone(), dec_min.clone()),
            (enum_a, enum_b),
            (coll_a, coll_b),
            (str_chars_a.clone(), str_chars_b),
            (str_bytes_a.clone(), str_bytes_b),
            (str_empty.clone(), str_bytes_a.clone()),
            (str_chars_1.clone(), str_bytes_5.clone()),
            (str_chars_ascii.clone(), str_bytes_ascii.clone()),
            (str_chars_alpha, str_bytes_delta),
            (int_a.clone(), flt_a),
            (int_a, rx_a.clone()),
        ];
        for (a, b) in rejected {
            assert_eq!(
                BranchList::try_new(BranchKind::Intersection, vec![a, b]),
                Err(SchemaError::DisallowedBranch { index: 1 })
            );
        }

        // Accepted incompatible pairs (non-ASCII inhabited opposite-unit Str hi>0,
        // same-domain Str+Regex, combinator+leaf, combinator+combinator).
        let accepted = [
            (str_chars_a.clone(), str_bytes_a.clone()),
            (str_chars_a, rx_a.clone()),
            (rx_a.clone(), u_ab.clone()),
            (u_ab.clone(), u_cd),
        ];
        for (a, b) in accepted {
            assert_eq!(
                BranchList::try_new(BranchKind::Intersection, vec![a, b])
                    .expect("incompatible pair")
                    .len(),
                2
            );
        }

        // Direct symmetry checks on `schemas_incompatible_exec` for branch
        // combinations whose reverse order is rejected earlier by canonical sort.
        assert!(!schemas_incompatible_exec(&dec_min, &dec_s2));
        assert!(!schemas_incompatible_exec(&str_bytes_a, &str_empty));
        assert!(!schemas_incompatible_exec(&str_bytes_5, &str_chars_1));
        assert!(!schemas_incompatible_exec(
            &str_bytes_ascii,
            &str_chars_ascii
        ));
        assert!(schemas_incompatible_exec(&u_ab, &rx_a));
    }
}
