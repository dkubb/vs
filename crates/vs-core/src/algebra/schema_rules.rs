//! Layer 2 verified `SchemaRule`, `SchemaInterval`, and `SchemaChar`
//! implementations with machine-checked exactness (`ARC-L2-02`, `ARC-STRAT-01`,
//! `VS-SCH-01`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Every rule in this module discharges `SchemaRule::lemma_schema_exact`
//! directly in Verus with zero `assume`, `admit`, `external_body`, or new TCB
//! bridges (`SpecSchema::denotes(T::to_schema_val(v)) <==> Self::spec_carried(v)`
//! for every value `v` in `T::spec_in_domain`):
//!
//! - **Numeric bounds & boolean numeric combinators** (`primitive::numeric`):
//!   [`AtLeast`], [`AtMost`], [`Within`], [`GreaterThan`], [`LessThan`],
//!   [`EqualTo`] (each implementing both [`SchemaRule`] and [`SchemaInterval`],
//!   automatically covering aliases [`crate::Positive`] and [`crate::Negative`]),
//!   plus [`Not`] (covering [`crate::NotEqualTo`] and [`crate::NonZero`]) and
//!   [`Xor`] via [`SchemaInterval`] with flat canonical interval-difference
//!   reduction.
//! - **Duration bounds** (`primitive::duration`): [`DurationAtLeast`],
//!   [`DurationAtMost`], and [`DurationInRange`].
//! - **String character predicates** (`primitive::string`): [`SchemaChar`]
//!   implementations for all 16 unconditional predicates ([`Ascii`],
//!   [`AsciiGraphic`], [`AsciiAlphabetic`], [`AsciiAlphanumeric`],
//!   [`crate::primitive::string::AsciiUppercase`],
//!   [`crate::primitive::string::AsciiLowercase`], [`AsciiDigit`], [`IdentChar`],
//!   [`IdentStart`], [`IdentDashChar`], [`NonControl`], [`PrintableLine`],
//!   [`PrintableMultiline`], [`CharLiteral`], [`CharEither`], [`CharExcept`])
//!   plus `#[cfg(feature = "hex")]` [`HexChar`] and [`HexLowerChar`].
//!   [`SchemaChar::char_set`] returns `Option<CharSet>` so empty differences
//!   such as `CharExcept<AsciiDigit, AsciiDigit>` remain total and panic-free
//!   while preserving [`CharSet`]'s strict non-emptiness invariant (`I_repr = ∅`).
//! - **String grammar rules** (`primitive::string`): [`LenChars`], [`LenBytes`],
//!   [`NonEmpty`], [`EachChar`], [`FirstChar`] (automatically covering
//!   [`crate::primitive::BoundedLine`] and [`crate::primitive::BoundedText`]
//!   and fusing them into a single canonical `SchemaView::Str`), plus
//!   `#[cfg(feature = "hex")]` [`HexFixedLower`], [`HexFixedAny`], and
//!   [`crate::primitive::HexFixedNormalized`].
//! - **Collection rules** (`primitive::collection`): [`LenItems`] (covering
//!   [`crate::NonEmptyVec`]), [`AllItems`], [`Distinct`],
//!   [`UniqueByKey<IdentityKey>`], and [`Sorted<IdentityKey>`] (automatically
//!   covering [`crate::AndCollection`] via [`AndLift`] and fusing into a single
//!   canonical `SchemaView::Collection`).
//! - **Compositions** (`composition`): [`And`], [`Or`], [`All`] (`2..=8`),
//!   [`Any`] (`2..=8`), [`LiftErr`], [`AndLift`], [`AllLift`] (`2..=8`), and
//!   [`MapErr`] — proved directly over [`crate::algebra::schema`]'s
//!   unconditional `lemma_spec_schema_union_denotes` and
//!   `lemma_spec_schema_intersect_denotes`.
//! - **Canonicalising string transformers** (`transform`): [`Trim`],
//!   [`transform::AsciiLowercase`], and [`transform::AsciiUppercase`], recording
//!   exact fixed-point semantics via `Schema::canonicalized`.
//!
//! # Intentionally Absent, Frozen, and Opaque Families (`VS-SCH-01`)
//!
//! The following Layer 1 and consumer rule families deliberately do **not**
//! implement [`SchemaRule`], and [`crate::admitted_set!`] gracefully falls back
//! to `"opaque (hand-written refine)"` for all of them:
//!
//! - **Finite array indices** ([`crate::IndexBelow`]): explicitly frozen per
//!   `VS-SCH-01` (fixed-array Fin-like index outside the schema reflection
//!   vocabulary).
//! - **Network classifiers** ([`crate::NonLoopback`], [`crate::NonUnspecified`],
//!   [`crate::NonMulticast`], [`crate::HostPort`]): CIDR/octet predicates over
//!   `core::net::{IpAddr, SocketAddr}` are explicitly absent per `VS-SCH-01`.
//! - **Portable sandbox-relative paths** ([`crate::RelativePath`] and
//!   [`crate::NormalRelativePath`]): their 4-stage UTF-8 byte-offset and
//!   `/`-segment state machine is not expressible as a single `SchemaView::Str`
//!   grammar node without introducing an unverified regex/DFA node.
//! - **Custom-key and arbitrary-predicate collection rules**
//!   (`UniqueByKey<K>` and `Sorted<K>` for custom `K != IdentityKey`, plus
//!   [`crate::NoneOf`] and [`crate::AnyOf`]): `SchemaView::Collection` models
//!   element-identity uniqueness and order, not arbitrary user key projections
//!   or element predicates.
//! - **Map rules** ([`crate::LenEntries`], [`crate::AllKeys`],
//!   [`crate::AllValues`], [`crate::AllMap`]): `SpecSchemaValue` and
//!   `SchemaView` do not carry a map carrier variant.
//! - **Opaque custom rules** ([`crate::Filter<Check>`] and hand-written
//!   [`crate::Rule`] implementations): arbitrary predicates are intentionally
//!   distinguished from schema-bearing structural compositions.
//! - **Layer 4 TCB rules** (`Float`, `Decimal`, `Date`, `DateTime`, `HttpUrl`,
//!   `Pattern`, `Unicode::PrintableChar`): live above Layer 2 in `boundary/`.
use crate::algebra::char_range::CharRange;
#[cfg(verus_only)]
use crate::algebra::char_range::{
    lemma_char_pred_exact, lemma_char_succ_exact, lemma_char_succ_pred_inverse, spec_char_pred,
    spec_char_succ,
};
use crate::algebra::char_set::CharSet;
#[cfg(verus_only)]
use crate::algebra::char_set::{
    lemma_canonical_ordered, lemma_canonical_unique, spec_canonical_ranges, spec_ranges_contains,
    spec_strictly_separated, spec_strictly_separated_ranges,
};
use crate::algebra::len_bound::LenBound;
#[cfg(verus_only)]
use crate::algebra::schema::{
    IntScalarKind, SpecIntInterval, SpecScalarInterval, SpecSchema, SpecSchemaValue,
    lemma_spec_canonicalized_denotes, lemma_spec_collection_denotes,
    lemma_spec_ranges_intersect_raw_props, lemma_spec_schema_intersect_denotes,
    lemma_spec_schema_union_denotes, lemma_spec_string_denotes, spec_canonicalized,
    spec_charset_intersect, spec_collection, spec_opt_i128_model, spec_ranges_intersect_raw,
    spec_schema_intersect, spec_schema_union, spec_schema_val_lt, spec_schema_val_seq_lt,
    spec_string,
};
use crate::algebra::schema::{
    LenUnit, Morphism, Schema, SchemaChar, SchemaInterval, SchemaRule, SchemaValue,
    duration_interval_from_bounds, integer_interval_from_bounds,
};
use crate::composition::{
    All, AllLift, And, AndLift, Any, ErrorLift, LiftErr, MapErr, Or, OrCompatible,
    PipelineCompatible,
};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, VerifiedErrorMapper, unwrap_proved_some};
use crate::kernel::traits::{Model, SpecRule, VerifiedClone, VerifiedEq, VerifiedOrd};
use crate::primitive::collection::{
    AllItems, Distinct, IdentityKey, LenItems, Sorted, UniqueByKey,
};
#[cfg(verus_only)]
use crate::primitive::collection::{spec_seq_lt, spec_seq_lt_at};
use crate::primitive::duration::{DurationAtLeast, DurationAtMost, DurationInRange};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Not, Numeric, NumericError, Within, Xor,
};
use crate::primitive::string::{
    Ascii, AsciiAlphabetic, AsciiAlphanumeric, AsciiDigit, AsciiGraphic,
    AsciiLowercase as AsciiLowercaseChar, AsciiUppercase as AsciiUppercaseChar, CharCodeGate,
    CharEither, CharExcept, CharLiteral, EachChar, FirstChar, IdentChar, IdentDashChar, IdentStart,
    LenBytes, LenChars, NonControl, NonEmpty, PrintableLine, PrintableMultiline, StrCarrier,
};
#[cfg(verus_only)]
use crate::primitive::string::{
    CharPredicate, lemma_char_len_le_utf8_len, lemma_str_lt_irreflexive, spec_is_control,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{HexChar, HexFixedAny, HexFixedLower, HexLowerChar};
use crate::transform::{
    self, PreservesAsciiLowercase, PreservesAsciiUppercase, PreservesTrimmed, Trim,
};
use crate::trusted_std::{char_from_u32, force_gate};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroUsize;
use core::time::Duration;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{char_is_scalar, encode_utf8};

verus! {

// ═════════════════════════════════════════════════════════════════════════════
// 1. Pure-Ghost Schema Capability Traits (Zero Runtime Cost)
// ═════════════════════════════════════════════════════════════════════════════
/// Ghost capability linking a [`Numeric`] carrier to `SpecSchemaValue::Int`
/// and establishing that every in-domain value fits within `i128::MIN..=i128::MAX`
/// (`ARC-L2-02`, `VS-SCH-01`).
pub trait IntSchemaValue: Numeric + SchemaValue + 'static {
    /// Proves `Self::to_schema_val` embeds into `SpecSchemaValue::Int` and
    /// `Self::spec_in_domain` implies `i128` representability.
    proof fn lemma_int_schema_val(v: int)
        ensures
            Self::to_schema_val(v) == SpecSchemaValue::Int(v),
            Self::spec_in_domain(v) ==> (i128::MIN as int <= v && v <= i128::MAX as int),
    ;
}

/// Ghost capability linking a [`StrCarrier`] to `SpecSchemaValue::Str` and
/// `encode_utf8(v).len() <= usize::MAX` (`ARC-L2-02`, `VS-SCH-01`).
pub trait StrSchemaValue: StrCarrier + SchemaValue + 'static {
    /// Proves `Self::to_schema_val` embeds into `SpecSchemaValue::Str` and
    /// `Self::spec_in_domain` bounds UTF-8 byte length by `usize::MAX`.
    proof fn lemma_str_schema_val(v: Seq<char>)
        ensures
            Self::to_schema_val(v) == SpecSchemaValue::Str(v),
            Self::spec_in_domain(v) ==> encode_utf8(v).len() <= usize::MAX as int,
    ;
}

/// Ghost capability proving `Self::to_schema_val` is injective on in-domain
/// values, discharging exactness for [`Distinct`] and
/// [`UniqueByKey<IdentityKey>`] (`ARC-L2-02`, `VS-SCH-01`).
pub trait SchemaEqValue: SchemaValue + VerifiedEq + 'static {
    /// Proves `to_schema_val` preserves and reflects logical model equality on
    /// in-domain values.
    proof fn lemma_schema_val_eq_exact(a: Self::M, b: Self::M)
        requires
            Self::spec_in_domain(a),
            Self::spec_in_domain(b),
        ensures
            (Self::to_schema_val(a) == Self::to_schema_val(b)) <==> (a == b),
    ;
}

/// Ghost capability proving `spec_schema_val_lt` agrees with
/// `VerifiedOrd::spec_lt` on in-domain values, discharging exactness for
/// [`Sorted<IdentityKey>`] (`ARC-L2-02`, `VS-SCH-01`).
pub trait SchemaOrdValue: SchemaValue + VerifiedOrd + 'static {
    /// Proves `spec_schema_val_lt` matches `Self::spec_lt` on in-domain values.
    proof fn lemma_schema_val_lt_exact(a: Self::M, b: Self::M)
        requires
            Self::spec_in_domain(a),
            Self::spec_in_domain(b),
        ensures
            spec_schema_val_lt(Self::to_schema_val(a), Self::to_schema_val(b)) <==> Self::spec_lt(
                a,
                b,
            ),
    ;
}

// ─── Built-in ghost capability impls ─────────────────────────────────────────
impl IntSchemaValue for NonZeroUsize {
    proof fn lemma_int_schema_val(_v: int) {
    }
}

impl StrSchemaValue for String {
    proof fn lemma_str_schema_val(_v: Seq<char>) {
    }
}

impl StrSchemaValue for &'static str {
    proof fn lemma_str_schema_val(_v: Seq<char>) {
    }
}

impl StrSchemaValue for Box<str> {
    proof fn lemma_str_schema_val(_v: Seq<char>) {
    }
}

impl StrSchemaValue for Cow<'static, str> {
    proof fn lemma_str_schema_val(_v: Seq<char>) {
    }
}

impl SchemaEqValue for NonZeroUsize {
    proof fn lemma_schema_val_eq_exact(_a: int, _b: int) {
    }
}

impl SchemaEqValue for Duration {
    proof fn lemma_schema_val_eq_exact(_a: int, _b: int) {
    }
}

impl SchemaEqValue for char {
    proof fn lemma_schema_val_eq_exact(_a: char, _b: char) {
    }
}

impl SchemaEqValue for String {
    proof fn lemma_schema_val_eq_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl SchemaEqValue for &'static str {
    proof fn lemma_schema_val_eq_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl SchemaEqValue for Box<str> {
    proof fn lemma_schema_val_eq_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl SchemaEqValue for Cow<'static, str> {
    proof fn lemma_schema_val_eq_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl<T: SchemaEqValue> SchemaEqValue for Vec<T> {
    proof fn lemma_schema_val_eq_exact(a: Seq<T::M>, b: Seq<T::M>) {
        if Vec::<T>::to_schema_val(a) == Vec::<T>::to_schema_val(b) {
            let sa = match Vec::<T>::to_schema_val(a) {
                SpecSchemaValue::Collection(s) => s,
                _ => Seq::empty(),
            };
            let sb = match Vec::<T>::to_schema_val(b) {
                SpecSchemaValue::Collection(s) => s,
                _ => Seq::empty(),
            };
            assert(sa == sb);
            assert(sa.len() == a.len());
            assert(sb.len() == b.len());
            assert(a.len() == b.len());
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                assert(sa[i] == sb[i]);
                assert(sa[i] == T::to_schema_val(a[i]));
                assert(sb[i] == T::to_schema_val(b[i]));
                T::lemma_schema_val_eq_exact(a[i], b[i]);
            };
            assert(a =~= b);
        }
    }
}

impl<T: SchemaEqValue, R: SpecRule<T> + 'static> SchemaEqValue for Refined<T, R> {
    proof fn lemma_schema_val_eq_exact(a: T::M, b: T::M) {
        T::lemma_schema_val_eq_exact(a, b);
    }
}

impl SchemaOrdValue for NonZeroUsize {
    proof fn lemma_schema_val_lt_exact(_a: int, _b: int) {
    }
}

impl SchemaOrdValue for Duration {
    proof fn lemma_schema_val_lt_exact(_a: int, _b: int) {
    }
}

impl SchemaOrdValue for char {
    proof fn lemma_schema_val_lt_exact(_a: char, _b: char) {
    }
}

impl SchemaOrdValue for String {
    proof fn lemma_schema_val_lt_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl SchemaOrdValue for &'static str {
    proof fn lemma_schema_val_lt_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl SchemaOrdValue for Box<str> {
    proof fn lemma_schema_val_lt_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

impl SchemaOrdValue for Cow<'static, str> {
    proof fn lemma_schema_val_lt_exact(_a: Seq<char>, _b: Seq<char>) {
    }
}

proof fn lemma_schema_val_seq_lt_irreflexive(xs: Seq<SpecSchemaValue>)
    ensures
        !spec_schema_val_seq_lt(xs, xs),
    decreases xs, 0nat,
{
    if xs.len() > 0 {
        lemma_schema_val_seq_lt_irreflexive(xs.skip(1));
    }
}

proof fn lemma_schema_val_lt_irreflexive(x: SpecSchemaValue)
    ensures
        !spec_schema_val_lt(x, x),
    decreases x, 1nat,
{
    match x {
        SpecSchemaValue::Str(s) => lemma_str_lt_irreflexive(s),
        SpecSchemaValue::Collection(xs) => lemma_schema_val_seq_lt_irreflexive(xs),
        _ => {},
    }
}

proof fn lemma_vec_schema_val_lt_exact<T: SchemaOrdValue>(a: Seq<T::M>, b: Seq<T::M>)
    requires
        forall|i: int| 0 <= i < a.len() ==> T::spec_in_domain(#[trigger] a[i]),
        forall|i: int| 0 <= i < b.len() ==> T::spec_in_domain(#[trigger] b[i]),
    ensures
        spec_schema_val_seq_lt(
            Seq::new(a.len(), |i: int| T::to_schema_val(a[i])),
            Seq::new(b.len(), |i: int| T::to_schema_val(b[i])),
        ) <==> spec_seq_lt::<T>(a, b),
    decreases a.len(),
{
    let sa = Seq::new(a.len(), |i: int| T::to_schema_val(a[i]));
    let sb = Seq::new(b.len(), |i: int| T::to_schema_val(b[i]));
    if a.len() == 0 {
        if b.len() > 0 {
            assert(spec_seq_lt_at::<T>(a, b, 0));
        }
    } else if b.len() == 0 {
        if spec_seq_lt::<T>(a, b) {
            let idx = choose|i: int| #[trigger] spec_seq_lt_at::<T>(a, b, i);
            assert(idx == 0);
        }
    } else {
        T::lemma_schema_val_lt_exact(a[0], b[0]);
        T::lemma_schema_val_lt_exact(b[0], a[0]);
        T::lemma_ord_total(a[0], b[0]);
        T::lemma_ord_irreflexive(a[0]);
        if a[0] == b[0] {
            assert(sa[0] == sb[0]);
            let ta = a.skip(1);
            let tb = b.skip(1);
            assert forall|i: int| 0 <= i < ta.len() implies T::spec_in_domain(#[trigger] ta[i]) by {
                assert(ta[i] == a[i + 1]);
            };
            assert forall|i: int| 0 <= i < tb.len() implies T::spec_in_domain(#[trigger] tb[i]) by {
                assert(tb[i] == b[i + 1]);
            };
            let sta = Seq::new(ta.len(), |i: int| T::to_schema_val(ta[i]));
            let stb = Seq::new(tb.len(), |i: int| T::to_schema_val(tb[i]));
            assert(sa.skip(1) =~= sta);
            assert(sb.skip(1) =~= stb);
            lemma_vec_schema_val_lt_exact::<T>(ta, tb);
            if spec_seq_lt::<T>(a, b) {
                let idx = choose|i: int| #[trigger] spec_seq_lt_at::<T>(a, b, i);
                assert(idx >= 1);
                assert forall|j: int| 0 <= j < idx - 1 implies #[trigger] ta[j] == tb[j] by {
                    assert(ta[j] == a[j + 1] && tb[j] == b[j + 1]);
                };
                assert(spec_seq_lt_at::<T>(ta, tb, idx - 1));
            }
            if spec_seq_lt::<T>(ta, tb) {
                let idx = choose|i: int| #[trigger] spec_seq_lt_at::<T>(ta, tb, i);
                assert forall|j: int| 0 <= j < idx + 1 implies #[trigger] a[j] == b[j] by {
                    if j > 0 {
                        assert(a[j] == ta[j - 1] && b[j] == tb[j - 1]);
                    }
                };
                assert(spec_seq_lt_at::<T>(a, b, idx + 1));
            }
        } else {
            lemma_schema_val_lt_irreflexive(sa[0]);
            assert(sa[0] != sb[0]);
            if T::spec_lt(a[0], b[0]) {
                assert(spec_seq_lt_at::<T>(a, b, 0));
            }
            if spec_seq_lt::<T>(a, b) {
                let idx = choose|i: int| #[trigger] spec_seq_lt_at::<T>(a, b, i);
                if idx > 0 {
                    assert(a[0] == b[0]);
                }
                assert(idx == 0);
            }
        }
    }
}

impl<T: SchemaOrdValue> SchemaOrdValue for Vec<T> {
    proof fn lemma_schema_val_lt_exact(a: Seq<T::M>, b: Seq<T::M>) {
        lemma_vec_schema_val_lt_exact::<T>(a, b);
    }
}

impl<T: SchemaOrdValue, R: SpecRule<T> + 'static> SchemaOrdValue for Refined<T, R> {
    proof fn lemma_schema_val_lt_exact(a: T::M, b: T::M) {
        T::lemma_schema_val_lt_exact(a, b);
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 2. Ghost CharSet Complement / Difference / Union Algebra (De Morgan)
// ═════════════════════════════════════════════════════════════════════════════
/// Internal gaps strictly between adjacent canonical ranges in `rs`.
pub open spec fn spec_charset_gaps(rs: Seq<(char, char)>) -> Seq<(char, char)> {
    if rs.len() <= 1 {
        Seq::empty()
    } else {
        Seq::new(
            (rs.len() - 1) as nat,
            |j: int| (spec_char_succ(rs[j].1).unwrap(), spec_char_pred(rs[j + 1].0).unwrap()),
        )
    }
}

/// Raw canonical range sequence for the complement of `rs` (empty iff `rs`
/// covers every Unicode scalar).
pub open spec fn spec_charset_complement_raw(rs: Seq<(char, char)>) -> Seq<(char, char)> {
    if rs.len() == 0 {
        seq![('\0', '\u{10FFFF}')]
    } else {
        let lead = if rs[0].0 > '\0' {
            seq![('\0', spec_char_pred(rs[0].0).unwrap())]
        } else {
            Seq::empty()
        };
        let mid = spec_charset_gaps(rs);
        let tail = if rs.last().1 < '\u{10FFFF}' {
            seq![(spec_char_succ(rs.last().1).unwrap(), '\u{10FFFF}')]
        } else {
            Seq::empty()
        };
        (lead + mid) + tail
    }
}

/// Exact canonical complement of a canonical range sequence `rs` (`None` iff
/// `rs` covers every Unicode scalar).
pub open spec fn spec_charset_complement(rs: Seq<(char, char)>) -> Option<Seq<(char, char)>> {
    let all = spec_charset_complement_raw(rs);
    if all.len() == 0 {
        None
    } else {
        Some(all)
    }
}

/// Exact canonical difference `a \ b` for canonical range sequences.
pub open spec fn spec_charset_difference(a: Seq<(char, char)>, b: Seq<(char, char)>) -> Option<
    Seq<(char, char)>,
> {
    match spec_charset_complement(b) {
        None => None,
        Some(cb) => spec_charset_intersect(a, cb),
    }
}

/// Exact canonical union `a ∪ b` for canonical range sequences via De Morgan's law.
pub open spec fn spec_charset_union(a: Seq<(char, char)>, b: Seq<(char, char)>) -> Seq<
    (char, char),
> {
    match (spec_charset_complement(a), spec_charset_complement(b)) {
        (Some(ca), Some(cb)) => match spec_charset_intersect(ca, cb) {
            Some(inter) => match spec_charset_complement(inter) {
                Some(u) => u,
                None => seq![('\0', '\u{10FFFF}')],
            },
            None => seq![('\0', '\u{10FFFF}')],
        },
        _ => seq![('\0', '\u{10FFFF}')],
    }
}

proof fn lemma_find_gap_index(rs: Seq<(char, char)>, n: int, c: char) -> (j: int)
    requires
        spec_canonical_ranges(rs),
        1 <= n < rs.len(),
        rs[0].1 < c,
        c < rs[n].0,
        !spec_ranges_contains(rs, c),
    ensures
        0 <= j < n,
        rs[j].1 < c,
        c < rs[j + 1].0,
    decreases n,
{
    if c < rs[n - 1].0 {
        lemma_find_gap_index(rs, n - 1, c)
    } else {
        assert(!CharRange::spec_contains(rs[n - 1], c));
        n - 1
    }
}

proof fn lemma_charset_gaps_contains(rs: Seq<(char, char)>, c: char)
    requires
        spec_canonical_ranges(rs),
    ensures
        spec_ranges_contains(spec_charset_gaps(rs), c) <==> (rs[0].1 < c && c < rs.last().0
            && !spec_ranges_contains(rs, c)),
{
    let g = spec_charset_gaps(rs);
    if rs.len() <= 1 {
        assert(rs[0] == rs.last());
        assert(CharRange::spec_admits(rs[0]));
        assert(g.len() == 0);
    } else {
        if spec_ranges_contains(g, c) {
            let j = choose|j: int| 0 <= j < g.len() && CharRange::spec_contains(#[trigger] g[j], c);
            assert(spec_strictly_separated(rs[j].1, rs[j + 1].0));
            lemma_char_succ_exact(rs[j].1);
            lemma_char_pred_exact(rs[j + 1].0);
            assert(rs[j].1 < c < rs[j + 1].0);
            if 0 < j {
                lemma_canonical_ordered(rs, 0, j);
            }
            if j + 1 < rs.len() - 1 {
                lemma_canonical_ordered(rs, j + 1, rs.len() - 1);
            }
            assert(rs[0].1 < c < rs.last().0);
            if spec_ranges_contains(rs, c) {
                let m = choose|m: int|
                    0 <= m < rs.len() && CharRange::spec_contains(#[trigger] rs[m], c);
                if m < j {
                    lemma_canonical_ordered(rs, m, j);
                } else if m > j + 1 {
                    lemma_canonical_ordered(rs, j + 1, m);
                }
            }
        }
        if rs[0].1 < c && c < rs.last().0 && !spec_ranges_contains(rs, c) {
            let j = lemma_find_gap_index(rs, rs.len() - 1, c);
            assert(spec_strictly_separated(rs[j].1, rs[j + 1].0));
            lemma_char_succ_exact(rs[j].1);
            lemma_char_pred_exact(rs[j + 1].0);
            assert(CharRange::spec_contains(g[j], c));
        }
    }
}

/// Pointwise admissibility and adjacent strict separation for
/// [`spec_charset_complement_raw`] at index `k`.
proof fn lemma_charset_complement_at(rs: Seq<(char, char)>, k: int)
    requires
        spec_canonical_ranges(rs),
        0 <= k < spec_charset_complement_raw(rs).len(),
    ensures
        CharRange::spec_admits(spec_charset_complement_raw(rs)[k]),
        k + 1 < spec_charset_complement_raw(rs).len() ==> spec_strictly_separated(
            spec_charset_complement_raw(rs)[k].1,
            spec_charset_complement_raw(rs)[k + 1].0,
        ),
{
    let lead = if rs[0].0 > '\0' {
        seq![('\0', spec_char_pred(rs[0].0).unwrap())]
    } else {
        Seq::empty()
    };
    let mid = spec_charset_gaps(rs);
    let tail = if rs.last().1 < '\u{10FFFF}' {
        seq![(spec_char_succ(rs.last().1).unwrap(), '\u{10FFFF}')]
    } else {
        Seq::empty()
    };
    let lm = lead + mid;
    let all = spec_charset_complement_raw(rs);
    assert(all == lm + tail);
    if k < lead.len() {
        assert(k == 0 && rs[0].0 > '\0');
        assert(all[0] == lead[0]);
        lemma_char_pred_exact(rs[0].0);
        lemma_char_succ_pred_inverse(rs[0].0);
        if 1 < all.len() {
            if mid.len() > 0 {
                assert(all[1] == mid[0]);
                assert(spec_strictly_separated(rs[0].1, rs[1].0));
                lemma_char_succ_exact(rs[0].1);
                assert(CharRange::spec_admits(rs[0]));
                assert(rs[0].0 <= rs[0].1 < mid[0].0);
            } else {
                assert(all[1] == tail[0]);
                assert(rs.len() == 1 && rs[0] == rs.last());
                lemma_char_succ_exact(rs.last().1);
                assert(CharRange::spec_admits(rs[0]));
                assert(rs[0].0 <= rs[0].1 < tail[0].0);
            }
        }
    } else if k < lm.len() {
        let j = k - lead.len();
        assert(0 <= j < mid.len());
        assert(all[k] == mid[j]);
        assert(spec_strictly_separated(rs[j].1, rs[j + 1].0));
        lemma_char_succ_exact(rs[j].1);
        lemma_char_pred_exact(rs[j + 1].0);
        assert(CharRange::spec_admits(mid[j]));
        if k + 1 < lm.len() {
            assert(all[k + 1] == mid[j + 1]);
            assert(spec_strictly_separated(rs[j + 1].1, rs[j + 2].0));
            lemma_char_succ_pred_inverse(rs[j + 1].0);
            lemma_char_succ_exact(rs[j + 1].1);
            assert(CharRange::spec_admits(rs[j + 1]));
            assert(rs[j + 1].0 <= rs[j + 1].1 < mid[j + 1].0);
        } else if k + 1 < all.len() {
            assert(j == mid.len() - 1);
            assert(rs[j + 1] == rs.last());
            assert(all[k + 1] == tail[0]);
            lemma_char_succ_exact(rs.last().1);
            lemma_char_succ_pred_inverse(rs.last().0);
            assert(CharRange::spec_admits(rs.last()));
            assert(rs.last().0 <= rs.last().1 < tail[0].0);
        }
    } else {
        assert(k == lm.len() && rs.last().1 < '\u{10FFFF}');
        assert(all[k] == tail[0]);
        lemma_char_succ_exact(rs.last().1);
    }
}

/// Canonicality of [`spec_charset_complement_raw`].
proof fn lemma_charset_complement_canonical(rs: Seq<(char, char)>)
    requires
        spec_canonical_ranges(rs),
    ensures
        forall|k: int|
            0 <= k < spec_charset_complement_raw(rs).len() ==> CharRange::spec_admits(
                #[trigger] spec_charset_complement_raw(rs)[k],
            ),
        spec_strictly_separated_ranges(spec_charset_complement_raw(rs)),
{
    assert forall|k: int|
        0 <= k < spec_charset_complement_raw(rs).len() implies CharRange::spec_admits(
        #[trigger] spec_charset_complement_raw(rs)[k],
    ) by {
        lemma_charset_complement_at(rs, k);
    };
    assert forall|k: int|
        0 <= k < spec_charset_complement_raw(rs).len() - 1 implies spec_strictly_separated(
        (#[trigger] spec_charset_complement_raw(rs)[k]).1,
        spec_charset_complement_raw(rs)[k + 1].0,
    ) by {
        lemma_charset_complement_at(rs, k);
    };
}

/// Exact membership of [`spec_charset_complement_raw`].
proof fn lemma_charset_complement_contains(rs: Seq<(char, char)>, c: char)
    requires
        spec_canonical_ranges(rs),
    ensures
        spec_ranges_contains(spec_charset_complement_raw(rs), c) <==> !spec_ranges_contains(rs, c),
{
    lemma_charset_gaps_contains(rs, c);
    let lead = if rs[0].0 > '\0' {
        seq![('\0', spec_char_pred(rs[0].0).unwrap())]
    } else {
        Seq::empty()
    };
    let mid = spec_charset_gaps(rs);
    let tail = if rs.last().1 < '\u{10FFFF}' {
        seq![(spec_char_succ(rs.last().1).unwrap(), '\u{10FFFF}')]
    } else {
        Seq::empty()
    };
    let lm = lead + mid;
    let all = spec_charset_complement_raw(rs);
    assert(all == lm + tail);
    char_is_scalar(c);
    if rs[0].0 > '\0' {
        lemma_char_pred_exact(rs[0].0);
    }
    if rs.last().1 < '\u{10FFFF}' {
        lemma_char_succ_exact(rs.last().1);
    }
    if spec_ranges_contains(all, c) {
        let k = choose|k: int| 0 <= k < all.len() && CharRange::spec_contains(#[trigger] all[k], c);
        if k < lead.len() {
            assert(all[k] == lead[0]);
            assert(c < rs[0].0);
            if spec_ranges_contains(rs, c) {
                let m = choose|m: int|
                    0 <= m < rs.len() && CharRange::spec_contains(#[trigger] rs[m], c);
                if m > 0 {
                    lemma_canonical_ordered(rs, 0, m);
                }
            }
        } else if k < lm.len() {
            assert(all[k] == mid[k - lead.len()]);
            assert(CharRange::spec_contains(mid[k - lead.len()], c));
            assert(spec_ranges_contains(mid, c));
        } else {
            assert(all[k] == tail[0]);
            assert(rs.last().1 < c);
            if spec_ranges_contains(rs, c) {
                let m = choose|m: int|
                    0 <= m < rs.len() && CharRange::spec_contains(#[trigger] rs[m], c);
                if m < rs.len() - 1 {
                    lemma_canonical_ordered(rs, m, rs.len() - 1);
                }
            }
        }
    }
    if !spec_ranges_contains(rs, c) {
        if c < rs[0].0 {
            assert(rs[0].0 > '\0');
            assert(CharRange::spec_contains(lead[0], c));
            assert(all[0] == lead[0]);
            assert(CharRange::spec_contains(all[0], c));
        } else if c > rs.last().1 {
            assert(rs.last().1 < '\u{10FFFF}');
            assert(CharRange::spec_contains(tail[0], c));
            assert(all[lm.len() as int] == tail[0]);
            assert(CharRange::spec_contains(all[lm.len() as int], c));
        } else {
            assert(!CharRange::spec_contains(rs[0], c));
            assert(rs[0].1 < c);
            assert(!CharRange::spec_contains(rs.last(), c));
            assert(c < rs.last().0);
            assert(spec_ranges_contains(mid, c));
            let k = choose|k: int|
                0 <= k < mid.len() && CharRange::spec_contains(#[trigger] mid[k], c);
            assert(all[lead.len() + k] == mid[k]);
            assert(CharRange::spec_contains(all[lead.len() + k], c));
        }
    }
}

/// Exactness and canonicality of [`spec_charset_complement`].
proof fn lemma_charset_complement_props(rs: Seq<(char, char)>)
    requires
        spec_canonical_ranges(rs),
    ensures
        match spec_charset_complement(rs) {
            Some(comp) => spec_canonical_ranges(comp) && (forall|c: char| #[trigger]
                spec_ranges_contains(comp, c) <==> !spec_ranges_contains(rs, c)),
            None => forall|c: char| spec_ranges_contains(rs, c),
        },
{
    lemma_charset_complement_canonical(rs);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(spec_charset_complement_raw(rs), c) <==> !spec_ranges_contains(
            rs,
            c,
        ) by {
        lemma_charset_complement_contains(rs, c);
    };
}

/// Exactness and canonicality of [`spec_charset_difference`].
proof fn lemma_charset_difference_props(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        spec_canonical_ranges(a),
        spec_canonical_ranges(b),
    ensures
        match spec_charset_difference(a, b) {
            Some(diff) => spec_canonical_ranges(diff) && (forall|c: char| #[trigger]
                spec_ranges_contains(diff, c) <==> (spec_ranges_contains(a, c)
                    && !spec_ranges_contains(b, c))),
            None => forall|c: char| spec_ranges_contains(a, c) ==> spec_ranges_contains(b, c),
        },
{
    lemma_charset_complement_props(b);
    if let Some(cb) = spec_charset_complement(b) {
        lemma_spec_ranges_intersect_raw_props(a, cb);
        let raw = spec_ranges_intersect_raw(a, cb);
        assert forall|c: char| #[trigger]
            spec_ranges_contains(raw, c) <==> (spec_ranges_contains(a, c) && !spec_ranges_contains(
                b,
                c,
            )) by {
            assert(spec_ranges_contains(cb, c) <==> !spec_ranges_contains(b, c));
        };
        if raw.len() == 0 {
            assert forall|c: char| spec_ranges_contains(a, c) implies spec_ranges_contains(
                b,
                c,
            ) by {
                assert(!spec_ranges_contains(raw, c));
            };
        }
    }
}

/// Exactness and canonicality of [`spec_charset_union`].
proof fn lemma_charset_union_props(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        spec_canonical_ranges(a),
        spec_canonical_ranges(b),
    ensures
        spec_canonical_ranges(spec_charset_union(a, b)),
        forall|c: char| #[trigger]
            spec_ranges_contains(spec_charset_union(a, b), c) <==> (spec_ranges_contains(a, c)
                || spec_ranges_contains(b, c)),
{
    let full = seq![('\0', '\u{10FFFF}')];
    assert forall|c: char| #[trigger] spec_ranges_contains(full, c) by {
        char_is_scalar(c);
        assert(CharRange::spec_contains(full[0], c));
    };
    lemma_charset_complement_props(a);
    lemma_charset_complement_props(b);
    match (spec_charset_complement(a), spec_charset_complement(b)) {
        (Some(ca), Some(cb)) => {
            lemma_spec_ranges_intersect_raw_props(ca, cb);
            let raw = spec_ranges_intersect_raw(ca, cb);
            match spec_charset_intersect(ca, cb) {
                Some(inter) => {
                    assert(inter == raw);
                    lemma_charset_complement_props(inter);
                    match spec_charset_complement(inter) {
                        Some(u) => {
                            assert forall|c: char| #[trigger]
                                spec_ranges_contains(u, c) <==> (spec_ranges_contains(a, c)
                                    || spec_ranges_contains(b, c)) by {
                                assert(spec_ranges_contains(ca, c) <==> !spec_ranges_contains(
                                    a,
                                    c,
                                ));
                                assert(spec_ranges_contains(cb, c) <==> !spec_ranges_contains(
                                    b,
                                    c,
                                ));
                                assert(spec_ranges_contains(inter, c) <==> (spec_ranges_contains(
                                    ca,
                                    c,
                                ) && spec_ranges_contains(cb, c)));
                                assert(spec_ranges_contains(u, c) <==> !spec_ranges_contains(
                                    inter,
                                    c,
                                ));
                            };
                        },
                        None => {
                            let c0 = a[0].0;
                            assert(CharRange::spec_contains(a[0], c0));
                            assert(spec_ranges_contains(a, c0));
                            assert(!spec_ranges_contains(ca, c0));
                            assert(!spec_ranges_contains(inter, c0));
                            assert(spec_ranges_contains(inter, c0));
                        },
                    }
                },
                None => {
                    assert forall|c: char|
                        spec_ranges_contains(a, c) || spec_ranges_contains(b, c) by {
                        assert(!spec_ranges_contains(raw, c));
                        assert(spec_ranges_contains(ca, c) <==> !spec_ranges_contains(a, c));
                        assert(spec_ranges_contains(cb, c) <==> !spec_ranges_contains(b, c));
                    };
                },
            }
        },
        _ => {},
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 3. `SchemaChar` Implementations for All Layer 1 `CharPredicate`s
// ═════════════════════════════════════════════════════════════════════════════
/// Helper proving `spec_strictly_separated` between two concrete endpoints.
proof fn lemma_sep_concrete(hi1: char, lo2: char)
    requires
        hi1 < lo2,
        hi1 != '\u{10FFFF}',
        spec_char_succ(hi1).unwrap() < lo2,
    ensures
        spec_strictly_separated(hi1, lo2),
{
    lemma_char_succ_exact(hi1);
}

#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
)]
fn charset_2(r0: (char, char), r1: (char, char)) -> (cs: CharSet)
    requires
        r0.0 <= r0.1,
        r1.0 <= r1.1,
        spec_strictly_separated(r0.1, r1.0),
    ensures
        cs.model() == seq![r0, r1],
        spec_canonical_ranges(cs.model()),
{
    let mut v: Vec<CharRange> = Vec::with_capacity(2);
    v.push(CharRange::from_proven(r0.0, r0.1));
    v.push(CharRange::from_proven(r1.0, r1.1));
    proof {
        assert(v.model() =~= seq![r0, r1]);
    }
    CharSet::from_proven_ranges(v)
}

#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
)]
fn charset_3(r0: (char, char), r1: (char, char), r2: (char, char)) -> (cs: CharSet)
    requires
        r0.0 <= r0.1,
        r1.0 <= r1.1,
        r2.0 <= r2.1,
        spec_strictly_separated(r0.1, r1.0),
        spec_strictly_separated(r1.1, r2.0),
    ensures
        cs.model() == seq![r0, r1, r2],
        spec_canonical_ranges(cs.model()),
{
    let mut v: Vec<CharRange> = Vec::with_capacity(3);
    v.push(CharRange::from_proven(r0.0, r0.1));
    v.push(CharRange::from_proven(r1.0, r1.1));
    v.push(CharRange::from_proven(r2.0, r2.1));
    proof {
        assert(v.model() =~= seq![r0, r1, r2]);
    }
    CharSet::from_proven_ranges(v)
}

#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
)]
fn charset_4(r0: (char, char), r1: (char, char), r2: (char, char), r3: (char, char)) -> (cs:
    CharSet)
    requires
        r0.0 <= r0.1,
        r1.0 <= r1.1,
        r2.0 <= r2.1,
        r3.0 <= r3.1,
        spec_strictly_separated(r0.1, r1.0),
        spec_strictly_separated(r1.1, r2.0),
        spec_strictly_separated(r2.1, r3.0),
    ensures
        cs.model() == seq![r0, r1, r2, r3],
        spec_canonical_ranges(cs.model()),
{
    let mut v: Vec<CharRange> = Vec::with_capacity(4);
    v.push(CharRange::from_proven(r0.0, r0.1));
    v.push(CharRange::from_proven(r1.0, r1.1));
    v.push(CharRange::from_proven(r2.0, r2.1));
    v.push(CharRange::from_proven(r3.0, r3.1));
    proof {
        assert(v.model() =~= seq![r0, r1, r2, r3]);
    }
    CharSet::from_proven_ranges(v)
}

#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
)]
fn charset_5(
    r0: (char, char),
    r1: (char, char),
    r2: (char, char),
    r3: (char, char),
    r4: (char, char),
) -> (cs: CharSet)
    requires
        r0.0 <= r0.1,
        r1.0 <= r1.1,
        r2.0 <= r2.1,
        r3.0 <= r3.1,
        r4.0 <= r4.1,
        spec_strictly_separated(r0.1, r1.0),
        spec_strictly_separated(r1.1, r2.0),
        spec_strictly_separated(r2.1, r3.0),
        spec_strictly_separated(r3.1, r4.0),
    ensures
        cs.model() == seq![r0, r1, r2, r3, r4],
        spec_canonical_ranges(cs.model()),
{
    let mut v: Vec<CharRange> = Vec::with_capacity(5);
    v.push(CharRange::from_proven(r0.0, r0.1));
    v.push(CharRange::from_proven(r1.0, r1.1));
    v.push(CharRange::from_proven(r2.0, r2.1));
    v.push(CharRange::from_proven(r3.0, r3.1));
    v.push(CharRange::from_proven(r4.0, r4.1));
    proof {
        assert(v.model() =~= seq![r0, r1, r2, r3, r4]);
    }
    CharSet::from_proven_ranges(v)
}

#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
)]
fn printable_line_charset() -> (cs: CharSet)
    ensures
        cs.model() == seq![
            (' ', '~'),
            ('\u{00A0}', '\u{00AC}'),
            ('\u{00AE}', '\u{200A}'),
            ('\u{200E}', '\u{205F}'),
            ('\u{2061}', '\u{FEFE}'),
            ('\u{FF00}', '\u{10FFFF}'),
        ],
        spec_canonical_ranges(cs.model()),
{
    let mut v: Vec<CharRange> = Vec::with_capacity(6);
    v.push(CharRange::from_proven(' ', '~'));
    v.push(CharRange::from_proven('\u{00A0}', '\u{00AC}'));
    v.push(CharRange::from_proven('\u{00AE}', '\u{200A}'));
    v.push(CharRange::from_proven('\u{200E}', '\u{205F}'));
    v.push(CharRange::from_proven('\u{2061}', '\u{FEFE}'));
    v.push(CharRange::from_proven('\u{FF00}', '\u{10FFFF}'));
    proof {
        lemma_sep_concrete('~', '\u{00A0}');
        lemma_sep_concrete('\u{00AC}', '\u{00AE}');
        lemma_sep_concrete('\u{200A}', '\u{200E}');
        lemma_sep_concrete('\u{205F}', '\u{2061}');
        lemma_sep_concrete('\u{FEFE}', '\u{FF00}');
        assert(v.model() =~= seq![
            (' ', '~'),
            ('\u{00A0}', '\u{00AC}'),
            ('\u{00AE}', '\u{200A}'),
            ('\u{200E}', '\u{205F}'),
            ('\u{2061}', '\u{FEFE}'),
            ('\u{FF00}', '\u{10FFFF}'),
        ]);
    }
    CharSet::from_proven_ranges(v)
}

#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
)]
fn printable_multiline_charset() -> (cs: CharSet)
    ensures
        cs.model() == seq![
            ('\n', '\n'),
            (' ', '~'),
            ('\u{00A0}', '\u{00AC}'),
            ('\u{00AE}', '\u{200A}'),
            ('\u{200E}', '\u{205F}'),
            ('\u{2061}', '\u{FEFE}'),
            ('\u{FF00}', '\u{10FFFF}'),
        ],
        spec_canonical_ranges(cs.model()),
{
    let mut v: Vec<CharRange> = Vec::with_capacity(7);
    v.push(CharRange::from_proven('\n', '\n'));
    v.push(CharRange::from_proven(' ', '~'));
    v.push(CharRange::from_proven('\u{00A0}', '\u{00AC}'));
    v.push(CharRange::from_proven('\u{00AE}', '\u{200A}'));
    v.push(CharRange::from_proven('\u{200E}', '\u{205F}'));
    v.push(CharRange::from_proven('\u{2061}', '\u{FEFE}'));
    v.push(CharRange::from_proven('\u{FF00}', '\u{10FFFF}'));
    proof {
        lemma_sep_concrete('\n', ' ');
        lemma_sep_concrete('~', '\u{00A0}');
        lemma_sep_concrete('\u{00AC}', '\u{00AE}');
        lemma_sep_concrete('\u{200A}', '\u{200E}');
        lemma_sep_concrete('\u{205F}', '\u{2061}');
        lemma_sep_concrete('\u{FEFE}', '\u{FF00}');
        assert(v.model() =~= seq![
            ('\n', '\n'),
            (' ', '~'),
            ('\u{00A0}', '\u{00AC}'),
            ('\u{00AE}', '\u{200A}'),
            ('\u{200E}', '\u{205F}'),
            ('\u{2061}', '\u{FEFE}'),
            ('\u{FF00}', '\u{10FFFF}'),
        ]);
    }
    CharSet::from_proven_ranges(v)
}

impl SchemaChar for Ascii {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('\0', '\u{7F}')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(CharSet::from_range(CharRange::from_proven('\0', '\u{7F}')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('\0', '\u{7F}')];
        char_is_scalar(c);
        if c <= '\u{7F}' {
            assert(CharRange::spec_contains(rs[0], c));
        }
    }
}

impl SchemaChar for AsciiGraphic {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('!', '~')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(CharSet::from_range(CharRange::from_proven('!', '~')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('!', '~')];
        if '!' <= c && c <= '~' {
            assert(CharRange::spec_contains(rs[0], c));
        }
    }
}

impl SchemaChar for AsciiAlphabetic {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('A', 'Z'), ('a', 'z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        proof {
            lemma_sep_concrete('Z', 'a');
        }
        Some(charset_2(('A', 'Z'), ('a', 'z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('A', 'Z'), ('a', 'z')];
        if 'A' <= c && c <= 'Z' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if 'a' <= c && c <= 'z' {
            assert(CharRange::spec_contains(rs[1], c));
        }
    }
}

impl SchemaChar for AsciiAlphanumeric {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('0', '9'), ('A', 'Z'), ('a', 'z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        proof {
            lemma_sep_concrete('9', 'A');
            lemma_sep_concrete('Z', 'a');
        }
        Some(charset_3(('0', '9'), ('A', 'Z'), ('a', 'z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('0', '9'), ('A', 'Z'), ('a', 'z')];
        if '0' <= c && c <= '9' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if 'A' <= c && c <= 'Z' {
            assert(CharRange::spec_contains(rs[1], c));
        } else if 'a' <= c && c <= 'z' {
            assert(CharRange::spec_contains(rs[2], c));
        }
    }
}

impl SchemaChar for AsciiUppercaseChar {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('A', 'Z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(CharSet::from_range(CharRange::from_proven('A', 'Z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('A', 'Z')];
        if 'A' <= c && c <= 'Z' {
            assert(CharRange::spec_contains(rs[0], c));
        }
    }
}

impl SchemaChar for AsciiLowercaseChar {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('a', 'z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(CharSet::from_range(CharRange::from_proven('a', 'z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('a', 'z')];
        if 'a' <= c && c <= 'z' {
            assert(CharRange::spec_contains(rs[0], c));
        }
    }
}

impl SchemaChar for AsciiDigit {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('0', '9')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(CharSet::from_range(CharRange::from_proven('0', '9')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('0', '9')];
        if '0' <= c && c <= '9' {
            assert(CharRange::spec_contains(rs[0], c));
        }
    }
}

impl SchemaChar for IdentChar {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        proof {
            lemma_sep_concrete('9', 'A');
            lemma_sep_concrete('Z', '_');
            lemma_sep_concrete('_', 'a');
        }
        Some(charset_4(('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')];
        if '0' <= c && c <= '9' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if 'A' <= c && c <= 'Z' {
            assert(CharRange::spec_contains(rs[1], c));
        } else if c == '_' {
            assert(CharRange::spec_contains(rs[2], c));
        } else if 'a' <= c && c <= 'z' {
            assert(CharRange::spec_contains(rs[3], c));
        }
    }
}

impl SchemaChar for IdentStart {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('A', 'Z'), ('_', '_'), ('a', 'z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        proof {
            lemma_sep_concrete('Z', '_');
            lemma_sep_concrete('_', 'a');
        }
        Some(charset_3(('A', 'Z'), ('_', '_'), ('a', 'z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('A', 'Z'), ('_', '_'), ('a', 'z')];
        if 'A' <= c && c <= 'Z' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if c == '_' {
            assert(CharRange::spec_contains(rs[1], c));
        } else if 'a' <= c && c <= 'z' {
            assert(CharRange::spec_contains(rs[2], c));
        }
    }
}

impl SchemaChar for IdentDashChar {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('-', '-'), ('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        proof {
            lemma_sep_concrete('-', '0');
            lemma_sep_concrete('9', 'A');
            lemma_sep_concrete('Z', '_');
            lemma_sep_concrete('_', 'a');
        }
        Some(charset_5(('-', '-'), ('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('-', '-'), ('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')];
        if c == '-' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if '0' <= c && c <= '9' {
            assert(CharRange::spec_contains(rs[1], c));
        } else if 'A' <= c && c <= 'Z' {
            assert(CharRange::spec_contains(rs[2], c));
        } else if c == '_' {
            assert(CharRange::spec_contains(rs[3], c));
        } else if 'a' <= c && c <= 'z' {
            assert(CharRange::spec_contains(rs[4], c));
        }
    }
}

impl SchemaChar for NonControl {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![(' ', '~'), ('\u{A0}', '\u{10FFFF}')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        proof {
            lemma_sep_concrete('~', '\u{A0}');
        }
        Some(charset_2((' ', '~'), ('\u{A0}', '\u{10FFFF}')))
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![(' ', '~'), ('\u{A0}', '\u{10FFFF}')];
        char_is_scalar(c);
        if !spec_is_control(c) {
            if c <= '~' {
                assert(CharRange::spec_contains(rs[0], c));
            } else {
                assert(CharRange::spec_contains(rs[1], c));
            }
        }
    }
}

impl SchemaChar for PrintableLine {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(
            seq![
                (' ', '~'),
                ('\u{00A0}', '\u{00AC}'),
                ('\u{00AE}', '\u{200A}'),
                ('\u{200E}', '\u{205F}'),
                ('\u{2061}', '\u{FEFE}'),
                ('\u{FF00}', '\u{10FFFF}'),
            ],
        )
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(printable_line_charset())
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![
            (' ', '~'),
            ('\u{00A0}', '\u{00AC}'),
            ('\u{00AE}', '\u{200A}'),
            ('\u{200E}', '\u{205F}'),
            ('\u{2061}', '\u{FEFE}'),
            ('\u{FF00}', '\u{10FFFF}'),
        ];
        char_is_scalar(c);
        if Self::spec_matches(c) {
            if c <= '~' {
                assert(CharRange::spec_contains(rs[0], c));
            } else if c <= '\u{00AC}' {
                assert(CharRange::spec_contains(rs[1], c));
            } else if c <= '\u{200A}' {
                assert(CharRange::spec_contains(rs[2], c));
            } else if c <= '\u{205F}' {
                assert(CharRange::spec_contains(rs[3], c));
            } else if c <= '\u{FEFE}' {
                assert(CharRange::spec_contains(rs[4], c));
            } else {
                assert(CharRange::spec_contains(rs[5], c));
            }
        }
    }
}

impl SchemaChar for PrintableMultiline {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(
            seq![
                ('\n', '\n'),
                (' ', '~'),
                ('\u{00A0}', '\u{00AC}'),
                ('\u{00AE}', '\u{200A}'),
                ('\u{200E}', '\u{205F}'),
                ('\u{2061}', '\u{FEFE}'),
                ('\u{FF00}', '\u{10FFFF}'),
            ],
        )
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(printable_multiline_charset())
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![
            ('\n', '\n'),
            (' ', '~'),
            ('\u{00A0}', '\u{00AC}'),
            ('\u{00AE}', '\u{200A}'),
            ('\u{200E}', '\u{205F}'),
            ('\u{2061}', '\u{FEFE}'),
            ('\u{FF00}', '\u{10FFFF}'),
        ];
        char_is_scalar(c);
        if Self::spec_matches(c) {
            if c == '\n' {
                assert(CharRange::spec_contains(rs[0], c));
            } else if c <= '~' {
                assert(CharRange::spec_contains(rs[1], c));
            } else if c <= '\u{00AC}' {
                assert(CharRange::spec_contains(rs[2], c));
            } else if c <= '\u{200A}' {
                assert(CharRange::spec_contains(rs[3], c));
            } else if c <= '\u{205F}' {
                assert(CharRange::spec_contains(rs[4], c));
            } else if c <= '\u{FEFE}' {
                assert(CharRange::spec_contains(rs[5], c));
            } else {
                assert(CharRange::spec_contains(rs[6], c));
            }
        }
    }
}

impl<const CODE: u32> SchemaChar for CharLiteral<CODE> {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        if vstd::utf8::is_scalar(CODE) {
            Some(seq![(CODE as char, CODE as char)])
        } else {
            None
        }
    }

    fn char_set() -> (cs: Option<CharSet>) {
        force_gate::<CharCodeGate<CODE>>();
        let ch = unwrap_proved_some(char_from_u32(CODE));
        proof {
            vstd::utf8::char_u32_cast(ch, CODE);
        }
        Some(CharSet::single(ch))
    }

    proof fn lemma_char_set_exact(c: char) {
        char_is_scalar(c);
        if vstd::utf8::is_scalar(CODE) {
            let target = CODE as char;
            vstd::utf8::char_u32_cast(target, CODE);
            let rs = seq![(target, target)];
            if (c as u32) == CODE {
                vstd::utf8::char_u32_cast(c, CODE);
                assert(c == target);
                assert(CharRange::spec_contains(rs[0], c));
            }
        } else {
            assert((c as u32) != CODE);
        }
    }
}

fn charset_union_opt(a: Option<CharSet>, b: Option<CharSet>) -> (cs: Option<CharSet>)
    requires
        match &a {
            Some(sa) => spec_canonical_ranges(sa.model()),
            None => true,
        },
        match &b {
            Some(sb) => spec_canonical_ranges(sb.model()),
            None => true,
        },
    ensures
        match &cs {
            Some(c) => spec_canonical_ranges(c.model()),
            None => true,
        },
        match (a, b) {
            (Some(sa), Some(sb)) => match cs {
                Some(u) => u.model() == spec_charset_union(sa.model(), sb.model()),
                None => false,
            },
            (Some(sa), None) => cs == Some(sa),
            (None, Some(sb)) => cs == Some(sb),
            (None, None) => cs.is_none(),
        },
{
    match (a, b) {
        (Some(sa), Some(sb)) => {
            let u = sa.union(&sb);
            proof {
                lemma_charset_union_props(sa.model(), sb.model());
                let expected = spec_charset_union(sa.model(), sb.model());
                assert forall|c: char|
                    #![auto]
                    spec_ranges_contains(u.model(), c) <==> spec_ranges_contains(expected, c) by {
                    assert(u.spec_contains(c) <==> (sa.spec_contains(c) || sb.spec_contains(c)));
                };
                lemma_canonical_unique(u.model(), expected);
            }
            Some(u)
        },
        (Some(sa), None) => Some(sa),
        (None, Some(sb)) => Some(sb),
        (None, None) => None,
    }
}

fn charset_difference_opt(a: Option<CharSet>, b: Option<CharSet>) -> (cs: Option<CharSet>)
    requires
        match &a {
            Some(sa) => spec_canonical_ranges(sa.model()),
            None => true,
        },
        match &b {
            Some(sb) => spec_canonical_ranges(sb.model()),
            None => true,
        },
    ensures
        match &cs {
            Some(c) => spec_canonical_ranges(c.model()),
            None => true,
        },
        match (a, b) {
            (Some(sa), Some(sb)) => match (&cs, spec_charset_difference(sa.model(), sb.model())) {
                (Some(actual), Some(expected)) => actual.model() == expected,
                (None, None) => true,
                _ => false,
            },
            (Some(sa), None) => cs == Some(sa),
            (None, _) => cs.is_none(),
        },
{
    match (a, b) {
        (Some(sa), Some(sb)) => {
            let d = sa.difference(&sb);
            proof {
                lemma_charset_difference_props(sa.model(), sb.model());
                match (&d, spec_charset_difference(sa.model(), sb.model())) {
                    (Some(actual), Some(expected)) => {
                        assert forall|c: char|
                            #![auto]
                            spec_ranges_contains(actual.model(), c) <==> spec_ranges_contains(
                                expected,
                                c,
                            ) by {
                            assert(actual.spec_contains(c) <==> (sa.spec_contains(c)
                                && !sb.spec_contains(c)));
                        };
                        lemma_canonical_unique(actual.model(), expected);
                    },
                    (None, None) => {},
                    (Some(actual), None) => {
                        let c0 = actual.model()[0].0;
                        assert(CharRange::spec_contains(actual.model()[0], c0));
                        assert(actual.spec_contains(c0));
                        assert(sa.spec_contains(c0) && !sb.spec_contains(c0));
                    },
                    (None, Some(expected)) => {
                        let c0 = expected[0].0;
                        assert(CharRange::spec_contains(expected[0], c0));
                        assert(spec_ranges_contains(expected, c0));
                        assert(sa.spec_contains(c0) && !sb.spec_contains(c0));
                    },
                }
            }
            d
        },
        (Some(sa), None) => Some(sa),
        (None, _) => None,
    }
}

impl<A: SchemaChar, B: SchemaChar> SchemaChar for CharEither<A, B> {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        match (A::spec_char_set(), B::spec_char_set()) {
            (Some(a), Some(b)) => Some(spec_charset_union(a, b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }
    }

    fn char_set() -> (cs: Option<CharSet>) {
        charset_union_opt(A::char_set(), B::char_set())
    }

    proof fn lemma_char_set_exact(c: char) {
        A::lemma_char_set_exact(c);
        B::lemma_char_set_exact(c);
        if let (Some(a), Some(b)) = (A::spec_char_set(), B::spec_char_set()) {
            lemma_charset_union_props(a, b);
        }
    }
}

impl<A: SchemaChar, B: SchemaChar> SchemaChar for CharExcept<A, B> {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        match (A::spec_char_set(), B::spec_char_set()) {
            (Some(a), Some(b)) => spec_charset_difference(a, b),
            (Some(a), None) => Some(a),
            (None, _) => None,
        }
    }

    fn char_set() -> (cs: Option<CharSet>) {
        charset_difference_opt(A::char_set(), B::char_set())
    }

    proof fn lemma_char_set_exact(c: char) {
        A::lemma_char_set_exact(c);
        B::lemma_char_set_exact(c);
        if let (Some(a), Some(b)) = (A::spec_char_set(), B::spec_char_set()) {
            lemma_charset_difference_props(a, b);
        }
    }
}

#[cfg(feature = "hex")]
fn hex_any_charset() -> (cs: CharSet)
    ensures
        cs.model() == seq![('0', '9'), ('A', 'F'), ('a', 'f')],
        spec_canonical_ranges(cs.model()),
{
    proof {
        lemma_sep_concrete('9', 'A');
        lemma_sep_concrete('F', 'a');
    }
    charset_3(('0', '9'), ('A', 'F'), ('a', 'f'))
}

#[cfg(feature = "hex")]
fn hex_lower_charset() -> (cs: CharSet)
    ensures
        cs.model() == seq![('0', '9'), ('a', 'f')],
        spec_canonical_ranges(cs.model()),
{
    proof {
        lemma_sep_concrete('9', 'a');
    }
    charset_2(('0', '9'), ('a', 'f'))
}

#[cfg(feature = "hex")]
impl SchemaChar for HexChar {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('0', '9'), ('A', 'F'), ('a', 'f')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(hex_any_charset())
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('0', '9'), ('A', 'F'), ('a', 'f')];
        if '0' <= c && c <= '9' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if 'A' <= c && c <= 'F' {
            assert(CharRange::spec_contains(rs[1], c));
        } else if 'a' <= c && c <= 'f' {
            assert(CharRange::spec_contains(rs[2], c));
        }
    }
}

#[cfg(feature = "hex")]
impl SchemaChar for HexLowerChar {
    open spec fn spec_char_set() -> Option<Seq<(char, char)>> {
        Some(seq![('0', '9'), ('a', 'f')])
    }

    fn char_set() -> (cs: Option<CharSet>) {
        Some(hex_lower_charset())
    }

    proof fn lemma_char_set_exact(c: char) {
        let rs = seq![('0', '9'), ('a', 'f')];
        if '0' <= c && c <= '9' {
            assert(CharRange::spec_contains(rs[0], c));
        } else if 'a' <= c && c <= 'f' {
            assert(CharRange::spec_contains(rs[1], c));
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 4. Numeric Bounds (`SchemaRule` + `SchemaInterval`) and `Not` / `Xor`
// ═════════════════════════════════════════════════════════════════════════════
impl<T: IntSchemaValue, const MIN: i128> SchemaRule<T> for AtLeast<MIN> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(MIN as int), hi: None },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(<Self as SchemaInterval<T>>::interval_bounds())
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
    }
}

impl<T: IntSchemaValue, const MIN: i128> SchemaInterval<T> for AtLeast<MIN> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (Some(MIN as int), None)
    }

    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        (Some(MIN), None)
    }

    proof fn lemma_interval_schema() {
    }
}

impl<T: IntSchemaValue, const MAX: i128> SchemaRule<T> for AtMost<MAX> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval { kind: IntScalarKind::Integer, lo: None, hi: Some(MAX as int) },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(<Self as SchemaInterval<T>>::interval_bounds())
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
    }
}

impl<T: IntSchemaValue, const MAX: i128> SchemaInterval<T> for AtMost<MAX> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (None, Some(MAX as int))
    }

    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        (None, Some(MAX))
    }

    proof fn lemma_interval_schema() {
    }
}

impl<T: IntSchemaValue, const MIN: i128, const MAX: i128> SchemaRule<T> for Within<MIN, MAX> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Integer,
                    lo: Some(MIN as int),
                    hi: Some(MAX as int),
                },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(<Self as SchemaInterval<T>>::interval_bounds())
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
    }
}

impl<T: IntSchemaValue, const MIN: i128, const MAX: i128> SchemaInterval<T> for Within<MIN, MAX> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (Some(MIN as int), Some(MAX as int))
    }

    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        (Some(MIN), Some(MAX))
    }

    proof fn lemma_interval_schema() {
    }
}

impl<T: IntSchemaValue, const MIN: i128> SchemaRule<T> for GreaterThan<MIN> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Integer,
                    lo: Some((MIN as int) + 1),
                    hi: None,
                },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(<Self as SchemaInterval<T>>::interval_bounds())
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
    }
}

impl<T: IntSchemaValue, const MIN: i128> SchemaInterval<T> for GreaterThan<MIN> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (Some((MIN as int) + 1), None)
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves MIN < T::spec_native_max() <= i128::MAX from GreaterThan::rule_wf"
    )]
    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        proof {
            T::lemma_native_bounds();
        }
        (Some(MIN + 1), None)
    }

    proof fn lemma_interval_schema() {
    }
}

impl<T: IntSchemaValue, const MAX: i128> SchemaRule<T> for LessThan<MAX> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Integer,
                    lo: None,
                    hi: Some((MAX as int) - 1),
                },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(<Self as SchemaInterval<T>>::interval_bounds())
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
    }
}

impl<T: IntSchemaValue, const MAX: i128> SchemaInterval<T> for LessThan<MAX> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (None, Some((MAX as int) - 1))
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves i128::MIN <= T::spec_native_min() < MAX from LessThan::rule_wf"
    )]
    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        proof {
            T::lemma_native_bounds();
        }
        (None, Some(MAX - 1))
    }

    proof fn lemma_interval_schema() {
    }
}

impl<T: IntSchemaValue, const N: i128> SchemaRule<T> for EqualTo<N> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Integer,
                    lo: Some(N as int),
                    hi: Some(N as int),
                },
            ),
        )
    }

    fn schema() -> (s: Schema) {
        integer_interval_from_bounds(<Self as SchemaInterval<T>>::interval_bounds())
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
    }
}

impl<T: IntSchemaValue, const N: i128> SchemaInterval<T> for EqualTo<N> {
    open spec fn spec_interval_bounds() -> (Option<int>, Option<int>) {
        (Some(N as int), Some(N as int))
    }

    fn interval_bounds() -> (bounds: (Option<i128>, Option<i128>)) {
        (Some(N), Some(N))
    }

    proof fn lemma_interval_schema() {
    }
}

/// Lower complement half `(-∞, lo - 1]` for an integer interval lower bound
/// (`Empty` when `lo` is `None` or `i128::MIN`).
pub open spec fn spec_complement_left(lo: Option<int>) -> SpecSchema {
    match lo {
        Some(l) => if l > i128::MIN as int {
            SpecSchema::Interval(
                SpecScalarInterval::Int(
                    SpecIntInterval { kind: IntScalarKind::Integer, lo: None, hi: Some(l - 1) },
                ),
            )
        } else {
            SpecSchema::Empty
        },
        None => SpecSchema::Empty,
    }
}

/// Upper complement half `[hi + 1, +∞)` for an integer interval upper bound
/// (`Empty` when `hi` is `None` or `i128::MAX`).
pub open spec fn spec_complement_right(hi: Option<int>) -> SpecSchema {
    match hi {
        Some(h) => if h < i128::MAX as int {
            SpecSchema::Interval(
                SpecScalarInterval::Int(
                    SpecIntInterval { kind: IntScalarKind::Integer, lo: Some(h + 1), hi: None },
                ),
            )
        } else {
            SpecSchema::Empty
        },
        None => SpecSchema::Empty,
    }
}

/// Exact canonical complement of an integer interval `(lo, hi)` over `i128`.
pub open spec fn spec_interval_complement(bounds: (Option<int>, Option<int>)) -> SpecSchema {
    spec_schema_union(seq![spec_complement_left(bounds.0), spec_complement_right(bounds.1)])
}

/// Exact canonical symmetric difference of two integer intervals via flat
/// interval-difference union (`(a \ b) ∪ (b \ a)`).
pub open spec fn spec_interval_xor(
    a_schema: SpecSchema,
    a_bounds: (Option<int>, Option<int>),
    b_schema: SpecSchema,
    b_bounds: (Option<int>, Option<int>),
) -> SpecSchema {
    spec_schema_union(
        seq![
            spec_schema_intersect(a_schema, spec_complement_left(b_bounds.0)),
            spec_schema_intersect(a_schema, spec_complement_right(b_bounds.1)),
            spec_schema_intersect(b_schema, spec_complement_left(a_bounds.0)),
            spec_schema_intersect(b_schema, spec_complement_right(a_bounds.1)),
        ],
    )
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus checks l > i128::MIN before computing l - 1"
)]
const fn complement_left_exec(lo: Option<i128>) -> (s: Schema)
    ensures
        s.model() == spec_complement_left(spec_opt_i128_model(lo)),
{
    match lo {
        Some(l) => if l > i128::MIN {
            integer_interval_from_bounds((None, Some(l - 1)))
        } else {
            Schema::empty()
        },
        None => Schema::empty(),
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus checks h < i128::MAX before computing h + 1"
)]
const fn complement_right_exec(hi: Option<i128>) -> (s: Schema)
    ensures
        s.model() == spec_complement_right(spec_opt_i128_model(hi)),
{
    match hi {
        Some(h) => if h < i128::MAX {
            integer_interval_from_bounds((Some(h + 1), None))
        } else {
            Schema::empty()
        },
        None => Schema::empty(),
    }
}

proof fn lemma_complement_halves_denotes(bounds: (Option<int>, Option<int>), v: int)
    requires
        i128::MIN as int <= v && v <= i128::MAX as int,
    ensures
        (spec_complement_left(bounds.0).denotes(SpecSchemaValue::Int(v)) || spec_complement_right(
            bounds.1,
        ).denotes(SpecSchemaValue::Int(v))) <==> !SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval { kind: IntScalarKind::Integer, lo: bounds.0, hi: bounds.1 },
            ),
        ).denotes(SpecSchemaValue::Int(v)),
{
}

proof fn lemma_union_pair_denotes(a: SpecSchema, b: SpecSchema, sv: SpecSchemaValue)
    ensures
        spec_schema_union(seq![a, b]).denotes(sv) <==> (a.denotes(sv) || b.denotes(sv)),
{
    let items = seq![a, b];
    lemma_spec_schema_union_denotes(items, sv);
    if spec_schema_union(items).denotes(sv) {
        let i = choose|i: int| 0 <= i < items.len() && (#[trigger] items[i]).denotes(sv);
        if i == 0 {
            assert(a.denotes(sv));
        } else {
            assert(i == 1);
            assert(b.denotes(sv));
        }
    }
    if a.denotes(sv) {
        assert(items[0].denotes(sv));
    } else if b.denotes(sv) {
        assert(items[1].denotes(sv));
    }
}

impl<
    T: IntSchemaValue + Copy,
    R: SchemaInterval<T> + PureFilter<T, Error = NumericError>,
> SchemaRule<T> for Not<R> {
    open spec fn spec_schema() -> SpecSchema {
        spec_interval_complement(R::spec_interval_bounds())
    }

    fn schema() -> (s: Schema) {
        let (lo, hi) = R::interval_bounds();
        Schema::union_pair(complement_left_exec(lo), complement_right_exec(hi))
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
        R::lemma_pure_filter(v);
        R::lemma_schema_exact(v);
        R::lemma_interval_schema();
        let bounds = R::spec_interval_bounds();
        lemma_union_pair_denotes(
            spec_complement_left(bounds.0),
            spec_complement_right(bounds.1),
            SpecSchemaValue::Int(v),
        );
        lemma_complement_halves_denotes(bounds, v);
    }
}

impl<
    T: IntSchemaValue + Copy,
    A: SchemaInterval<T> + PureFilter<T, Error = NumericError>,
    B: SchemaInterval<T> + PureFilter<T, Error = NumericError>,
> SchemaRule<T> for Xor<A, B> {
    open spec fn spec_schema() -> SpecSchema {
        spec_interval_xor(
            A::spec_schema(),
            A::spec_interval_bounds(),
            B::spec_schema(),
            B::spec_interval_bounds(),
        )
    }

    #[expect(
        clippy::vec_init_then_push,
        reason = "Verus verifies Vec::with_capacity + push directly without vec! macro expansion"
    )]
    fn schema() -> (s: Schema) {
        let a_bounds = A::interval_bounds();
        let b_bounds = B::interval_bounds();
        let a_schema = A::schema();
        let b_schema = B::schema();
        let mut pieces: Vec<Schema> = Vec::with_capacity(4);
        pieces.push(Schema::intersect(a_schema.verified_clone(), complement_left_exec(b_bounds.0)));
        pieces.push(Schema::intersect(a_schema, complement_right_exec(b_bounds.1)));
        pieces.push(Schema::intersect(b_schema.verified_clone(), complement_left_exec(a_bounds.0)));
        pieces.push(Schema::intersect(b_schema, complement_right_exec(a_bounds.1)));
        proof {
            assert(pieces.model() =~= seq![
                spec_schema_intersect(
                    A::spec_schema(),
                    spec_complement_left(B::spec_interval_bounds().0),
                ),
                spec_schema_intersect(
                    A::spec_schema(),
                    spec_complement_right(B::spec_interval_bounds().1),
                ),
                spec_schema_intersect(
                    B::spec_schema(),
                    spec_complement_left(A::spec_interval_bounds().0),
                ),
                spec_schema_intersect(
                    B::spec_schema(),
                    spec_complement_right(A::spec_interval_bounds().1),
                ),
            ]);
        }
        Schema::union(pieces)
    }

    proof fn lemma_schema_exact(v: int) {
        T::lemma_int_schema_val(v);
        A::lemma_pure_filter(v);
        B::lemma_pure_filter(v);
        A::lemma_schema_exact(v);
        B::lemma_schema_exact(v);
        A::lemma_interval_schema();
        B::lemma_interval_schema();
        let sv = SpecSchemaValue::Int(v);
        let sa = A::spec_schema();
        let sb = B::spec_schema();
        let ab = A::spec_interval_bounds();
        let bb = B::spec_interval_bounds();
        let p0 = spec_schema_intersect(sa, spec_complement_left(bb.0));
        let p1 = spec_schema_intersect(sa, spec_complement_right(bb.1));
        let p2 = spec_schema_intersect(sb, spec_complement_left(ab.0));
        let p3 = spec_schema_intersect(sb, spec_complement_right(ab.1));
        let pieces = seq![p0, p1, p2, p3];
        lemma_spec_schema_union_denotes(pieces, sv);
        lemma_spec_schema_intersect_denotes(sa, spec_complement_left(bb.0), sv);
        lemma_spec_schema_intersect_denotes(sa, spec_complement_right(bb.1), sv);
        lemma_spec_schema_intersect_denotes(sb, spec_complement_left(ab.0), sv);
        lemma_spec_schema_intersect_denotes(sb, spec_complement_right(ab.1), sv);
        lemma_complement_halves_denotes(ab, v);
        lemma_complement_halves_denotes(bb, v);
        if Self::spec_schema().denotes(sv) {
            let idx = choose|i: int| 0 <= i < pieces.len() && (#[trigger] pieces[i]).denotes(sv);
            if idx == 0 {
                assert(p0.denotes(sv));
            } else if idx == 1 {
                assert(p1.denotes(sv));
            } else if idx == 2 {
                assert(p2.denotes(sv));
            } else {
                assert(idx == 3 && p3.denotes(sv));
            }
        }
        if A::spec_admits(v) && !B::spec_admits(v) {
            if spec_complement_left(bb.0).denotes(sv) {
                assert(pieces[0].denotes(sv));
            } else {
                assert(pieces[1].denotes(sv));
            }
        } else if B::spec_admits(v) && !A::spec_admits(v) {
            if spec_complement_left(ab.0).denotes(sv) {
                assert(pieces[2].denotes(sv));
            } else {
                assert(pieces[3].denotes(sv));
            }
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 5. Duration Bounds (`DurationAtLeast`, `DurationAtMost`, `DurationInRange`)
// ═════════════════════════════════════════════════════════════════════════════
impl<const MIN_NANOS: u128> SchemaRule<Duration> for DurationAtLeast<MIN_NANOS> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Duration,
                    lo: Some(MIN_NANOS as int),
                    hi: None,
                },
            ),
        )
    }

    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_wrap,
        reason = "Verus proves MIN_NANOS <= DURATION_MAX_NANOS < i128::MAX from DurationAtLeast::rule_wf"
    )]
    fn schema() -> (s: Schema) {
        duration_interval_from_bounds((Some(MIN_NANOS as i128), None))
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

impl<const MAX_NANOS: u128> SchemaRule<Duration> for DurationAtMost<MAX_NANOS> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Duration,
                    lo: None,
                    hi: Some(MAX_NANOS as int),
                },
            ),
        )
    }

    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_wrap,
        reason = "Verus proves MAX_NANOS <= DURATION_MAX_NANOS < i128::MAX from DurationAtMost::rule_wf"
    )]
    fn schema() -> (s: Schema) {
        duration_interval_from_bounds((None, Some(MAX_NANOS as i128)))
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> SchemaRule<Duration> for DurationInRange<
    MIN_NANOS,
    MAX_NANOS,
> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Duration,
                    lo: Some(MIN_NANOS as int),
                    hi: Some(MAX_NANOS as int),
                },
            ),
        )
    }

    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_wrap,
        reason = "Verus proves MIN_NANOS <= MAX_NANOS <= DURATION_MAX_NANOS < i128::MAX from DurationInRange::rule_wf"
    )]
    fn schema() -> (s: Schema) {
        duration_interval_from_bounds((Some(MIN_NANOS as i128), Some(MAX_NANOS as i128)))
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 6. String Grammar Rules (`LenChars`, `LenBytes`, `NonEmpty`, `EachChar`,
//    `FirstChar`, `HexFixedLower`, `HexFixedAny`)
// ═════════════════════════════════════════════════════════════════════════════
proof fn lemma_full_charset_contains_all(c: char)
    ensures
        spec_ranges_contains(seq![('\0', '\u{10FFFF}')], c),
{
    let full = seq![('\0', '\u{10FFFF}')];
    char_is_scalar(c);
    assert(CharRange::spec_contains(full[0], c));
}

proof fn lemma_full_charset_canonical()
    ensures
        spec_canonical_ranges(seq![('\0', '\u{10FFFF}')]),
{
    let full = seq![('\0', '\u{10FFFF}')];
    assert(full.len() == 1);
    assert(CharRange::spec_admits(full[0]));
}

impl<S: StrSchemaValue, const MIN: usize, const MAX: usize> SchemaRule<S> for LenChars<MIN, MAX> {
    open spec fn spec_schema() -> SpecSchema {
        spec_string((MIN as int, MAX as int), LenUnit::Chars, seq![('\0', '\u{10FFFF}')], None)
    }

    fn schema() -> (s: Schema) {
        Schema::string(LenBound::from_proven(MIN, MAX), LenUnit::Chars, CharSet::full(), None)
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        lemma_full_charset_canonical();
        lemma_spec_string_denotes(
            (MIN as int, MAX as int),
            LenUnit::Chars,
            seq![('\0', '\u{10FFFF}')],
            None,
            SpecSchemaValue::Str(v),
        );
        assert forall|i: int| 0 <= i < v.len() implies spec_ranges_contains(
            seq![('\0', '\u{10FFFF}')],
            #[trigger] v[i],
        ) by {
            lemma_full_charset_contains_all(v[i]);
        };
    }
}

impl<S: StrSchemaValue, const MIN: usize, const MAX: usize> SchemaRule<S> for LenBytes<MIN, MAX> {
    open spec fn spec_schema() -> SpecSchema {
        spec_string((MIN as int, MAX as int), LenUnit::Bytes, seq![('\0', '\u{10FFFF}')], None)
    }

    fn schema() -> (s: Schema) {
        Schema::string(LenBound::from_proven(MIN, MAX), LenUnit::Bytes, CharSet::full(), None)
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        lemma_full_charset_canonical();
        lemma_spec_string_denotes(
            (MIN as int, MAX as int),
            LenUnit::Bytes,
            seq![('\0', '\u{10FFFF}')],
            None,
            SpecSchemaValue::Str(v),
        );
        assert forall|i: int| 0 <= i < v.len() implies spec_ranges_contains(
            seq![('\0', '\u{10FFFF}')],
            #[trigger] v[i],
        ) by {
            lemma_full_charset_contains_all(v[i]);
        };
    }
}

impl<S: StrSchemaValue> SchemaRule<S> for NonEmpty {
    open spec fn spec_schema() -> SpecSchema {
        spec_string((1int, usize::MAX as int), LenUnit::Chars, seq![('\0', '\u{10FFFF}')], None)
    }

    fn schema() -> (s: Schema) {
        Schema::string(LenBound::from_proven(1, usize::MAX), LenUnit::Chars, CharSet::full(), None)
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        lemma_char_len_le_utf8_len(v);
        lemma_full_charset_canonical();
        lemma_spec_string_denotes(
            (1int, usize::MAX as int),
            LenUnit::Chars,
            seq![('\0', '\u{10FFFF}')],
            None,
            SpecSchemaValue::Str(v),
        );
        assert forall|i: int| 0 <= i < v.len() implies spec_ranges_contains(
            seq![('\0', '\u{10FFFF}')],
            #[trigger] v[i],
        ) by {
            lemma_full_charset_contains_all(v[i]);
        };
    }
}

#[expect(
    clippy::option_if_let_else,
    reason = "Verus verifies match directly without closure overhead"
)]
fn each_char_schema(cs: Option<CharSet>) -> (s: Schema)
    ensures
        s.model() == match cs {
            Some(c) => spec_string((0int, usize::MAX as int), LenUnit::Chars, c.model(), None),
            None => spec_string((0int, 0int), LenUnit::Chars, seq![('\0', '\u{10FFFF}')], None),
        },
{
    match cs {
        Some(c) => Schema::string(LenBound::unbounded(), LenUnit::Chars, c, None),
        None => Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None),
    }
}

#[expect(
    clippy::option_if_let_else,
    reason = "Verus verifies match directly without closure overhead"
)]
fn first_char_schema(cs: Option<CharSet>) -> (s: Schema)
    ensures
        s.model() == match cs {
            Some(c) => spec_string(
                (0int, usize::MAX as int),
                LenUnit::Chars,
                seq![('\0', '\u{10FFFF}')],
                Some(c.model()),
            ),
            None => spec_string((0int, 0int), LenUnit::Chars, seq![('\0', '\u{10FFFF}')], None),
        },
{
    match cs {
        Some(c) => Schema::string(LenBound::unbounded(), LenUnit::Chars, CharSet::full(), Some(c)),
        None => Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None),
    }
}

impl<S: StrSchemaValue, P: SchemaChar> SchemaRule<S> for EachChar<P> {
    open spec fn spec_schema() -> SpecSchema {
        match P::spec_char_set() {
            Some(cs) => spec_string((0int, usize::MAX as int), LenUnit::Chars, cs, None),
            None => spec_string((0int, 0int), LenUnit::Chars, seq![('\0', '\u{10FFFF}')], None),
        }
    }

    fn schema() -> (s: Schema) {
        each_char_schema(P::char_set())
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        lemma_char_len_le_utf8_len(v);
        match P::spec_char_set() {
            Some(cs) => {
                P::lemma_char_set_exact('\0');
                lemma_spec_string_denotes(
                    (0int, usize::MAX as int),
                    LenUnit::Chars,
                    cs,
                    None,
                    SpecSchemaValue::Str(v),
                );
                assert forall|i: int| 0 <= i < v.len() implies (spec_ranges_contains(
                    cs,
                    #[trigger] v[i],
                ) <==> P::spec_matches(v[i])) by {
                    P::lemma_char_set_exact(v[i]);
                };
            },
            None => {
                lemma_full_charset_canonical();
                lemma_spec_string_denotes(
                    (0int, 0int),
                    LenUnit::Chars,
                    seq![('\0', '\u{10FFFF}')],
                    None,
                    SpecSchemaValue::Str(v),
                );
                if v.len() > 0 {
                    P::lemma_char_set_exact(v[0]);
                    assert(!P::spec_matches(v[0]));
                }
            },
        }
    }
}

impl<S: StrSchemaValue, P: SchemaChar> SchemaRule<S> for FirstChar<P> {
    open spec fn spec_schema() -> SpecSchema {
        match P::spec_char_set() {
            Some(cs) => spec_string(
                (0int, usize::MAX as int),
                LenUnit::Chars,
                seq![('\0', '\u{10FFFF}')],
                Some(cs),
            ),
            None => spec_string((0int, 0int), LenUnit::Chars, seq![('\0', '\u{10FFFF}')], None),
        }
    }

    fn schema() -> (s: Schema) {
        first_char_schema(P::char_set())
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        lemma_char_len_le_utf8_len(v);
        lemma_full_charset_canonical();
        match P::spec_char_set() {
            Some(cs) => {
                P::lemma_char_set_exact('\0');
                lemma_spec_string_denotes(
                    (0int, usize::MAX as int),
                    LenUnit::Chars,
                    seq![('\0', '\u{10FFFF}')],
                    Some(cs),
                    SpecSchemaValue::Str(v),
                );
            },
            None => {
                lemma_spec_string_denotes(
                    (0int, 0int),
                    LenUnit::Chars,
                    seq![('\0', '\u{10FFFF}')],
                    None,
                    SpecSchemaValue::Str(v),
                );
            },
        }
        assert forall|i: int| 0 <= i < v.len() implies spec_ranges_contains(
            seq![('\0', '\u{10FFFF}')],
            #[trigger] v[i],
        ) by {
            lemma_full_charset_contains_all(v[i]);
        };
        if v.len() > 0 {
            P::lemma_char_set_exact(v[0]);
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrSchemaValue, const LEN: usize> SchemaRule<S> for HexFixedLower<LEN> {
    open spec fn spec_schema() -> SpecSchema {
        spec_string((LEN as int, LEN as int), LenUnit::Bytes, seq![('0', '9'), ('a', 'f')], None)
    }

    fn schema() -> (s: Schema) {
        Schema::string(LenBound::exact(LEN), LenUnit::Bytes, hex_lower_charset(), None)
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        HexLowerChar::lemma_char_set_exact('\0');
        lemma_spec_string_denotes(
            (LEN as int, LEN as int),
            LenUnit::Bytes,
            seq![('0', '9'), ('a', 'f')],
            None,
            SpecSchemaValue::Str(v),
        );
        assert forall|i: int| 0 <= i < v.len() implies (spec_ranges_contains(
            seq![('0', '9'), ('a', 'f')],
            #[trigger] v[i],
        ) <==> <HexLowerChar as crate::primitive::string::CharPredicate>::spec_matches(v[i])) by {
            HexLowerChar::lemma_char_set_exact(v[i]);
        };
    }
}

#[cfg(feature = "hex")]
impl<S: StrSchemaValue, const LEN: usize> SchemaRule<S> for HexFixedAny<LEN> {
    open spec fn spec_schema() -> SpecSchema {
        spec_string(
            (LEN as int, LEN as int),
            LenUnit::Bytes,
            seq![('0', '9'), ('A', 'F'), ('a', 'f')],
            None,
        )
    }

    fn schema() -> (s: Schema) {
        Schema::string(LenBound::exact(LEN), LenUnit::Bytes, hex_any_charset(), None)
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
        HexChar::lemma_char_set_exact('\0');
        lemma_spec_string_denotes(
            (LEN as int, LEN as int),
            LenUnit::Bytes,
            seq![('0', '9'), ('A', 'F'), ('a', 'f')],
            None,
            SpecSchemaValue::Str(v),
        );
        assert forall|i: int| 0 <= i < v.len() implies (spec_ranges_contains(
            seq![('0', '9'), ('A', 'F'), ('a', 'f')],
            #[trigger] v[i],
        ) <==> <HexChar as crate::primitive::string::CharPredicate>::spec_matches(v[i])) by {
            HexChar::lemma_char_set_exact(v[i]);
        };
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 7. Collection Rules (`LenItems`, `AllItems`, `Distinct`,
//    `UniqueByKey<IdentityKey>`, `Sorted<IdentityKey>`)
// ═════════════════════════════════════════════════════════════════════════════
impl<T: SchemaValue + 'static, const MIN: usize, const MAX: usize> SchemaRule<Vec<T>> for LenItems<
    MIN,
    MAX,
> {
    open spec fn spec_schema() -> SpecSchema {
        spec_collection((MIN as int, MAX as int), None, false, false)
    }

    fn schema() -> (s: Schema) {
        Schema::collection(LenBound::from_proven(MIN, MAX), None, false, false)
    }

    proof fn lemma_schema_exact(v: Seq<T::M>) {
        lemma_spec_collection_denotes(
            (MIN as int, MAX as int),
            None,
            false,
            false,
            Vec::<T>::to_schema_val(v),
        );
    }
}

impl<T: SchemaValue + 'static, R: SchemaRule<T>> SchemaRule<Vec<T>> for AllItems<R> {
    open spec fn spec_schema() -> SpecSchema {
        spec_collection((0int, usize::MAX as int), Some(Box::new(R::spec_schema())), false, false)
    }

    fn schema() -> (s: Schema) {
        Schema::collection(LenBound::unbounded(), Some(R::schema()), false, false)
    }

    proof fn lemma_schema_exact(v: Seq<T::M>) {
        lemma_spec_collection_denotes(
            (0int, usize::MAX as int),
            Some(Box::new(R::spec_schema())),
            false,
            false,
            Vec::<T>::to_schema_val(v),
        );
        let items = match Vec::<T>::to_schema_val(v) {
            SpecSchemaValue::Collection(s) => s,
            _ => Seq::empty(),
        };
        assert(items.len() == v.len());
        let raw = SpecSchema::Collection {
            len: (0int, usize::MAX as int),
            element: Some(Box::new(R::spec_schema())),
            sorted: false,
            unique: false,
        };
        if raw.denotes(Vec::<T>::to_schema_val(v)) {
            assert forall|i: int| 0 <= i < v.len() implies R::spec_carried(#[trigger] v[i]) by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(R::spec_schema().denotes(items[i]));
                R::lemma_schema_exact(v[i]);
            };
        }
        if Self::spec_carried(v) {
            assert forall|i: int| 0 <= i < items.len() implies R::spec_schema().denotes(
                #[trigger] items[i],
            ) by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(R::spec_carried(v[i]));
                R::lemma_schema_exact(v[i]);
            };
        }
    }
}

impl<T: SchemaEqValue> SchemaRule<Vec<T>> for Distinct {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Collection {
            len: (0int, usize::MAX as int),
            element: None,
            sorted: false,
            unique: true,
        }
    }

    fn schema() -> (s: Schema) {
        Schema::collection(LenBound::unbounded(), None, false, true)
    }

    proof fn lemma_schema_exact(v: Seq<T::M>) {
        let items = match Vec::<T>::to_schema_val(v) {
            SpecSchemaValue::Collection(s) => s,
            _ => Seq::empty(),
        };
        assert(items.len() == v.len());
        if <Self as SchemaRule<Vec<T>>>::spec_schema().denotes(Vec::<T>::to_schema_val(v)) {
            assert forall|i: int, j: int| 0 <= i < j < v.len() implies #[trigger] v[i]
                != #[trigger] v[j] by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(items[j] == T::to_schema_val(v[j]));
                assert(items[i] != items[j]);
                T::lemma_schema_val_eq_exact(v[i], v[j]);
            };
        }
        if <Self as SpecRule<Vec<T>>>::spec_carried(v) {
            assert forall|i: int, j: int| 0 <= i < j < items.len() implies #[trigger] items[i]
                != #[trigger] items[j] by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(items[j] == T::to_schema_val(v[j]));
                assert(v[i] != v[j]);
                T::lemma_schema_val_eq_exact(v[i], v[j]);
            };
        }
    }
}

impl<T: SchemaEqValue> SchemaRule<Vec<T>> for UniqueByKey<IdentityKey> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Collection {
            len: (0int, usize::MAX as int),
            element: None,
            sorted: false,
            unique: true,
        }
    }

    fn schema() -> (s: Schema) {
        Schema::collection(LenBound::unbounded(), None, false, true)
    }

    proof fn lemma_schema_exact(v: Seq<T::M>) {
        let items = match Vec::<T>::to_schema_val(v) {
            SpecSchemaValue::Collection(s) => s,
            _ => Seq::empty(),
        };
        assert(items.len() == v.len());
        if <Self as SchemaRule<Vec<T>>>::spec_schema().denotes(Vec::<T>::to_schema_val(v)) {
            assert forall|i: int, j: int| 0 <= i < j < v.len() implies #[trigger] v[i]
                != #[trigger] v[j] by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(items[j] == T::to_schema_val(v[j]));
                assert(items[i] != items[j]);
                T::lemma_schema_val_eq_exact(v[i], v[j]);
            };
        }
        if <Self as SpecRule<Vec<T>>>::spec_carried(v) {
            assert forall|i: int, j: int| 0 <= i < j < items.len() implies #[trigger] items[i]
                != #[trigger] items[j] by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(items[j] == T::to_schema_val(v[j]));
                assert(v[i] != v[j]);
                T::lemma_schema_val_eq_exact(v[i], v[j]);
            };
        }
    }
}

impl<T: SchemaOrdValue> SchemaRule<Vec<T>> for Sorted<IdentityKey> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Collection {
            len: (0int, usize::MAX as int),
            element: None,
            sorted: true,
            unique: false,
        }
    }

    fn schema() -> (s: Schema) {
        Schema::collection(LenBound::unbounded(), None, true, false)
    }

    proof fn lemma_schema_exact(v: Seq<T::M>) {
        let items = match Vec::<T>::to_schema_val(v) {
            SpecSchemaValue::Collection(s) => s,
            _ => Seq::empty(),
        };
        assert(items.len() == v.len());
        if <Self as SchemaRule<Vec<T>>>::spec_schema().denotes(Vec::<T>::to_schema_val(v)) {
            assert forall|i: int| 1 <= i < v.len() implies !T::spec_lt(
                #[trigger] v[i],
                v[i - 1],
            ) by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(items[i - 1] == T::to_schema_val(v[i - 1]));
                assert(!spec_schema_val_lt(items[i], items[i - 1]));
                T::lemma_schema_val_lt_exact(v[i], v[i - 1]);
            };
        }
        if <Self as SpecRule<Vec<T>>>::spec_carried(v) {
            assert forall|i: int| 1 <= i < items.len() implies !spec_schema_val_lt(
                #[trigger] items[i],
                items[i - 1],
            ) by {
                assert(items[i] == T::to_schema_val(v[i]));
                assert(items[i - 1] == T::to_schema_val(v[i - 1]));
                assert(!T::spec_lt(v[i], v[i - 1]));
                T::lemma_schema_val_lt_exact(v[i], v[i - 1]);
            };
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 8. Composition Operators (`And`, `Or`, `All`, `Any`, `LiftErr`, `AndLift`,
//    `AllLift`, `MapErr`)
// ═════════════════════════════════════════════════════════════════════════════
impl<
    T: SchemaValue + 'static,
    A: SchemaRule<T> + PipelineCompatible<T, B>,
    B: SchemaRule<T, Error = <A as SpecRule<T>>::Error>,
> SchemaRule<T> for And<A, B> {
    open spec fn spec_schema() -> SpecSchema {
        spec_schema_intersect(A::spec_schema(), B::spec_schema())
    }

    fn schema() -> (s: Schema) {
        Schema::intersect(A::schema(), B::schema())
    }

    proof fn lemma_schema_exact(v: T::M) {
        A::lemma_schema_exact(v);
        B::lemma_schema_exact(v);
        lemma_spec_schema_intersect_denotes(
            A::spec_schema(),
            B::spec_schema(),
            T::to_schema_val(v),
        );
    }
}

impl<
    T: SchemaValue + VerifiedClone + 'static,
    A: SchemaRule<T> + OrCompatible<T, B>,
    B: SchemaRule<T, Error = <A as SpecRule<T>>::Error>,
> SchemaRule<T> for Or<A, B> {
    open spec fn spec_schema() -> SpecSchema {
        spec_schema_union(seq![A::spec_schema(), B::spec_schema()])
    }

    fn schema() -> (s: Schema) {
        Schema::union_pair(A::schema(), B::schema())
    }

    proof fn lemma_schema_exact(v: T::M) {
        A::lemma_schema_exact(v);
        B::lemma_schema_exact(v);
        lemma_union_pair_denotes(A::spec_schema(), B::spec_schema(), T::to_schema_val(v));
    }
}

impl<T: SchemaValue + 'static, R: SchemaRule<T>, M: VerifiedErrorMapper<T, R>> SchemaRule<
    T,
> for MapErr<R, M> {
    open spec fn spec_schema() -> SpecSchema {
        R::spec_schema()
    }

    fn schema() -> (s: Schema) {
        R::schema()
    }

    proof fn lemma_schema_exact(v: T::M) {
        R::lemma_schema_exact(v);
    }
}

impl<T: SchemaValue + 'static, E: Model, R: SchemaRule<T>, L: ErrorLift<R::Error, E>> SchemaRule<
    T,
> for LiftErr<R, L, E> {
    open spec fn spec_schema() -> SpecSchema {
        R::spec_schema()
    }

    fn schema() -> (s: Schema) {
        R::schema()
    }

    proof fn lemma_schema_exact(v: T::M) {
        R::lemma_schema_exact(v);
    }
}

impl<
    T: SchemaValue + 'static,
    E: Model,
    A: SchemaRule<T> + PipelineCompatible<T, B>,
    LA: ErrorLift<A::Error, E>,
    B: SchemaRule<T>,
    LB: ErrorLift<B::Error, E>,
> SchemaRule<T> for AndLift<A, LA, B, LB, E> {
    open spec fn spec_schema() -> SpecSchema {
        spec_schema_intersect(A::spec_schema(), B::spec_schema())
    }

    fn schema() -> (s: Schema) {
        Schema::intersect(A::schema(), B::schema())
    }

    proof fn lemma_schema_exact(v: T::M) {
        A::lemma_schema_exact(v);
        B::lemma_schema_exact(v);
        lemma_spec_schema_intersect_denotes(
            A::spec_schema(),
            B::spec_schema(),
            T::to_schema_val(v),
        );
    }
}

// Base arity 2 for `All`, `Any`, and `AllLift`
impl<
    T: SchemaValue + 'static,
    R1: SchemaRule<T> + PipelineCompatible<T, R2>,
    R2: SchemaRule<T, Error = <R1 as SpecRule<T>>::Error>,
> SchemaRule<T> for All<(R1, R2)> {
    open spec fn spec_schema() -> SpecSchema {
        spec_schema_intersect(R1::spec_schema(), R2::spec_schema())
    }

    fn schema() -> (s: Schema) {
        Schema::intersect(R1::schema(), R2::schema())
    }

    proof fn lemma_schema_exact(v: T::M) {
        R1::lemma_schema_exact(v);
        R2::lemma_schema_exact(v);
        lemma_spec_schema_intersect_denotes(
            R1::spec_schema(),
            R2::spec_schema(),
            T::to_schema_val(v),
        );
    }
}

impl<
    T: SchemaValue + VerifiedClone + 'static,
    R1: SchemaRule<T> + OrCompatible<T, R2>,
    R2: SchemaRule<T, Error = <R1 as SpecRule<T>>::Error>,
> SchemaRule<T> for Any<(R1, R2)> {
    open spec fn spec_schema() -> SpecSchema {
        spec_schema_union(seq![R1::spec_schema(), R2::spec_schema()])
    }

    fn schema() -> (s: Schema) {
        Schema::union_pair(R1::schema(), R2::schema())
    }

    proof fn lemma_schema_exact(v: T::M) {
        R1::lemma_schema_exact(v);
        R2::lemma_schema_exact(v);
        lemma_union_pair_denotes(R1::spec_schema(), R2::spec_schema(), T::to_schema_val(v));
    }
}

impl<
    T: SchemaValue + 'static,
    E: Model,
    R1: SchemaRule<T> + PipelineCompatible<T, R2>,
    L1: ErrorLift<R1::Error, E>,
    R2: SchemaRule<T>,
    L2: ErrorLift<R2::Error, E>,
> SchemaRule<T> for AllLift<((R1, L1), (R2, L2)), E> {
    open spec fn spec_schema() -> SpecSchema {
        spec_schema_intersect(R1::spec_schema(), R2::spec_schema())
    }

    fn schema() -> (s: Schema) {
        Schema::intersect(R1::schema(), R2::schema())
    }

    proof fn lemma_schema_exact(v: T::M) {
        R1::lemma_schema_exact(v);
        R2::lemma_schema_exact(v);
        lemma_spec_schema_intersect_denotes(
            R1::spec_schema(),
            R2::spec_schema(),
            T::to_schema_val(v),
        );
    }
}

} // verus!
// ─── Macro-generated integer capability impls ────────────────────────────────
macro_rules! impl_int_schema_capabilities {
    ($($ty:ty),+ $(,)?) => {
        verus! {
        $(
            impl IntSchemaValue for $ty {
                proof fn lemma_int_schema_val(_v: int) {}
            }

            impl SchemaEqValue for $ty {
                proof fn lemma_schema_val_eq_exact(_a: int, _b: int) {}
            }

            impl SchemaOrdValue for $ty {
                proof fn lemma_schema_val_lt_exact(_a: int, _b: int) {}
            }
        )+
        }
    };
}

impl_int_schema_capabilities!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, usize);

// ─── Inductive n-ary `SchemaRule` impls (`All`, `Any`, `AllLift`, 3..=8) ─────
macro_rules! impl_all_schema_step {
    (
        prev: ($First:ident $(, $P:ident)*);
        last: $Last:ident;
        base: ($B1:ident, $B2:ident);
        compat: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            T: SchemaValue + 'static,
            $First: SchemaRule<T>,
            $($P: SchemaRule<T>,)*
            $Last: SchemaRule<T>,
        > SchemaRule<T> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = <$First as SpecRule<T>>::Error>,)+
        {
            open spec fn spec_schema() -> SpecSchema {
                spec_schema_intersect(
                    All::<($First, $($P,)*)>::spec_schema(),
                    $Last::spec_schema(),
                )
            }

            fn schema() -> (s: Schema) {
                Schema::intersect(
                    <All<($First, $($P,)*)> as SchemaRule<T>>::schema(),
                    $Last::schema(),
                )
            }

            proof fn lemma_schema_exact(v: T::M) {
                <All<($First, $($P,)*)> as SchemaRule<T>>::lemma_schema_exact(v);
                $Last::lemma_schema_exact(v);
                lemma_spec_schema_intersect_denotes(
                    All::<($First, $($P,)*)>::spec_schema(),
                    $Last::spec_schema(),
                    T::to_schema_val(v),
                );
            }
        }
        }
    };
}

impl_all_schema_step!(
    prev: (R1, R2);
    last: R3;
    base: (R1, R2);
    compat: [(All<(R1, R2)>, R3)];
);
impl_all_schema_step!(
    prev: (R1, R2, R3);
    last: R4;
    base: (R1, R2);
    compat: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];
);
impl_all_schema_step!(
    prev: (R1, R2, R3, R4);
    last: R5;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
    ];
);
impl_all_schema_step!(
    prev: (R1, R2, R3, R4, R5);
    last: R6;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
    ];
);
impl_all_schema_step!(
    prev: (R1, R2, R3, R4, R5, R6);
    last: R7;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
        (All<(R1, R2, R3, R4, R5, R6)>, R7),
    ];
);
impl_all_schema_step!(
    prev: (R1, R2, R3, R4, R5, R6, R7);
    last: R8;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
        (All<(R1, R2, R3, R4, R5, R6)>, R7),
        (All<(R1, R2, R3, R4, R5, R6, R7)>, R8),
    ];
);

macro_rules! impl_any_schema_step {
    (
        head: $Head:ident;
        tail: ($($Tail:ident),+);
        prefixes: [($HeadPre:ident, $HeadRest:ty) $(, ($Pre:ident, $RestTy:ty))* $(,)?];
        last: $Last:ident;
    ) => {
        verus! {
        impl<
            T: SchemaValue + VerifiedClone + 'static,
            $HeadPre: SchemaRule<T> + OrCompatible<T, $HeadRest>,
            $($Pre: SchemaRule<T> + OrCompatible<T, $RestTy>,)*
            $Last: SchemaRule<T>,
        > SchemaRule<T> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,
        {
            open spec fn spec_schema() -> SpecSchema {
                spec_schema_union(seq![$Head::spec_schema(), Any::<($($Tail,)+)>::spec_schema()])
            }

            fn schema() -> (s: Schema) {
                Schema::union_pair(
                    $Head::schema(),
                    <Any<($($Tail,)+)> as SchemaRule<T>>::schema(),
                )
            }

            proof fn lemma_schema_exact(v: T::M) {
                $Head::lemma_schema_exact(v);
                <Any<($($Tail,)+)> as SchemaRule<T>>::lemma_schema_exact(v);
                lemma_union_pair_denotes(
                    $Head::spec_schema(),
                    Any::<($($Tail,)+)>::spec_schema(),
                    T::to_schema_val(v),
                );
            }
        }
        }
    };
}

impl_any_schema_step!(
    head: R1;
    tail: (R2, R3);
    prefixes: [(R1, Any<(R2, R3)>), (R2, R3)];
    last: R3;
);
impl_any_schema_step!(
    head: R1;
    tail: (R2, R3, R4);
    prefixes: [(R1, Any<(R2, R3, R4)>), (R2, Any<(R3, R4)>), (R3, R4)];
    last: R4;
);
impl_any_schema_step!(
    head: R1;
    tail: (R2, R3, R4, R5);
    prefixes: [
        (R1, Any<(R2, R3, R4, R5)>),
        (R2, Any<(R3, R4, R5)>),
        (R3, Any<(R4, R5)>),
        (R4, R5),
    ];
    last: R5;
);
impl_any_schema_step!(
    head: R1;
    tail: (R2, R3, R4, R5, R6);
    prefixes: [
        (R1, Any<(R2, R3, R4, R5, R6)>),
        (R2, Any<(R3, R4, R5, R6)>),
        (R3, Any<(R4, R5, R6)>),
        (R4, Any<(R5, R6)>),
        (R5, R6),
    ];
    last: R6;
);
impl_any_schema_step!(
    head: R1;
    tail: (R2, R3, R4, R5, R6, R7);
    prefixes: [
        (R1, Any<(R2, R3, R4, R5, R6, R7)>),
        (R2, Any<(R3, R4, R5, R6, R7)>),
        (R3, Any<(R4, R5, R6, R7)>),
        (R4, Any<(R5, R6, R7)>),
        (R5, Any<(R6, R7)>),
        (R6, R7),
    ];
    last: R7;
);
impl_any_schema_step!(
    head: R1;
    tail: (R2, R3, R4, R5, R6, R7, R8);
    prefixes: [
        (R1, Any<(R2, R3, R4, R5, R6, R7, R8)>),
        (R2, Any<(R3, R4, R5, R6, R7, R8)>),
        (R3, Any<(R4, R5, R6, R7, R8)>),
        (R4, Any<(R5, R6, R7, R8)>),
        (R5, Any<(R6, R7, R8)>),
        (R6, Any<(R7, R8)>),
        (R7, R8),
    ];
    last: R8;
);

macro_rules! impl_all_lift_schema_step {
    (
        prev: (($First:ident, $FirstLift:ident) $(, ($P:ident, $PL:ident))*);
        last: ($Last:ident, $LastLift:ident);
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            T: SchemaValue + 'static,
            E: Model,
            $First: SchemaRule<T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($P: SchemaRule<T>, $PL: ErrorLift<$P::Error, E>,)*
            $Last: SchemaRule<T>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > SchemaRule<T> for AllLift<(($First, $FirstLift), $(($P, $PL),)* ($Last, $LastLift)), E>
        where
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            open spec fn spec_schema() -> SpecSchema {
                spec_schema_intersect(
                    AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_schema(),
                    $Last::spec_schema(),
                )
            }

            fn schema() -> (s: Schema) {
                Schema::intersect(
                    <AllLift<(($First, $FirstLift), $(($P, $PL),)*), E> as SchemaRule<T>>::schema(),
                    $Last::schema(),
                )
            }

            proof fn lemma_schema_exact(v: T::M) {
                <AllLift<(($First, $FirstLift), $(($P, $PL),)*), E> as SchemaRule<T>>::lemma_schema_exact(v);
                $Last::lemma_schema_exact(v);
                lemma_spec_schema_intersect_denotes(
                    AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_schema(),
                    $Last::spec_schema(),
                    T::to_schema_val(v),
                );
            }
        }
        }
    };
}

impl_all_lift_schema_step!(
    prev: ((R1, L1), (R2, L2));
    last: (R3, L3);
    base: (R1, R2);
    steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3)];
);
impl_all_lift_schema_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3));
    last: (R4, L4);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
    ];
);
impl_all_lift_schema_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4));
    last: (R5, L5);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
    ];
);
impl_all_lift_schema_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5));
    last: (R6, L6);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
    ];
);
impl_all_lift_schema_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6));
    last: (R7, L7);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7),
    ];
);
impl_all_lift_schema_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7));
    last: (R8, L8);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)), E>, R8),
    ];
);

// ═════════════════════════════════════════════════════════════════════════════
// 9. Canonicalising String Transformers (`Trim`, `AsciiLowercase`,
//    `AsciiUppercase`)
// ═════════════════════════════════════════════════════════════════════════════
macro_rules! impl_transformer_schema {
    (
        rule: $RuleTy:path;
        preserves: $Preserves:ident;
        morphism: $Morphism:ident;
        carriers: [$($Carrier:ty),+ $(,)?];
    ) => {
        $(
            verus! {
            impl<R: $Preserves<$Carrier> + SchemaRule<$Carrier>> SchemaRule<$Carrier> for $RuleTy<R> {
                open spec fn spec_schema() -> SpecSchema {
                    spec_canonicalized(Morphism::$Morphism, R::spec_schema())
                }

                fn schema() -> (s: Schema) {
                    Schema::canonicalized(Morphism::$Morphism, R::schema())
                }

                proof fn lemma_schema_exact(v: Seq<char>) {
                    lemma_spec_canonicalized_denotes(
                        Morphism::$Morphism,
                        R::spec_schema(),
                        SpecSchemaValue::Str(v),
                    );
                    R::lemma_schema_exact(v);
                }
            }
            }
            )+
    };
}

impl_transformer_schema!(
    rule: Trim;
    preserves: PreservesTrimmed;
    morphism: Trim;
    carriers: [String, &'static str, Box<str>, Cow<'static, str>];
);
impl_transformer_schema!(
    rule: transform::AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    morphism: AsciiLowercase;
    carriers: [String, Box<str>, Cow<'static, str>];
);
impl_transformer_schema!(
    rule: transform::AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    morphism: AsciiUppercase;
    carriers: [String, Box<str>, Cow<'static, str>];
);

// ═════════════════════════════════════════════════════════════════════════════
// 10. Formal Proof Witnesses & Unit Tests
// ═════════════════════════════════════════════════════════════════════════════
#[cfg(verus_only)]
verus! {

const WITNESS_I128_MIN: i128 = i128::MIN;

const WITNESS_I128_MAX: i128 = i128::MAX;

/// Proof witness: `SchemaRule::lemma_schema_exact` holds end-to-end for all
/// numeric bounds, `Positive`/`Negative`/`NonZero`, `Not` at `i128` extremes,
/// and flat canonical `Xor`.
proof fn witness_numeric_schema_rules_exact(v_i32: int, v_i128: int)
    requires
        i32::spec_in_domain(v_i32),
        i128::spec_in_domain(v_i128),
{
    <AtLeast<0> as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <AtMost<100> as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <Within<1, 10> as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <crate::primitive::numeric::Positive as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <crate::primitive::numeric::Negative as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <EqualTo<42> as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <crate::primitive::numeric::NonZero as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <Not<EqualTo<WITNESS_I128_MIN>> as SchemaRule<i128>>::lemma_schema_exact(v_i128);
    <Not<AtLeast<WITNESS_I128_MIN>> as SchemaRule<i128>>::lemma_schema_exact(v_i128);
    <Not<AtMost<WITNESS_I128_MAX>> as SchemaRule<i128>>::lemma_schema_exact(v_i128);
    <Xor<Within<0, 10>, Within<5, 15>> as SchemaRule<i32>>::lemma_schema_exact(v_i32);
    <Xor<Within<0, 10>, Within<0, 10>> as SchemaRule<i32>>::lemma_schema_exact(v_i32);
}

/// Proof witness: `SchemaRule::lemma_schema_exact` holds end-to-end for
/// `DurationAtLeast`, `DurationAtMost`, `DurationInRange`, and their `And`
/// composition.
proof fn witness_duration_schema_rules_exact(ns: int)
    requires
        Duration::spec_in_domain(ns),
{
    <DurationAtLeast<1_000> as SchemaRule<Duration>>::lemma_schema_exact(ns);
    <DurationAtMost<5_000> as SchemaRule<Duration>>::lemma_schema_exact(ns);
    <DurationInRange<1_000, 5_000> as SchemaRule<Duration>>::lemma_schema_exact(ns);
    <And<DurationAtLeast<1_000>, DurationAtMost<5_000>> as SchemaRule<
        Duration,
    >>::lemma_schema_exact(ns);
}

/// Proof witness: `SchemaChar` and string grammar rules (`LenChars`, `LenBytes`,
/// `NonEmpty`, `EachChar`, `FirstChar`, `BoundedLine`, `BoundedText`, empty
/// difference `CharExcept<AsciiDigit, AsciiDigit>`, and optional `hex` rules)
/// discharge exactness in Verus.
proof fn witness_string_and_char_schema_rules_exact<const CODE: u32>(s: Seq<char>, c: char)
    requires
        String::spec_in_domain(s),
{
    Ascii::lemma_char_set_exact(c);
    IdentStart::lemma_char_set_exact(c);
    IdentChar::lemma_char_set_exact(c);
    IdentDashChar::lemma_char_set_exact(c);
    NonControl::lemma_char_set_exact(c);
    PrintableLine::lemma_char_set_exact(c);
    PrintableMultiline::lemma_char_set_exact(c);
    CharLiteral::<CODE>::lemma_char_set_exact(c);
    CharEither::<AsciiDigit, CharLiteral<CODE>>::lemma_char_set_exact(c);
    CharExcept::<AsciiAlphanumeric, AsciiDigit>::lemma_char_set_exact(c);
    CharExcept::<AsciiDigit, AsciiDigit>::lemma_char_set_exact(c);

    <LenChars<1, 16> as SchemaRule<String>>::lemma_schema_exact(s);
    <LenBytes<1, 32> as SchemaRule<String>>::lemma_schema_exact(s);
    <NonEmpty as SchemaRule<String>>::lemma_schema_exact(s);
    <EachChar<IdentChar> as SchemaRule<String>>::lemma_schema_exact(s);
    <EachChar<CharExcept<AsciiDigit, AsciiDigit>> as SchemaRule<String>>::lemma_schema_exact(s);
    <FirstChar<IdentStart> as SchemaRule<String>>::lemma_schema_exact(s);
    <FirstChar<CharExcept<AsciiDigit, AsciiDigit>> as SchemaRule<String>>::lemma_schema_exact(s);
    <crate::primitive::string::BoundedLine<80> as SchemaRule<String>>::lemma_schema_exact(s);
    <crate::primitive::string::BoundedText<4096> as SchemaRule<String>>::lemma_schema_exact(s);
    <LenBytes<0, 0> as SchemaRule<String>>::lemma_schema_exact(s);
    <LenChars<0, 0> as SchemaRule<String>>::lemma_schema_exact(s);
    assert(<LenBytes<0, 0> as SchemaRule<String>>::spec_schema() == <LenChars<0, 0> as SchemaRule<
        String,
    >>::spec_schema());
}

#[cfg(feature = "hex")]
proof fn witness_hex_schema_rules_exact(s: Seq<char>, c: char)
    requires
        String::spec_in_domain(s),
{
    HexChar::lemma_char_set_exact(c);
    HexLowerChar::lemma_char_set_exact(c);
    <HexFixedLower<64> as SchemaRule<String>>::lemma_schema_exact(s);
    <HexFixedAny<32> as SchemaRule<String>>::lemma_schema_exact(s);
    <crate::primitive::string::HexFixedNormalized<64> as SchemaRule<String>>::lemma_schema_exact(s);
}

/// Proof witness: collection rules (`LenItems`, `NonEmptyVec`, `AllItems`,
/// `Distinct`, `UniqueByKey<IdentityKey>`, `Sorted<IdentityKey>`, nested
/// collections, and refined element carriers) discharge exactness in Verus.
proof fn witness_collection_schema_rules_exact(
    xs: Seq<int>,
    nested: Seq<Seq<int>>,
    refined_xs: Seq<int>,
)
    requires
        Vec::<i32>::spec_in_domain(xs),
        Vec::<Vec<i32>>::spec_in_domain(nested),
        Vec::<Refined<i32, AtLeast<0>>>::spec_in_domain(refined_xs),
{
    <LenItems<0, 0> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <LenItems<0, 1> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <And<LenItems<0, 1>, Distinct> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <And<LenItems<0, 1>, Sorted<IdentityKey>> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    assert(<And<LenItems<0, 1>, Distinct> as SchemaRule<Vec<i32>>>::spec_schema() == <LenItems<
        0,
        1,
    > as SchemaRule<Vec<i32>>>::spec_schema());
    assert(<And<LenItems<0, 1>, Sorted<IdentityKey>> as SchemaRule<Vec<i32>>>::spec_schema()
        == <LenItems<0, 1> as SchemaRule<Vec<i32>>>::spec_schema());
    <LenItems<1, 10> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <crate::primitive::collection::NonEmptyVec<16> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <AllItems<Within<0, 100>> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <AllItems<And<EqualTo<0>, EqualTo<1>>> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <Distinct as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <UniqueByKey<IdentityKey> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <Sorted<IdentityKey> as SchemaRule<Vec<i32>>>::lemma_schema_exact(xs);
    <AllItems<AllItems<AtLeast<0>>> as SchemaRule<Vec<Vec<i32>>>>::lemma_schema_exact(nested);
    <Distinct as SchemaRule<Vec<Refined<i32, AtLeast<0>>>>>::lemma_schema_exact(refined_xs);
    <Sorted<IdentityKey> as SchemaRule<Vec<Refined<i32, AtLeast<0>>>>>::lemma_schema_exact(
        refined_xs,
    );
}

/// Proof witness: compositions (`And`, `Or`, `All` 2..=8, `Any` 2..=8,
/// `LiftErr`, `AndLift`, `AllLift` 2..=8) and canonicalising transformers
/// (`Trim`, `AsciiLowercase`, `AsciiUppercase`) discharge exactness in Verus.
proof fn witness_compositions_and_transformers_exact(v: int, s: Seq<char>)
    requires
        i32::spec_in_domain(v),
        String::spec_in_domain(s),
{
    use crate::composition::IdLift;
    <And<AtLeast<0>, AtMost<10>> as SchemaRule<i32>>::lemma_schema_exact(v);
    <Or<Within<0, 5>, Within<10, 15>> as SchemaRule<i32>>::lemma_schema_exact(v);
    <LiftErr<AtLeast<0>, IdLift, NumericError> as SchemaRule<i32>>::lemma_schema_exact(v);
    <AndLift<AtLeast<0>, IdLift, AtMost<10>, IdLift, NumericError> as SchemaRule<
        i32,
    >>::lemma_schema_exact(v);
    <All<
        (
            AtLeast<0>,
            AtLeast<1>,
            AtLeast<2>,
            AtLeast<3>,
            AtMost<100>,
            AtMost<50>,
            AtMost<20>,
            AtMost<10>,
        ),
    > as SchemaRule<i32>>::lemma_schema_exact(v);
    <Any<
        (
            EqualTo<1>,
            EqualTo<2>,
            EqualTo<3>,
            EqualTo<4>,
            EqualTo<5>,
            EqualTo<6>,
            EqualTo<7>,
            EqualTo<8>,
        ),
    > as SchemaRule<i32>>::lemma_schema_exact(v);
    <AllLift<
        (
            (AtLeast<0>, IdLift),
            (AtLeast<1>, IdLift),
            (AtLeast<2>, IdLift),
            (AtLeast<3>, IdLift),
            (AtMost<100>, IdLift),
            (AtMost<50>, IdLift),
            (AtMost<20>, IdLift),
            (AtMost<10>, IdLift),
        ),
        NumericError,
    > as SchemaRule<i32>>::lemma_schema_exact(v);
    <Trim<NonEmpty> as SchemaRule<String>>::lemma_schema_exact(s);
    <Trim<Trim<NonEmpty>> as SchemaRule<String>>::lemma_schema_exact(s);
    assert(<Trim<Trim<NonEmpty>> as SchemaRule<String>>::spec_schema() == <Trim<
        NonEmpty,
    > as SchemaRule<String>>::spec_schema());
    <Trim<And<LenChars<1, 2>, LenChars<5, 6>>> as SchemaRule<String>>::lemma_schema_exact(s);
    <transform::AsciiLowercase<EachChar<AsciiLowercaseChar>> as SchemaRule<
        String,
    >>::lemma_schema_exact(s);
    <transform::AsciiLowercase<And<LenChars<1, 2>, LenChars<5, 6>>> as SchemaRule<
        String,
    >>::lemma_schema_exact(s);
    <transform::AsciiUppercase<EachChar<AsciiUppercaseChar>> as SchemaRule<
        String,
    >>::lemma_schema_exact(s);
    <transform::AsciiUppercase<And<LenChars<1, 2>, LenChars<5, 6>>> as SchemaRule<
        String,
    >>::lemma_schema_exact(s);
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;
    use crate::admitted_set;
    use crate::algebra::schema::IntScalarKind;
    use crate::composition::IdLift;
    use crate::kernel::laws::Rejected;
    use crate::kernel::traits::{Check, Filter, Rule};
    use crate::primitive::collection::{
        AndCollection, AnyOf, CollectionLenLift, ItemPredicate, KeyFn, NonEmptyVec, NoneOf,
    };
    use crate::primitive::index::IndexBelow;
    use crate::primitive::map::{AllKeys, AllMap, AllValues, LenEntries};
    use crate::primitive::net::{HostPort, NonLoopback, NonMulticast, NonUnspecified};
    use crate::primitive::numeric::{Negative, NonZero, NotEqualTo, Positive};
    use crate::primitive::path::{NormalRelativePath, RelativePath};
    use crate::primitive::string::{BoundedLine, BoundedText};
    use alloc::collections::BTreeMap;
    use alloc::string::ToString as _;
    use core::cmp::Ordering;
    use core::net::{IpAddr, SocketAddr};

    type EmptyChar = CharExcept<AsciiDigit, AsciiDigit>;

    struct TestErrMapper;

    #[derive(Debug, PartialEq, Eq)]
    struct MappedNumErr;

    impl Model for MappedNumErr {
        type M = Self;
    }

    impl VerifiedErrorMapper<i32, AtLeast<0>> for TestErrMapper {
        type Error = MappedNumErr;

        fn map_error(_rejected: Rejected<i32, AtLeast<0>>) -> MappedNumErr {
            MappedNumErr
        }
    }

    struct EvenCheck;

    impl Check<i32> for EvenCheck {
        type Error = MappedNumErr;

        fn check(value: &i32) -> Result<(), MappedNumErr> {
            if (*value & 1) == 0 {
                Ok(())
            } else {
                Err(MappedNumErr)
            }
        }
    }

    struct HandWrittenEven;

    impl SpecRule<i32> for HandWrittenEven {
        type Error = MappedNumErr;
    }

    impl Rule<i32> for HandWrittenEven {
        fn refine(raw: i32) -> Result<i32, MappedNumErr> {
            if (raw & 1) == 0 {
                Ok(raw)
            } else {
                Err(MappedNumErr)
            }
        }
    }

    struct CustomModKey;

    impl KeyFn<i32> for CustomModKey {
        type Key = i32;

        fn keys_eq(a: &i32, b: &i32) -> bool {
            a.rem_euclid(10) == b.rem_euclid(10)
        }

        fn keys_cmp(a: &i32, b: &i32) -> Ordering {
            a.rem_euclid(10).cmp(&b.rem_euclid(10))
        }
    }

    struct IsZeroPred;

    impl ItemPredicate<i32> for IsZeroPred {
        fn matches(item: &i32) -> bool {
            *item == 0
        }
    }

    fn assert_charset_matches_fn(cs: Option<&CharSet>, pred: fn(char) -> bool) {
        let mut samples = Vec::new();
        for ch in '\0'..='\x7f' {
            samples.push(ch);
        }
        samples.extend([
            '\u{0080}',
            '\u{009F}',
            '\u{00A0}',
            '\u{00FF}',
            '\u{03B1}',
            '\u{D7FF}',
            '\u{E000}',
            '\u{10FFFF}',
        ]);
        for ch in samples {
            let in_cs = cs.is_some_and(|set| set.contains(ch));
            assert_eq!(in_cs, pred(ch));
        }
    }

    fn assert_schema_char_matches_predicate<P: SchemaChar>() {
        let cs = P::char_set();
        assert_charset_matches_fn(cs.as_ref(), P::test);
    }

    #[test]
    fn numeric_bounds_and_intervals_match_exact_schemas() {
        assert_eq!(
            <AtLeast<10> as SchemaInterval<i32>>::interval_bounds(),
            (Some(10), None)
        );
        assert_eq!(
            <AtMost<20> as SchemaInterval<i32>>::interval_bounds(),
            (None, Some(20))
        );
        assert_eq!(
            <Within<1, 100> as SchemaInterval<i32>>::interval_bounds(),
            (Some(1), Some(100))
        );
        assert_eq!(
            <GreaterThan<0> as SchemaInterval<i32>>::interval_bounds(),
            (Some(1), None)
        );
        assert_eq!(
            <LessThan<0> as SchemaInterval<i32>>::interval_bounds(),
            (None, Some(-1))
        );
        assert_eq!(
            <EqualTo<42> as SchemaInterval<i32>>::interval_bounds(),
            (Some(42), Some(42))
        );

        assert_eq!(
            <AtLeast<10> as SchemaRule<i8>>::schema().to_string(),
            "int in 10.."
        );
        assert_eq!(
            <AtMost<20> as SchemaRule<i16>>::schema().to_string(),
            "int in ..=20"
        );
        assert_eq!(
            <Within<1, 100> as SchemaRule<i32>>::schema().to_string(),
            "int in 1..=100"
        );
        assert_eq!(
            <Positive as SchemaRule<i64>>::schema().to_string(),
            "int in 1.."
        );
        assert_eq!(
            <Negative as SchemaRule<isize>>::schema().to_string(),
            "int in ..=-1"
        );
        assert_eq!(
            <EqualTo<42> as SchemaRule<u8>>::schema().to_string(),
            "int in 42..=42"
        );
        assert_eq!(
            <Within<0, 255> as SchemaRule<u16>>::schema().to_string(),
            "int in 0..=255"
        );
        assert_eq!(
            <AtLeast<1> as SchemaRule<u32>>::schema().to_string(),
            "int in 1.."
        );
        assert_eq!(
            <AtMost<10> as SchemaRule<u64>>::schema().to_string(),
            "int in ..=10"
        );
        assert_eq!(
            <Within<1, 8> as SchemaRule<usize>>::schema().to_string(),
            "int in 1..=8"
        );
        assert_eq!(
            <Within<1, 8> as SchemaRule<NonZeroUsize>>::schema().to_string(),
            "int in 1..=8"
        );
        assert_eq!(
            <AtLeast<{ i128::MIN }> as SchemaRule<i128>>::schema().to_string(),
            alloc::format!("int in {}..", i128::MIN)
        );
    }

    #[test]
    fn numeric_not_and_xor_handle_complements_and_i128_extremes() {
        assert_eq!(
            <Not<AtLeast<10>> as SchemaRule<i32>>::schema().to_string(),
            "int in ..=9"
        );
        assert_eq!(
            <Not<AtMost<10>> as SchemaRule<i32>>::schema().to_string(),
            "int in 11.."
        );
        assert_eq!(
            <Not<Within<1, 10>> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in ..=0\n  int in 11.."
        );
        assert_eq!(
            <NonZero as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in ..=-1\n  int in 1.."
        );
        assert_eq!(
            <NotEqualTo<42> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in ..=41\n  int in 43.."
        );
        assert_eq!(
            <Not<AtLeast<{ i128::MIN }>> as SchemaRule<i128>>::schema(),
            Schema::empty()
        );
        assert_eq!(
            <Not<AtMost<{ i128::MAX }>> as SchemaRule<i128>>::schema(),
            Schema::empty()
        );
        assert_eq!(
            <Not<EqualTo<{ i128::MIN }>> as SchemaRule<i128>>::schema().to_string(),
            alloc::format!("int in {}..", i128::MIN.checked_add(1).expect("min + 1"))
        );
        assert_eq!(
            <Not<EqualTo<{ i128::MAX }>> as SchemaRule<i128>>::schema().to_string(),
            alloc::format!("int in ..={}", i128::MAX.checked_sub(1).expect("max - 1"))
        );

        assert_eq!(
            <Xor<Within<0, 10>, Within<5, 15>> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in 0..=4\n  int in 11..=15"
        );
        assert_eq!(
            <Xor<Within<0, 5>, Within<10, 15>> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in 0..=5\n  int in 10..=15"
        );
        assert_eq!(
            <Xor<Within<0, 10>, Within<0, 10>> as SchemaRule<i32>>::schema(),
            Schema::empty()
        );
        assert_eq!(
            <Xor<AtLeast<0>, AtLeast<10>> as SchemaRule<i32>>::schema().to_string(),
            "int in 0..=9"
        );

        // Sanity-check runtime refine parity on boundary samples.
        for x in -2..=17 {
            let expected = (0..=4).contains(&x) || (11..=15).contains(&x);
            assert_eq!(
                <Xor<Within<0, 10>, Within<5, 15>> as Rule<i32>>::refine(x).is_ok(),
                expected
            );
        }
    }

    #[test]
    fn duration_bounds_and_fusion() {
        let lo = <DurationAtLeast<1_000> as SchemaRule<Duration>>::schema();
        let hi = <DurationAtMost<5_000> as SchemaRule<Duration>>::schema();
        let range = <DurationInRange<1_000, 5_000> as SchemaRule<Duration>>::schema();
        let fused =
            <And<DurationAtLeast<1_000>, DurationAtMost<5_000>> as SchemaRule<Duration>>::schema();
        let empty =
            <And<DurationAtLeast<10_000>, DurationAtMost<5_000>> as SchemaRule<Duration>>::schema();

        assert_eq!(fused, range);
        assert_eq!(empty, Schema::empty());
        assert_eq!(
            lo,
            Schema::try_interval(IntScalarKind::Duration, Some(1_000), None).expect("valid")
        );
        assert_eq!(
            hi,
            Schema::try_interval(IntScalarKind::Duration, None, Some(5_000)).expect("valid")
        );
        assert_eq!(
            range,
            Schema::try_interval(IntScalarKind::Duration, Some(1_000), Some(5_000)).expect("valid")
        );
    }

    #[test]
    fn all_char_predicates_match_schema_char() {
        assert_schema_char_matches_predicate::<Ascii>();
        assert_schema_char_matches_predicate::<AsciiGraphic>();
        assert_schema_char_matches_predicate::<AsciiAlphabetic>();
        assert_schema_char_matches_predicate::<AsciiAlphanumeric>();
        assert_schema_char_matches_predicate::<AsciiUppercaseChar>();
        assert_schema_char_matches_predicate::<AsciiLowercaseChar>();
        assert_schema_char_matches_predicate::<AsciiDigit>();
        assert_schema_char_matches_predicate::<IdentChar>();
        assert_schema_char_matches_predicate::<IdentStart>();
        assert_schema_char_matches_predicate::<IdentDashChar>();
        assert_schema_char_matches_predicate::<NonControl>();
        assert_schema_char_matches_predicate::<PrintableLine>();
        assert_schema_char_matches_predicate::<PrintableMultiline>();
        assert_schema_char_matches_predicate::<crate::char_literal!('_')>();
        assert_schema_char_matches_predicate::<crate::char_literal!('\0')>();
        assert_schema_char_matches_predicate::<crate::char_literal!('\u{10FFFF}')>();
        assert_schema_char_matches_predicate::<CharLiteral<0x2D>>();

        // All 4 arms of `CharEither`.
        assert_schema_char_matches_predicate::<CharEither<AsciiDigit, crate::char_literal!('_')>>();
        assert_schema_char_matches_predicate::<CharEither<AsciiDigit, EmptyChar>>();
        assert_schema_char_matches_predicate::<CharEither<EmptyChar, AsciiDigit>>();
        assert_schema_char_matches_predicate::<CharEither<EmptyChar, EmptyChar>>();
        assert!(CharEither::<EmptyChar, EmptyChar>::char_set().is_none());

        // All arms of `CharExcept` (non-empty diff, empty diff, minus empty, empty minus).
        assert_schema_char_matches_predicate::<CharExcept<AsciiAlphanumeric, AsciiDigit>>();
        assert_schema_char_matches_predicate::<EmptyChar>();
        assert!(EmptyChar::char_set().is_none());
        assert_schema_char_matches_predicate::<CharExcept<AsciiDigit, EmptyChar>>();
        assert_schema_char_matches_predicate::<CharExcept<EmptyChar, AsciiDigit>>();
        assert!(CharExcept::<EmptyChar, AsciiDigit>::char_set().is_none());

        #[cfg(feature = "hex")]
        {
            assert_schema_char_matches_predicate::<HexChar>();
            assert_schema_char_matches_predicate::<HexLowerChar>();
        }
    }

    #[test]
    fn string_grammar_rules_and_carriers() {
        type IdentRule = And<LenChars<1, 32>, And<FirstChar<IdentStart>, EachChar<IdentChar>>>;

        let lc_string = <LenChars<1, 16> as SchemaRule<String>>::schema();
        let lc_str = <LenChars<1, 16> as SchemaRule<&'static str>>::schema();
        let lc_box = <LenChars<1, 16> as SchemaRule<Box<str>>>::schema();
        let lc_cow = <LenChars<1, 16> as SchemaRule<Cow<'static, str>>>::schema();
        assert_eq!(lc_string, lc_str);
        assert_eq!(lc_string, lc_box);
        assert_eq!(lc_string, lc_cow);

        let lb = <LenBytes<1, 32> as SchemaRule<String>>::schema();
        assert_eq!(
            lb,
            Schema::string(
                LenBound::try_new(1, 32).expect("valid"),
                LenUnit::Bytes,
                CharSet::full(),
                None
            )
        );

        let ne = <NonEmpty as SchemaRule<String>>::schema();
        assert_eq!(
            ne,
            Schema::string(
                LenBound::try_new(1, usize::MAX).expect("valid"),
                LenUnit::Chars,
                CharSet::full(),
                None
            )
        );

        let ident = <IdentRule as SchemaRule<String>>::schema();
        assert_eq!(
            ident,
            Schema::string(
                LenBound::try_new(1, 32).expect("valid"),
                LenUnit::Chars,
                IdentChar::char_set().expect("non-empty"),
                IdentStart::char_set()
            )
        );

        let line = <BoundedLine<80> as SchemaRule<String>>::schema();
        assert_eq!(
            line,
            Schema::string(
                LenBound::try_new(1, 80).expect("valid"),
                LenUnit::Chars,
                PrintableLine::char_set().expect("non-empty"),
                None
            )
        );
        let text = <BoundedText<4096> as SchemaRule<String>>::schema();
        assert_eq!(
            text,
            Schema::string(
                LenBound::try_new(1, 4096).expect("valid"),
                LenUnit::Chars,
                PrintableMultiline::char_set().expect("non-empty"),
                None
            )
        );
    }

    #[test]
    fn string_empty_charset_and_hex_rules() {
        let each_empty = <EachChar<EmptyChar> as SchemaRule<String>>::schema();
        let first_empty = <FirstChar<EmptyChar> as SchemaRule<String>>::schema();
        let expected_empty_str =
            Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None);
        assert_eq!(each_empty, expected_empty_str);
        assert_eq!(first_empty, expected_empty_str);
        assert_eq!(
            <And<NonEmpty, EachChar<EmptyChar>> as SchemaRule<String>>::schema(),
            Schema::empty()
        );
        assert_eq!(
            <And<NonEmpty, FirstChar<EmptyChar>> as SchemaRule<String>>::schema(),
            Schema::empty()
        );

        #[cfg(feature = "hex")]
        {
            let h_lower = <HexFixedLower<64> as SchemaRule<String>>::schema();
            let h_any = <HexFixedAny<32> as SchemaRule<String>>::schema();
            let h_norm =
                <crate::primitive::string::HexFixedNormalized<64> as SchemaRule<String>>::schema();
            assert_eq!(
                h_lower,
                Schema::string(
                    LenBound::exact(64),
                    LenUnit::Bytes,
                    HexLowerChar::char_set().expect("non-empty"),
                    None
                )
            );
            assert_eq!(
                h_any,
                Schema::string(
                    LenBound::exact(32),
                    LenUnit::Bytes,
                    HexChar::char_set().expect("non-empty"),
                    None
                )
            );
            assert_eq!(
                h_norm,
                Schema::canonicalized(
                    Morphism::AsciiLowercase,
                    <HexFixedAny<64> as SchemaRule<String>>::schema()
                )
            );
        }
    }

    #[test]
    fn collection_rules_and_fusion() {
        type SortedUniqueNonEmpty =
            AndCollection<NonEmptyVec<16>, And<Sorted<IdentityKey>, Distinct>>;
        type FullCollection = AndLift<
            LenItems<1, 16>,
            CollectionLenLift,
            AllItems<Within<0, 10>>,
            IdLift,
            crate::primitive::collection::CollectionError<NumericError>,
        >;

        let len_s = <LenItems<1, 10> as SchemaRule<Vec<i32>>>::schema();
        let ne_s = <NonEmptyVec<16> as SchemaRule<Vec<i32>>>::schema();
        let all_s = <AllItems<Within<0, 100>> as SchemaRule<Vec<i32>>>::schema();
        let dist_s = <Distinct as SchemaRule<Vec<i32>>>::schema();
        let uniq_s = <UniqueByKey<IdentityKey> as SchemaRule<Vec<i32>>>::schema();
        let sort_s = <Sorted<IdentityKey> as SchemaRule<Vec<i32>>>::schema();

        assert_eq!(dist_s, uniq_s);
        assert_eq!(
            len_s,
            Schema::collection(LenBound::try_new(1, 10).expect("valid"), None, false, false)
        );
        assert_eq!(
            ne_s,
            Schema::collection(LenBound::try_new(1, 16).expect("valid"), None, false, false)
        );
        assert_eq!(
            all_s,
            Schema::collection(
                LenBound::unbounded(),
                Some(<Within<0, 100> as SchemaRule<i32>>::schema()),
                false,
                false
            )
        );
        assert_eq!(
            sort_s,
            Schema::collection(LenBound::unbounded(), None, true, false)
        );

        let fused = <SortedUniqueNonEmpty as SchemaRule<Vec<i32>>>::schema();
        assert_eq!(
            fused,
            Schema::collection(LenBound::try_new(1, 16).expect("valid"), None, true, true)
        );

        let full = <FullCollection as SchemaRule<Vec<i32>>>::schema();
        assert_eq!(
            full,
            Schema::collection(
                LenBound::try_new(1, 16).expect("valid"),
                Some(<Within<0, 10> as SchemaRule<i32>>::schema()),
                false,
                false
            )
        );

        let nested = <AllItems<AllItems<Within<0, 10>>> as SchemaRule<Vec<Vec<i32>>>>::schema();
        assert_eq!(
            nested,
            Schema::collection(
                LenBound::unbounded(),
                Some(Schema::collection(
                    LenBound::unbounded(),
                    Some(<Within<0, 10> as SchemaRule<i32>>::schema()),
                    false,
                    false
                )),
                false,
                false
            )
        );
        let refined_sorted =
            <Sorted<IdentityKey> as SchemaRule<Vec<Refined<i32, AtLeast<0>>>>>::schema();
        assert_eq!(
            refined_sorted,
            Schema::collection(LenBound::unbounded(), None, true, false)
        );
    }

    #[test]
    fn collection_and_canonicalized_empty_collapse_and_associativity() {
        use crate::algebra::schema::SchemaView;

        let empty_coll = Schema::collection(LenBound::exact(0), None, false, false);
        let len_1_5 = <LenItems<1, 5> as SchemaRule<Vec<i32>>>::schema();
        let all_eq0 = <AllItems<EqualTo<0>> as SchemaRule<Vec<i32>>>::schema();
        let all_eq1 = <AllItems<EqualTo<1>> as SchemaRule<Vec<i32>>>::schema();
        let all_empty = <AllItems<And<EqualTo<0>, EqualTo<1>>> as SchemaRule<Vec<i32>>>::schema();

        assert_eq!(all_empty, empty_coll);
        assert_eq!(
            all_empty.view(),
            SchemaView::Collection {
                len: LenBound::exact(0),
                element: None,
                sorted: false,
                unique: false,
            }
        );

        let right_assoc = Schema::intersect(len_1_5.clone(), all_empty);
        let left_assoc = Schema::intersect(Schema::intersect(len_1_5, all_eq0), all_eq1);
        assert_eq!(right_assoc, Schema::empty());
        assert!(right_assoc.is_empty());
        assert_eq!(left_assoc, Schema::empty());
        assert!(left_assoc.is_empty());
        assert_eq!(right_assoc, left_assoc);

        assert_eq!(
            Schema::collection(
                LenBound::exact(0),
                Some(<Within<1, 5> as SchemaRule<i32>>::schema()),
                true,
                true,
            ),
            empty_coll
        );

        let trim_empty =
            <Trim<And<LenChars<1, 2>, LenChars<5, 6>>> as SchemaRule<String>>::schema();
        assert_eq!(trim_empty, Schema::empty());
        assert!(trim_empty.is_empty());
        assert_eq!(
            <transform::AsciiLowercase<And<LenChars<1, 2>, LenChars<5, 6>>> as SchemaRule<
                String,
            >>::schema(),
            Schema::empty()
        );
        assert_eq!(
            <transform::AsciiUppercase<And<LenChars<1, 2>, LenChars<5, 6>>> as SchemaRule<
                String,
            >>::schema(),
            Schema::empty()
        );
    }

    #[test]
    fn binary_and_all_compositions_cover_all_arities() {
        assert_eq!(
            <And<AtLeast<0>, AtMost<10>> as SchemaRule<i32>>::schema().to_string(),
            "int in 0..=10"
        );
        assert_eq!(
            <Or<Within<0, 5>, Within<10, 15>> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in 0..=5\n  int in 10..=15"
        );
        assert_eq!(
            <LiftErr<AtLeast<0>, IdLift, NumericError> as SchemaRule<i32>>::schema().to_string(),
            "int in 0.."
        );
        assert_eq!(
            <AndLift<AtLeast<0>, IdLift, AtMost<10>, IdLift, NumericError> as SchemaRule<i32>>::schema()
                .to_string(),
            "int in 0..=10"
        );
        assert_eq!(
            <MapErr<AtLeast<0>, TestErrMapper> as SchemaRule<i32>>::schema().to_string(),
            "int in 0.."
        );

        assert_eq!(
            <All<(AtLeast<0>, AtMost<10>)> as SchemaRule<i32>>::schema().to_string(),
            "int in 0..=10"
        );
        assert_eq!(
            <All<(AtLeast<0>, AtLeast<1>, AtMost<10>)> as SchemaRule<i32>>::schema().to_string(),
            "int in 1..=10"
        );
        assert_eq!(
            <All<(AtLeast<0>, AtLeast<1>, AtLeast<2>, AtMost<10>)> as SchemaRule<i32>>::schema()
                .to_string(),
            "int in 2..=10"
        );
        assert_eq!(
            <All<(AtLeast<0>, AtLeast<1>, AtLeast<2>, AtLeast<3>, AtMost<10>)> as SchemaRule<
                i32,
            >>::schema()
            .to_string(),
            "int in 3..=10"
        );
        assert_eq!(
            <All<(
                AtLeast<0>,
                AtLeast<1>,
                AtLeast<2>,
                AtLeast<3>,
                AtLeast<4>,
                AtMost<10>
            )> as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 4..=10"
        );
        assert_eq!(
            <All<(
                AtLeast<0>,
                AtLeast<1>,
                AtLeast<2>,
                AtLeast<3>,
                AtLeast<4>,
                AtLeast<5>,
                AtMost<10>
            )> as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 5..=10"
        );
        assert_eq!(
            <All<(
                AtLeast<0>,
                AtLeast<1>,
                AtLeast<2>,
                AtLeast<3>,
                AtLeast<4>,
                AtLeast<5>,
                AtLeast<6>,
                AtMost<10>
            )> as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 6..=10"
        );
    }

    #[test]
    fn any_compositions_cover_all_arities() {
        assert_eq!(
            <Any<(EqualTo<1>, EqualTo<3>)> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3"
        );
        assert_eq!(
            <Any<(EqualTo<1>, EqualTo<3>, EqualTo<5>)> as SchemaRule<i32>>::schema().to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3\n  int in 5..=5"
        );
        assert_eq!(
            <Any<(EqualTo<1>, EqualTo<3>, EqualTo<5>, EqualTo<7>)> as SchemaRule<i32>>::schema()
                .to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3\n  int in 5..=5\n  int in 7..=7"
        );
        assert_eq!(
            <Any<(EqualTo<1>, EqualTo<3>, EqualTo<5>, EqualTo<7>, EqualTo<9>)> as SchemaRule<
                i32,
            >>::schema()
            .to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3\n  int in 5..=5\n  int in 7..=7\n  int in 9..=9"
        );
        assert_eq!(
            <Any<(
                EqualTo<1>,
                EqualTo<3>,
                EqualTo<5>,
                EqualTo<7>,
                EqualTo<9>,
                EqualTo<11>
            )> as SchemaRule<i32>>::schema()
            .to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3\n  int in 5..=5\n  int in 7..=7\n  int in 9..=9\n  int in 11..=11"
        );
        assert_eq!(
            <Any<(
                EqualTo<1>,
                EqualTo<3>,
                EqualTo<5>,
                EqualTo<7>,
                EqualTo<9>,
                EqualTo<11>,
                EqualTo<13>
            )> as SchemaRule<i32>>::schema()
            .to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3\n  int in 5..=5\n  int in 7..=7\n  int in 9..=9\n  int in 11..=11\n  int in 13..=13"
        );
        assert_eq!(
            <Any<(
                EqualTo<1>,
                EqualTo<3>,
                EqualTo<5>,
                EqualTo<7>,
                EqualTo<9>,
                EqualTo<11>,
                EqualTo<13>,
                EqualTo<15>
            )> as SchemaRule<i32>>::schema()
            .to_string(),
            "any of\n  int in 1..=1\n  int in 3..=3\n  int in 5..=5\n  int in 7..=7\n  int in 9..=9\n  int in 11..=11\n  int in 13..=13\n  int in 15..=15"
        );
    }

    #[test]
    fn all_lift_compositions_cover_all_arities() {
        assert_eq!(
            <AllLift<((AtLeast<0>, IdLift), (AtMost<10>, IdLift)), NumericError> as SchemaRule<
                i32,
            >>::schema()
            .to_string(),
            "int in 0..=10"
        );
        assert_eq!(
            <AllLift<
                (
                    (AtLeast<0>, IdLift),
                    (AtLeast<1>, IdLift),
                    (AtMost<10>, IdLift)
                ),
                NumericError,
            > as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 1..=10"
        );
        assert_eq!(
            <AllLift<
                (
                    (AtLeast<0>, IdLift),
                    (AtLeast<1>, IdLift),
                    (AtLeast<2>, IdLift),
                    (AtMost<10>, IdLift)
                ),
                NumericError,
            > as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 2..=10"
        );
        assert_eq!(
            <AllLift<
                (
                    (AtLeast<0>, IdLift),
                    (AtLeast<1>, IdLift),
                    (AtLeast<2>, IdLift),
                    (AtLeast<3>, IdLift),
                    (AtMost<10>, IdLift)
                ),
                NumericError,
            > as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 3..=10"
        );
        assert_eq!(
            <AllLift<
                (
                    (AtLeast<0>, IdLift),
                    (AtLeast<1>, IdLift),
                    (AtLeast<2>, IdLift),
                    (AtLeast<3>, IdLift),
                    (AtLeast<4>, IdLift),
                    (AtMost<10>, IdLift)
                ),
                NumericError,
            > as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 4..=10"
        );
        assert_eq!(
            <AllLift<
                (
                    (AtLeast<0>, IdLift),
                    (AtLeast<1>, IdLift),
                    (AtLeast<2>, IdLift),
                    (AtLeast<3>, IdLift),
                    (AtLeast<4>, IdLift),
                    (AtLeast<5>, IdLift),
                    (AtMost<10>, IdLift)
                ),
                NumericError,
            > as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 5..=10"
        );
        assert_eq!(
            <AllLift<
                (
                    (AtLeast<0>, IdLift),
                    (AtLeast<1>, IdLift),
                    (AtLeast<2>, IdLift),
                    (AtLeast<3>, IdLift),
                    (AtLeast<4>, IdLift),
                    (AtLeast<5>, IdLift),
                    (AtLeast<6>, IdLift),
                    (AtMost<10>, IdLift)
                ),
                NumericError,
            > as SchemaRule<i32>>::schema()
            .to_string(),
            "int in 6..=10"
        );
    }

    #[test]
    fn canonicalising_transformers_cover_all_carriers() {
        let t_string = <Trim<NonEmpty> as SchemaRule<String>>::schema();
        let t_str = <Trim<NonEmpty> as SchemaRule<&'static str>>::schema();
        let t_box = <Trim<NonEmpty> as SchemaRule<Box<str>>>::schema();
        let t_cow = <Trim<NonEmpty> as SchemaRule<Cow<'static, str>>>::schema();
        assert_eq!(t_string, t_str);
        assert_eq!(t_string, t_box);
        assert_eq!(t_string, t_cow);
        assert_eq!(
            t_string,
            Schema::canonicalized(Morphism::Trim, <NonEmpty as SchemaRule<String>>::schema())
        );

        let lo_string = <transform::AsciiLowercase<EachChar<AsciiLowercaseChar>> as SchemaRule<
            String,
        >>::schema();
        let lo_box = <transform::AsciiLowercase<EachChar<AsciiLowercaseChar>> as SchemaRule<
            Box<str>,
        >>::schema();
        let lo_cow = <transform::AsciiLowercase<EachChar<AsciiLowercaseChar>> as SchemaRule<
            Cow<'static, str>,
        >>::schema();
        assert_eq!(lo_string, lo_box);
        assert_eq!(lo_string, lo_cow);
        assert_eq!(
            lo_string,
            Schema::canonicalized(
                Morphism::AsciiLowercase,
                <EachChar<AsciiLowercaseChar> as SchemaRule<String>>::schema()
            )
        );

        let hi_string = <transform::AsciiUppercase<EachChar<AsciiUppercaseChar>> as SchemaRule<
            String,
        >>::schema();
        let hi_box = <transform::AsciiUppercase<EachChar<AsciiUppercaseChar>> as SchemaRule<
            Box<str>,
        >>::schema();
        let hi_cow = <transform::AsciiUppercase<EachChar<AsciiUppercaseChar>> as SchemaRule<
            Cow<'static, str>,
        >>::schema();
        assert_eq!(hi_string, hi_box);
        assert_eq!(hi_string, hi_cow);
        assert_eq!(
            hi_string,
            Schema::canonicalized(
                Morphism::AsciiUppercase,
                <EachChar<AsciiUppercaseChar> as SchemaRule<String>>::schema()
            )
        );
    }

    #[test]
    fn schema_rules_full_canonicalization_n04_and_n05() {
        // N-05: same-morphism nested `Canonicalized` collapses idempotently.
        assert_eq!(
            <Trim<Trim<NonEmpty>> as SchemaRule<String>>::schema(),
            <Trim<NonEmpty> as SchemaRule<String>>::schema()
        );
        assert_eq!(
            <transform::AsciiLowercase<transform::AsciiLowercase<NonEmpty>> as SchemaRule<
                String,
            >>::schema(),
            <transform::AsciiLowercase<NonEmpty> as SchemaRule<String>>::schema()
        );
        assert_eq!(
            <transform::AsciiUppercase<transform::AsciiUppercase<NonEmpty>> as SchemaRule<
                String,
            >>::schema(),
            <transform::AsciiUppercase<NonEmpty> as SchemaRule<String>>::schema()
        );
        // Cross-morphism nesting does NOT collapse.
        assert_ne!(
            <Trim<transform::AsciiLowercase<NonEmpty>> as SchemaRule<String>>::schema(),
            <transform::AsciiLowercase<NonEmpty> as SchemaRule<String>>::schema()
        );

        // N-05: non-string inner schemas inside `Canonicalized` collapse to `Empty`.
        assert_eq!(
            Schema::canonicalized(Morphism::Trim, <Within<0, 10> as SchemaRule<i32>>::schema()),
            Schema::empty()
        );
        assert_eq!(
            Schema::canonicalized(
                Morphism::Trim,
                <LenItems<1, 3> as SchemaRule<Vec<i32>>>::schema()
            ),
            Schema::empty()
        );

        // N-05: `hi <= 1` collections strip vacuous `sorted`/`unique`.
        assert_eq!(
            <And<LenItems<0, 1>, Distinct> as SchemaRule<Vec<i32>>>::schema(),
            <LenItems<0, 1> as SchemaRule<Vec<i32>>>::schema()
        );
        assert_eq!(
            <And<LenItems<0, 1>, Sorted<IdentityKey>> as SchemaRule<Vec<i32>>>::schema(),
            <LenItems<0, 1> as SchemaRule<Vec<i32>>>::schema()
        );

        // N-05: cross-domain rule intersections collapse to `Empty`.
        assert_eq!(
            Schema::intersect(
                <Within<0, 10> as SchemaRule<i32>>::schema(),
                <NonEmpty as SchemaRule<String>>::schema(),
            ),
            Schema::empty()
        );
        assert_eq!(
            Schema::intersect(
                <Within<0, 10> as SchemaRule<i32>>::schema(),
                <LenItems<1, 3> as SchemaRule<Vec<i32>>>::schema(),
            ),
            Schema::empty()
        );

        // N-04: zero-max string rules collapse to canonical `{""}` regardless of unit/alphabet.
        assert_eq!(
            <LenBytes<0, 0> as SchemaRule<String>>::schema(),
            <LenChars<0, 0> as SchemaRule<String>>::schema()
        );
        #[cfg(feature = "hex")]
        {
            assert_eq!(
                <HexFixedLower<0> as SchemaRule<String>>::schema(),
                <LenChars<0, 0> as SchemaRule<String>>::schema()
            );
            assert_eq!(
                <HexFixedAny<0> as SchemaRule<String>>::schema(),
                <LenChars<0, 0> as SchemaRule<String>>::schema()
            );
        }
    }

    #[test]
    fn admitted_set_renders_structural_rules() {
        assert_eq!(admitted_set!(i32, Within<1, 100>), "int in 1..=100");
        assert_eq!(admitted_set!(i32, Positive), "int in 1..");
        assert_eq!(admitted_set!(i32, Negative), "int in ..=-1");
        assert_eq!(
            admitted_set!(i32, NonZero),
            "any of\n  int in ..=-1\n  int in 1.."
        );
        assert_eq!(
            admitted_set!(i32, NotEqualTo<7>),
            "any of\n  int in ..=6\n  int in 8.."
        );
        assert_eq!(
            admitted_set!(i32, Xor<Within<0, 10>, Within<5, 15>>),
            "any of\n  int in 0..=4\n  int in 11..=15"
        );
        assert_eq!(
            admitted_set!(Duration, DurationInRange<100, 200>),
            <DurationInRange<100, 200> as SchemaRule<Duration>>::schema().to_string()
        );
        assert_eq!(
            admitted_set!(String, BoundedLine<80>),
            <BoundedLine<80> as SchemaRule<String>>::schema().to_string()
        );
        assert_eq!(
            admitted_set!(Vec<i32>, NonEmptyVec<16>),
            <NonEmptyVec<16> as SchemaRule<Vec<i32>>>::schema().to_string()
        );
        assert_eq!(
            admitted_set!(String, Trim<NonEmpty>),
            <Trim<NonEmpty> as SchemaRule<String>>::schema().to_string()
        );
    }

    #[test]
    fn admitted_set_falls_back_for_absent_and_opaque_families() {
        const OPAQUE: &str = "opaque (hand-written refine)";

        assert_eq!(admitted_set!(usize, IndexBelow<10>), OPAQUE);
        assert_eq!(admitted_set!(IpAddr, NonLoopback), OPAQUE);
        assert_eq!(admitted_set!(IpAddr, NonUnspecified), OPAQUE);
        assert_eq!(admitted_set!(IpAddr, NonMulticast), OPAQUE);
        assert_eq!(admitted_set!(SocketAddr, HostPort<NonLoopback>), OPAQUE);
        assert_eq!(admitted_set!(String, RelativePath), OPAQUE);
        assert_eq!(admitted_set!(Vec<i32>, NoneOf<IsZeroPred>), OPAQUE);
        assert_eq!(admitted_set!(Vec<i32>, AnyOf<IsZeroPred>), OPAQUE);
        assert_eq!(admitted_set!(Vec<i32>, UniqueByKey<CustomModKey>), OPAQUE);
        assert_eq!(admitted_set!(Vec<i32>, Sorted<CustomModKey>), OPAQUE);
        assert_eq!(
            admitted_set!(BTreeMap<String, i32>, LenEntries<1, 10>),
            OPAQUE
        );
        assert_eq!(
            admitted_set!(BTreeMap<String, i32>, AllKeys<NonEmpty>),
            OPAQUE
        );
        assert_eq!(
            admitted_set!(BTreeMap<String, i32>, AllValues<Positive>),
            OPAQUE
        );
        assert_eq!(
            admitted_set!(BTreeMap<String, i32>, AllMap<(AllKeys<NonEmpty>, AllValues<Positive>)>),
            OPAQUE
        );
        assert_eq!(admitted_set!(i32, Filter<EvenCheck>), OPAQUE);
        assert_eq!(admitted_set!(i32, HandWrittenEven), OPAQUE);

        assert_eq!(<HandWrittenEven as Rule<i32>>::refine(2), Ok(2));
        assert_eq!(<HandWrittenEven as Rule<i32>>::refine(3), Err(MappedNumErr));
        assert_eq!(EvenCheck::check(&2), Ok(()));
        assert_eq!(EvenCheck::check(&3), Err(MappedNumErr));
        assert!(CustomModKey::keys_eq(&12, &2));
        assert_eq!(CustomModKey::keys_cmp(&11, &22), Ordering::Less);
        assert!(IsZeroPred::matches(&0));
        assert_eq!(
            <MapErr<AtLeast<0>, TestErrMapper> as Rule<i32>>::refine(-1),
            Err(MappedNumErr)
        );
    }

    #[test]
    fn admitted_set_falls_back_for_normal_relative_path() {
        assert_eq!(
            admitted_set!(String, NormalRelativePath),
            "opaque (hand-written refine)"
        );
    }
}
