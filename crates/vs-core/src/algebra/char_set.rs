//! Layer 2 self-hosted surrogate-aware canonical character set `CharSet`
//! (`ARC-L2-01`, `ARC-STRAT-01`, `VS-SELF-01`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! `CharSet` is self-hosted over Layer 0 [`Refined`] and Layer 1 collection
//! rules:
//!
//! - carrier: `Refined<Vec<CharRange>, CanonicalCharRanges>` where
//!   `CanonicalCharRanges` is an [`AndLift`] combining Layer 2
//!   [`StrictlySeparatedRanges`] with Layer 1 `LenItems<1, 556_032>`
//!   ([`MAX_CHAR_SET_RANGES`], the exact pigeonhole bound on strictly
//!   separated ranges across all `1_112_064` Unicode scalars);
//! - element invariant: every element is a verified Layer 2 [`CharRange`]
//!   (`lo <= hi`), so inverted ranges are unrepresentable;
//! - canonical separation: adjacent ranges satisfy
//!   `spec_strictly_separated(r[i].hi, r[i + 1].lo)` via [`char_succ`], which
//!   simultaneously merges `U+D7FF`/`U+E000` across the UTF-16 surrogate gap
//!   and rejects any range following `char::MAX` (`U+10FFFF`);
//! - non-emptiness: empty character sets are unrepresentable (`I_repr = ∅`),
//!   so `intersection`, `difference`, `complement`, and `from_ranges` return
//!   `Option<CharSet>` (`None` when the resulting set is empty);
//! - canonical uniqueness (`lemma_canonical_unique`): two `CharSet`s have
//!   identical character membership if and only if their range sequences are
//!   structurally identical, making `union`, `intersection`, `difference`,
//!   `complement`, and `from_ranges` exact and confluent.
use crate::algebra::char_range::{CharRange, char_pred, char_succ};
#[cfg(verus_only)]
use crate::algebra::char_range::{
    lemma_char_pred_exact, lemma_char_succ_exact, lemma_char_succ_pred_inverse, spec_char_pred,
    spec_char_succ,
};
use crate::composition::{AndLift, ErrorLift};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, unwrap_proved_some};
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::primitive::collection::{CollectionError, LenItems};
#[cfg(verus_only)]
use crate::primitive::collection::{SpecCollectionError, spec_seq_lt_at};
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::char_is_scalar;

verus! {

/// Exact sharp upper bound on the number of strictly separated non-empty
/// [`CharRange`]s that can exist in the Unicode scalar universe
/// (`(0xD800 + (0x11_0000 - 0xE000)) / 2 == 1_112_064 / 2 == 556_032`).
pub const MAX_CHAR_SET_RANGES: usize = 556_032;

// ═════════════════════════════════════════════════════════════════════════════
// 1. Strict Surrogate-Gap-Aware Separation & Canonical Range Predicates
// ═════════════════════════════════════════════════════════════════════════════
/// Contiguous ordinal index of a Unicode scalar in `0..=1_112_063`
/// (`0x0000..=0xD7FF` maps to `0..=0xD7FF`; `0xE000..=0x10FFFF` shifts down by
/// the `0x800` surrogate gap).
pub open spec fn spec_scalar_ordinal(c: char) -> int {
    let code = c as u32 as int;
    if code <= 0xD7FF {
        code
    } else {
        code - 0x800
    }
}

/// Proves range bounds and monotonicity of `spec_scalar_ordinal`, and that
/// `spec_char_succ` increments `spec_scalar_ordinal` by exactly `1`.
proof fn lemma_scalar_ordinal_props(c: char)
    ensures
        0 <= spec_scalar_ordinal(c) <= 1_112_063,
        match spec_char_succ(c) {
            Some(s) => spec_scalar_ordinal(s) == spec_scalar_ordinal(c) + 1,
            None => spec_scalar_ordinal(c) == 1_112_063,
        },
{
    char_is_scalar(c);
    lemma_char_succ_exact(c);
    if c == '\u{D7FF}' {
        assert(spec_char_succ(c) == Some('\u{E000}'));
        assert(spec_scalar_ordinal('\u{D7FF}') == 0xD7FF);
        assert(spec_scalar_ordinal('\u{E000}') == 0xD800);
    } else if c == '\u{10FFFF}' {
        assert(spec_char_succ(c).is_none());
        assert(spec_scalar_ordinal('\u{10FFFF}') == 1_112_063);
    } else {
        let s = spec_char_succ(c).unwrap();
        char_is_scalar(s);
        let code = c as u32;
        assert((s as u32) == (code + 1) as u32);
    }
}

/// Proves strict monotonicity of `spec_scalar_ordinal` with respect to `<`.
proof fn lemma_scalar_ordinal_mono(a: char, b: char)
    ensures
        a <= b ==> spec_scalar_ordinal(a) <= spec_scalar_ordinal(b),
        a < b ==> spec_scalar_ordinal(a) < spec_scalar_ordinal(b),
{
    char_is_scalar(a);
    char_is_scalar(b);
}

/// Two ordered inclusive ranges ending at `hi1` and starting at `lo2` are
/// strictly separated iff `spec_char_succ(hi1)` is `Some(s)` with `s < lo2`.
///
/// This simultaneously enforces:
/// - sorting and disjointness (`hi1 < s < lo2`),
/// - surrogate-gap merging (`hi1 == '\u{D7FF}'`, `lo2 == '\u{E000}'` -> `false`),
/// - `char::MAX` boundary rejection (`spec_char_succ('\u{10FFFF}') == None` -> `false`).
pub open spec fn spec_strictly_separated(hi1: char, lo2: char) -> bool {
    match spec_char_succ(hi1) {
        Some(s) => s < lo2,
        None => false,
    }
}

/// All adjacent pairs in `rs` are strictly separated across the Unicode scalar
/// universe.
pub open spec fn spec_strictly_separated_ranges(rs: Seq<(char, char)>) -> bool {
    forall|i: int|
        0 <= i < rs.len() - 1 ==> spec_strictly_separated((#[trigger] rs[i]).1, rs[i + 1].0)
}

/// Canonical `CharSet` invariant: non-empty, every range valid (`lo <= hi`),
/// and every adjacent pair strictly separated across the Unicode scalar
/// universe (`VS-SELF-01`, `ARC-L2-01`).
pub open spec fn spec_canonical_ranges(rs: Seq<(char, char)>) -> bool {
    rs.len() >= 1 && (forall|i: int| 0 <= i < rs.len() ==> CharRange::spec_admits(#[trigger] rs[i]))
        && spec_strictly_separated_ranges(rs)
}

/// Exact scalar membership denotation of a sequence of inclusive ranges.
pub open spec fn spec_ranges_contains(rs: Seq<(char, char)>, c: char) -> bool {
    exists|i: int| 0 <= i < rs.len() && CharRange::spec_contains(#[trigger] rs[i], c)
}

/// Elementwise model projection of a `Seq<CharRange>`.
pub open spec fn spec_range_slice_model(s: Seq<CharRange>) -> Seq<(char, char)> {
    Seq::new(s.len(), |i: int| s[i].model())
}

/// Deterministic specification of the first adjacent index `>= from` violating
/// `spec_strictly_separated` (or `rs.len()` if all adjacent pairs from `from`
/// onward are strictly separated).
pub open spec fn spec_first_unseparated(rs: Seq<(char, char)>, from: int) -> int
    decreases rs.len() - from,
{
    if from < 1 || from >= rs.len() {
        rs.len() as int
    } else if !spec_strictly_separated(rs[from - 1].1, rs[from].0) {
        from
    } else {
        spec_first_unseparated(rs, from + 1)
    }
}

/// Test whether two ordered endpoints `hi1` and `lo2` are strictly separated.
///
/// Accounts for the `U+D7FF`/`U+E000` UTF-16 surrogate gap and rejects any
/// range following `char::MAX` (`U+10FFFF`).
#[inline]
#[must_use]
pub const fn is_strictly_separated(hi1: char, lo2: char) -> (separated: bool)
    ensures
        separated <==> spec_strictly_separated(hi1, lo2),
{
    match char_succ(hi1) {
        Some(s) => s < lo2,
        None => false,
    }
}

/// Inductive lower bound: in any strictly separated sequence of valid ranges,
/// the `i`-th range's upper endpoint has scalar ordinal at least `2 * i`.
proof fn lemma_strictly_separated_ordinal_lb(rs: Seq<(char, char)>, i: int)
    requires
        forall|k: int| 0 <= k < rs.len() ==> CharRange::spec_admits(#[trigger] rs[k]),
        spec_strictly_separated_ranges(rs),
        0 <= i < rs.len(),
    ensures
        spec_scalar_ordinal(rs[i].1) >= 2 * i,
    decreases i,
{
    if i == 0 {
        lemma_scalar_ordinal_props(rs[0].1);
    } else {
        lemma_strictly_separated_ordinal_lb(rs, i - 1);
        assert(spec_strictly_separated(rs[i - 1].1, rs[i].0));
        lemma_scalar_ordinal_props(rs[i - 1].1);
        let s = spec_char_succ(rs[i - 1].1).unwrap();
        lemma_scalar_ordinal_mono(s, rs[i].0);
        lemma_scalar_ordinal_mono(rs[i].0, rs[i].1);
    }
}

/// Pigeonhole cardinality bound: any strictly separated sequence of valid
/// Unicode scalar ranges has at most `MAX_CHAR_SET_RANGES` (`556_032`) ranges.
pub proof fn lemma_strictly_separated_len_bound(rs: Seq<(char, char)>)
    requires
        forall|k: int| 0 <= k < rs.len() ==> CharRange::spec_admits(#[trigger] rs[k]),
        spec_strictly_separated_ranges(rs),
    ensures
        rs.len() <= MAX_CHAR_SET_RANGES as int,
{
    if rs.len() > 0 {
        let last = rs.len() - 1;
        lemma_strictly_separated_ordinal_lb(rs, last);
        lemma_scalar_ordinal_props(rs[last].1);
    }
}

/// Proof helper: witness `spec_ranges_contains` from a known range index `i`.
proof fn lemma_ranges_contains_at(rs: Seq<(char, char)>, i: int, c: char)
    requires
        0 <= i < rs.len(),
        CharRange::spec_contains(rs[i], c),
    ensures
        spec_ranges_contains(rs, c),
{
    let _ = rs[i];
}

/// Proof helper: monotonicity of `spec_strictly_separated` (shrinking `hi`
/// or growing `lo` preserves strict separation).
proof fn lemma_strictly_separated_weaken(hi1: char, hi2: char, lo1: char, lo2: char)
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

/// Proof helper: exact index characterization for `spec_first_unseparated`.
proof fn lemma_first_unseparated_exact(rs: Seq<(char, char)>, from: int, idx: int)
    requires
        1 <= from <= idx < rs.len(),
        forall|k: int|
            from - 1 <= k < idx - 1 ==> spec_strictly_separated((#[trigger] rs[k]).1, rs[k + 1].0),
        !spec_strictly_separated(rs[idx - 1].1, rs[idx].0),
    ensures
        spec_first_unseparated(rs, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(spec_strictly_separated(rs[from - 1].1, rs[from].0));
        lemma_first_unseparated_exact(rs, from + 1, idx);
    }
}

/// Proof helper: `Vec<CharRange>::push` model correspondence.
proof fn lemma_vec_model_push(old_v: Seq<CharRange>, new_v: Seq<CharRange>, r: CharRange)
    requires
        new_v == old_v.push(r),
    ensures
        spec_range_slice_model(new_v) == spec_range_slice_model(old_v).push(r.model()),
{
    assert(spec_range_slice_model(new_v) =~= spec_range_slice_model(old_v).push(r.model()));
}

/// Proof helper: `Vec<CharRange>::set` model correspondence.
proof fn lemma_vec_model_update(
    old_v: Seq<CharRange>,
    new_v: Seq<CharRange>,
    idx: int,
    r: CharRange,
)
    requires
        0 <= idx < old_v.len(),
        new_v == old_v.update(idx, r),
    ensures
        spec_range_slice_model(new_v) == spec_range_slice_model(old_v).update(idx, r.model()),
{
    assert(spec_range_slice_model(new_v) =~= spec_range_slice_model(old_v).update(idx, r.model()));
}

/// In a canonical sequence, every range strictly precedes all later ranges
/// (`rs[i].1 < rs[j].0` for `i < j`).
pub proof fn lemma_canonical_ordered(rs: Seq<(char, char)>, i: int, j: int)
    requires
        spec_canonical_ranges(rs),
        0 <= i < j < rs.len(),
    ensures
        rs[i].1 < rs[j].0,
        rs[i].0 <= rs[i].1,
        rs[j].0 <= rs[j].1,
    decreases j - i,
{
    if j == i + 1 {
        lemma_char_succ_exact(rs[i].1);
    } else {
        lemma_canonical_ordered(rs, i, j - 1);
        lemma_char_succ_exact(rs[j - 1].1);
    }
}

/// Dropping the first range of a multi-range canonical sequence preserves
/// canonicality.
pub proof fn lemma_canonical_tail(rs: Seq<(char, char)>)
    requires
        spec_canonical_ranges(rs),
        rs.len() >= 2,
    ensures
        spec_canonical_ranges(rs.skip(1)),
{
    let tail = rs.skip(1);
    assert forall|i: int| 0 <= i < tail.len() implies CharRange::spec_admits(
        #[trigger] tail[i],
    ) by {
        assert(tail[i] == rs[i + 1]);
    };
    assert forall|i: int| 0 <= i < tail.len() - 1 implies spec_strictly_separated(
        (#[trigger] tail[i]).1,
        tail[i + 1].0,
    ) by {
        assert(tail[i] == rs[i + 1]);
        assert(tail[i + 1] == rs[i + 2]);
    };
}

/// Every scalar in a canonical range sequence is `>= rs[0].0`.
proof fn lemma_canonical_min_lower_bound(rs: Seq<(char, char)>, c: char)
    requires
        spec_canonical_ranges(rs),
        spec_ranges_contains(rs, c),
    ensures
        rs[0].0 <= c,
{
    let idx = choose|i: int| 0 <= i < rs.len() && CharRange::spec_contains(#[trigger] rs[i], c);
    if idx > 0 {
        lemma_canonical_ordered(rs, 0, idx);
    }
}

/// If two canonical sequences have identical character membership, their first
/// ranges are identical (`a[0] == b[0]`).
proof fn lemma_canonical_first_eq(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        spec_canonical_ranges(a),
        spec_canonical_ranges(b),
        forall|c: char| spec_ranges_contains(a, c) <==> spec_ranges_contains(b, c),
    ensures
        a[0] == b[0],
{
    lemma_ranges_contains_at(a, 0, a[0].0);
    lemma_canonical_min_lower_bound(b, a[0].0);

    lemma_ranges_contains_at(b, 0, b[0].0);
    lemma_canonical_min_lower_bound(a, b[0].0);
    assert(a[0].0 == b[0].0);

    if a[0].1 < b[0].1 {
        lemma_char_succ_exact(a[0].1);
        let s = spec_char_succ(a[0].1).unwrap();
        assert(s <= b[0].1);
        lemma_ranges_contains_at(b, 0, s);
        let idx = choose|i: int| 0 <= i < a.len() && CharRange::spec_contains(#[trigger] a[i], s);
        if idx > 1 {
            lemma_canonical_ordered(a, 1, idx);
        }
        if idx >= 1 {
            assert(spec_strictly_separated(a[0].1, a[1].0));
        }
        assert(false);
    }
    if b[0].1 < a[0].1 {
        lemma_char_succ_exact(b[0].1);
        let s = spec_char_succ(b[0].1).unwrap();
        assert(s <= a[0].1);
        lemma_ranges_contains_at(a, 0, s);
        let idx = choose|i: int| 0 <= i < b.len() && CharRange::spec_contains(#[trigger] b[i], s);
        if idx > 1 {
            lemma_canonical_ordered(b, 1, idx);
        }
        if idx >= 1 {
            assert(spec_strictly_separated(b[0].1, b[1].0));
        }
        assert(false);
    }
    assert(a[0].1 == b[0].1);
}

/// Canonical Representation Uniqueness (`VS-SELF-01`, `ARC-L2-01`):
/// Two canonical `CharSet` range sequences denote the same character set if
/// and only if they are structurally identical (`a =~= b`).
pub proof fn lemma_canonical_unique(a: Seq<(char, char)>, b: Seq<(char, char)>)
    requires
        spec_canonical_ranges(a),
        spec_canonical_ranges(b),
        forall|c: char| spec_ranges_contains(a, c) <==> spec_ranges_contains(b, c),
    ensures
        a =~= b,
    decreases a.len() + b.len(),
{
    lemma_canonical_first_eq(a, b);
    if a.len() == 1 && b.len() == 1 {
        assert(a =~= b);
    } else if a.len() == 1 {
        lemma_canonical_ordered(b, 0, 1);
        lemma_ranges_contains_at(b, 1, b[1].0);
        assert(false);
    } else if b.len() == 1 {
        lemma_canonical_ordered(a, 0, 1);
        lemma_ranges_contains_at(a, 1, a[1].0);
        assert(false);
    } else {
        let ta = a.skip(1);
        let tb = b.skip(1);
        lemma_canonical_tail(a);
        lemma_canonical_tail(b);
        assert forall|c: char| spec_ranges_contains(ta, c) <==> spec_ranges_contains(tb, c) by {
            if spec_ranges_contains(ta, c) {
                let idx = choose|i: int|
                    0 <= i < ta.len() && CharRange::spec_contains(#[trigger] ta[i], c);
                assert(ta[idx] == a[idx + 1]);
                lemma_canonical_ordered(a, 0, idx + 1);
                lemma_ranges_contains_at(a, idx + 1, c);
                let bidx = choose|i: int|
                    0 <= i < b.len() && CharRange::spec_contains(#[trigger] b[i], c);
                assert(bidx >= 1);
                assert(tb[bidx - 1] == b[bidx]);
                lemma_ranges_contains_at(tb, bidx - 1, c);
            }
            if spec_ranges_contains(tb, c) {
                let idx = choose|i: int|
                    0 <= i < tb.len() && CharRange::spec_contains(#[trigger] tb[i], c);
                assert(tb[idx] == b[idx + 1]);
                lemma_canonical_ordered(b, 0, idx + 1);
                lemma_ranges_contains_at(b, idx + 1, c);
                let aidx = choose|i: int|
                    0 <= i < a.len() && CharRange::spec_contains(#[trigger] a[i], c);
                assert(aidx >= 1);
                assert(ta[aidx - 1] == a[aidx]);
                lemma_ranges_contains_at(ta, aidx - 1, c);
            }
        };
        lemma_canonical_unique(ta, tb);
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            if i > 0 {
                assert(a[i] == ta[i - 1]);
                assert(b[i] == tb[i - 1]);
            }
        };
        assert(a =~= b);
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 2. Self-Hosted Layer 2 Rule (`StrictlySeparatedRanges`) & Errors
// ═════════════════════════════════════════════════════════════════════════════
/// Abstract mathematical model of [`NotStrictlySeparatedError`].
pub struct SpecNotStrictlySeparatedError {
    /// Zero-based index of the first range violating strict separation (`index >= 1`).
    pub index: int,
}

/// Error returned by [`StrictlySeparatedRanges`] when two adjacent ranges are
/// unsorted, overlapping, immediately adjacent (including across `U+D7FF`/
/// `U+E000`), or follow a range ending at `char::MAX`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct NotStrictlySeparatedError {
    /// Zero-based index of the first range violating strict separation (`index >= 1`).
    pub index: usize,
}

impl Model for NotStrictlySeparatedError {
    type M = SpecNotStrictlySeparatedError;

    open spec fn model(&self) -> SpecNotStrictlySeparatedError {
        SpecNotStrictlySeparatedError { index: self.index as int }
    }
}

impl StableModel for NotStrictlySeparatedError {

}

/// Pure collection rule on `Vec<CharRange>` enforcing that every adjacent pair
/// of ranges is strictly separated across the Unicode scalar universe
/// (`ARC-L2-01`, `VS-SELF-01`).
///
/// Empty and single-element vectors are vacuously admitted; compose with
/// Layer 1 [`LenItems`] (via [`AndLift`]) to also enforce non-emptiness.
pub struct StrictlySeparatedRanges;

impl SpecRule<Vec<CharRange>> for StrictlySeparatedRanges {
    type Error = NotStrictlySeparatedError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<(char, char)>) -> bool {
        (forall|i: int| 0 <= i < raw.len() ==> CharRange::spec_admits(#[trigger] raw[i]))
            && spec_strictly_separated_ranges(raw)
    }

    open spec fn spec_canon(raw: Seq<(char, char)>) -> Seq<(char, char)> {
        raw
    }

    open spec fn spec_carried(val: Seq<(char, char)>) -> bool {
        <Self as SpecRule<Vec<CharRange>>>::spec_admits(val)
    }

    open spec fn spec_error(raw: Seq<(char, char)>) -> SpecNotStrictlySeparatedError {
        SpecNotStrictlySeparatedError { index: spec_first_unseparated(raw, 1) }
    }

    proof fn lemma_canon_carried(raw: Seq<(char, char)>) {
    }

    proof fn lemma_carried_admits(val: Seq<(char, char)>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<(char, char)>) {
    }
}

impl Rule<Vec<CharRange>> for StrictlySeparatedRanges {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves 0 <= i < len == raw.len() and i >= 1 before indexing i - 1"
    )]
    fn refine(raw: Vec<CharRange>) -> (res: Result<Vec<CharRange>, NotStrictlySeparatedError>) {
        let len = raw.len();
        if len == 0 {
            return Ok(raw);
        }
        let ghost raw_m = raw.model();
        let mut prev = raw[0];
        proof {
            prev.lemma_wf();
            assert(CharRange::spec_admits(raw_m[0]));
        }
        let mut i: usize = 1;
        while i < len
            invariant
                len == raw@.len(),
                raw_m == raw.model(),
                1 <= i <= len,
                prev == raw@[i - 1],
                forall|k: int| 0 <= k < i ==> CharRange::spec_admits(#[trigger] raw_m[k]),
                forall|k: int|
                    0 <= k < i - 1 ==> spec_strictly_separated(
                        (#[trigger] raw_m[k]).1,
                        raw_m[k + 1].0,
                    ),
            decreases len - i,
        {
            let cur = raw[i];
            proof {
                cur.lemma_wf();
                assert(CharRange::spec_admits(raw_m[i as int]));
            }
            if !is_strictly_separated(*prev.hi(), *cur.lo()) {
                proof {
                    assert(!spec_strictly_separated(raw_m[i - 1].1, raw_m[i as int].0));
                    lemma_first_unseparated_exact(raw_m, 1, i as int);
                    assert(!spec_strictly_separated_ranges(raw_m));
                }
                return Err(NotStrictlySeparatedError { index: i });
            }
            prev = cur;
            i += 1;
        }
        Ok(raw)
    }
}

impl PureSealed<Vec<CharRange>> for StrictlySeparatedRanges {

}

impl PureFilter<Vec<CharRange>> for StrictlySeparatedRanges {
    proof fn lemma_pure_filter(x: Seq<(char, char)>) {
    }
}

/// Abstract mathematical model of [`CharSetError`].
pub enum SpecCharSetError {
    /// Input range sequence was empty.
    Empty,
    /// Adjacent ranges at `index - 1` and `index` violated strict separation.
    NotStrictlySeparated {
        /// Zero-based index of the first violating range (`index >= 1`).
        index: int,
    },
}

/// Structured error returned by [`CharSet::try_new`] when input ranges are
/// empty or not strictly separated (`VS-CORE-05`, `VS-SELF-01`, `ARC-L2-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum CharSetError {
    /// Input range sequence was empty; a [`CharSet`] must contain at least one scalar.
    Empty,
    /// Adjacent ranges at `index - 1` and `index` are unsorted, overlapping,
    /// immediately adjacent (including across the `U+D7FF`/`U+E000` surrogate
    /// gap), or follow a range ending at `char::MAX`.
    NotStrictlySeparated {
        /// Zero-based index of the first violating range (`index >= 1`).
        index: usize,
    },
}

impl Model for CharSetError {
    type M = SpecCharSetError;

    open spec fn model(&self) -> SpecCharSetError {
        match self {
            Self::Empty => SpecCharSetError::Empty,
            Self::NotStrictlySeparated { index } => SpecCharSetError::NotStrictlySeparated {
                index: *index as int,
            },
        }
    }
}

impl StableModel for CharSetError {

}

/// Internal zero-sized lift mapping `LenItems<1, 556_032>` failures after
/// [`StrictlySeparatedRanges`] (where `len <= 556_032` is already proved by
/// `lemma_strictly_separated_len_bound`, so failure occurs iff `len == 0`) into
/// [`CharSetError::Empty`].
struct CharSetLenLift;

impl ErrorLift<CollectionError<Infallible>, CharSetError> for CharSetLenLift {
    open spec fn spec_lift(_src: SpecCollectionError<Infallible>) -> SpecCharSetError {
        SpecCharSetError::Empty
    }

    #[inline]
    fn lift(_src: CollectionError<Infallible>) -> (dst: CharSetError) {
        CharSetError::Empty
    }
}

/// Internal zero-sized lift mapping [`NotStrictlySeparatedError`] into
/// [`CharSetError::NotStrictlySeparated`].
struct CharSetSepLift;

impl ErrorLift<NotStrictlySeparatedError, CharSetError> for CharSetSepLift {
    open spec fn spec_lift(src: SpecNotStrictlySeparatedError) -> SpecCharSetError {
        SpecCharSetError::NotStrictlySeparated { index: src.index }
    }

    #[inline]
    fn lift(src: NotStrictlySeparatedError) -> (dst: CharSetError) {
        CharSetError::NotStrictlySeparated { index: src.index }
    }
}

/// Self-hosted canonical range-vector rule combining Layer 2
/// [`StrictlySeparatedRanges`] with Layer 1 `LenItems<1, 556_032>` via
/// [`AndLift`] (`ARC-L2-01`).
///
/// Running `StrictlySeparatedRanges` first guarantees via
/// `lemma_strictly_separated_len_bound` that any input reaching `LenItems`
/// already has `len <= 556_032`, so `LenItems<1, 556_032>` fails if and only
/// if `len == 0` (`CharSetError::Empty`).
type CanonicalCharRanges = AndLift<
    StrictlySeparatedRanges,
    CharSetSepLift,
    LenItems<1, 556_032>,
    CharSetLenLift,
    CharSetError,
>;

/// Bridge connecting `spec_canonical_ranges` to `CanonicalCharRanges` carried
/// membership and well-formedness.
proof fn lemma_canonical_eq_carried(rs: Seq<(char, char)>)
    requires
        spec_canonical_ranges(rs),
    ensures
        <CanonicalCharRanges as SpecRule<Vec<CharRange>>>::rule_wf(),
        <CanonicalCharRanges as SpecRule<Vec<CharRange>>>::spec_carried(rs),
{
    lemma_strictly_separated_len_bound(rs);
}

// ═════════════════════════════════════════════════════════════════════════════
// 3. Internal Proof Helpers for Union, Intersection, and Difference
// ═════════════════════════════════════════════════════════════════════════════
/// Proof helper: extending an empty accumulator with a valid `CharRange`.
proof fn lemma_push_first_range(
    old_rs: Seq<(char, char)>,
    new_rs: Seq<(char, char)>,
    r: (char, char),
)
    requires
        old_rs.len() == 0,
        CharRange::spec_admits(r),
        new_rs == old_rs.push(r),
    ensures
        spec_canonical_ranges(new_rs),
        forall|c: char| #[trigger]
            spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c)
                || CharRange::spec_contains(r, c)),
{
    assert forall|c: char| #[trigger]
        spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c)
            || CharRange::spec_contains(r, c)) by {
        if spec_ranges_contains(new_rs, c) {
            let idx = choose|i: int|
                0 <= i < new_rs.len() && CharRange::spec_contains(#[trigger] new_rs[i], c);
            assert(idx == 0);
        }
        if CharRange::spec_contains(r, c) {
            lemma_ranges_contains_at(new_rs, 0, c);
        }
    };
}

/// Proof helper: merging a touching/overlapping range `r` into the last range.
proof fn lemma_merge_last_range(
    old_rs: Seq<(char, char)>,
    new_rs: Seq<(char, char)>,
    r: (char, char),
    new_hi: char,
)
    requires
        spec_canonical_ranges(old_rs),
        CharRange::spec_admits(r),
        old_rs.last().0 <= r.0,
        !spec_strictly_separated(old_rs.last().1, r.0),
        new_hi == if r.1 > old_rs.last().1 {
            r.1
        } else {
            old_rs.last().1
        },
        new_rs == old_rs.update(old_rs.len() - 1, (old_rs.last().0, new_hi)),
    ensures
        spec_canonical_ranges(new_rs),
        forall|c: char| #[trigger]
            spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c)
                || CharRange::spec_contains(r, c)),
{
    let last_idx = old_rs.len() - 1;
    let last = old_rs[last_idx];
    lemma_char_succ_exact(last.1);
    assert forall|i: int| 0 <= i < new_rs.len() - 1 implies spec_strictly_separated(
        (#[trigger] new_rs[i]).1,
        new_rs[i + 1].0,
    ) by {
        assert(new_rs[i] == old_rs[i]);
        assert(new_rs[i + 1].0 == old_rs[i + 1].0);
    };
    assert forall|c: char| #[trigger]
        spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c)
            || CharRange::spec_contains(r, c)) by {
        if spec_ranges_contains(new_rs, c) {
            let idx = choose|i: int|
                0 <= i < new_rs.len() && CharRange::spec_contains(#[trigger] new_rs[i], c);
            if idx < last_idx {
                assert(old_rs[idx] == new_rs[idx]);
                lemma_ranges_contains_at(old_rs, idx, c);
            } else if c <= last.1 {
                lemma_ranges_contains_at(old_rs, last_idx, c);
            } else {
                assert(spec_char_succ(last.1).is_some());
                let s = spec_char_succ(last.1).unwrap();
                assert(s <= c);
                assert(r.0 <= s);
            }
        }
        if spec_ranges_contains(old_rs, c) {
            let idx = choose|i: int|
                0 <= i < old_rs.len() && CharRange::spec_contains(#[trigger] old_rs[i], c);
            lemma_ranges_contains_at(new_rs, idx, c);
        }
        if CharRange::spec_contains(r, c) {
            lemma_ranges_contains_at(new_rs, last_idx, c);
        }
    };
}

/// Proof helper: pushing a strictly separated range `r` after `old_rs`.
proof fn lemma_push_separated_range(
    old_rs: Seq<(char, char)>,
    new_rs: Seq<(char, char)>,
    r: (char, char),
)
    requires
        spec_canonical_ranges(old_rs),
        CharRange::spec_admits(r),
        spec_strictly_separated(old_rs.last().1, r.0),
        new_rs == old_rs.push(r),
    ensures
        spec_canonical_ranges(new_rs),
        forall|c: char| #[trigger]
            spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c)
                || CharRange::spec_contains(r, c)),
{
    let last_idx = old_rs.len() - 1;
    assert forall|i: int| 0 <= i < new_rs.len() - 1 implies spec_strictly_separated(
        (#[trigger] new_rs[i]).1,
        new_rs[i + 1].0,
    ) by {
        if i < last_idx {
            assert(new_rs[i] == old_rs[i]);
            assert(new_rs[i + 1] == old_rs[i + 1]);
        } else {
            assert(new_rs[i] == old_rs.last());
            assert(new_rs[i + 1] == r);
        }
    };
    assert forall|c: char| #[trigger]
        spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c)
            || CharRange::spec_contains(r, c)) by {
        if spec_ranges_contains(new_rs, c) {
            let idx = choose|i: int|
                0 <= i < new_rs.len() && CharRange::spec_contains(#[trigger] new_rs[i], c);
            if idx < old_rs.len() {
                assert(old_rs[idx] == new_rs[idx]);
                lemma_ranges_contains_at(old_rs, idx, c);
            }
        }
        if spec_ranges_contains(old_rs, c) {
            let idx = choose|i: int|
                0 <= i < old_rs.len() && CharRange::spec_contains(#[trigger] old_rs[i], c);
            assert(new_rs[idx] == old_rs[idx]);
            lemma_ranges_contains_at(new_rs, idx, c);
        }
        if CharRange::spec_contains(r, c) {
            lemma_ranges_contains_at(new_rs, old_rs.len() as int, c);
        }
    };
}

/// Proof helper: advancing `take(k)` to `take(k + 1)` adds range `rs[k]`.
proof fn lemma_take_step_contains(rs: Seq<(char, char)>, k: int)
    requires
        0 <= k < rs.len(),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(rs.take(k + 1), c) <==> (spec_ranges_contains(rs.take(k), c)
                || CharRange::spec_contains(rs[k], c)),
{
    let t_new = rs.take(k + 1);
    let t_old = rs.take(k);
    let r = rs[k];
    assert forall|c: char| #[trigger]
        spec_ranges_contains(t_new, c) <==> (spec_ranges_contains(t_old, c)
            || CharRange::spec_contains(r, c)) by {
        if spec_ranges_contains(t_new, c) {
            let idx = choose|j: int|
                0 <= j < t_new.len() && CharRange::spec_contains(#[trigger] t_new[j], c);
            if idx < k {
                assert(t_old[idx] == t_new[idx]);
                lemma_ranges_contains_at(t_old, idx, c);
            } else {
                assert(t_new[idx] == r);
            }
        }
        if spec_ranges_contains(t_old, c) {
            let idx = choose|j: int|
                0 <= j < t_old.len() && CharRange::spec_contains(#[trigger] t_old[j], c);
            assert(t_new[idx] == t_old[idx]);
            lemma_ranges_contains_at(t_new, idx, c);
        }
        if CharRange::spec_contains(r, c) {
            assert(t_new[k] == r);
            lemma_ranges_contains_at(t_new, k, c);
        }
    };
}

/// Proof helper: peeling the head off `rs.skip(k)` splits membership into
/// `rs[k]` or `rs.skip(k + 1)`.
proof fn lemma_skip_step_contains(rs: Seq<(char, char)>, k: int)
    requires
        0 <= k < rs.len(),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(rs.skip(k), c) <==> (CharRange::spec_contains(rs[k], c)
                || spec_ranges_contains(rs.skip(k + 1), c)),
{
    let s_cur = rs.skip(k);
    let s_next = rs.skip(k + 1);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(s_cur, c) <==> (CharRange::spec_contains(rs[k], c)
            || spec_ranges_contains(s_next, c)) by {
        if spec_ranges_contains(s_cur, c) {
            let idx = choose|j: int|
                0 <= j < s_cur.len() && CharRange::spec_contains(#[trigger] s_cur[j], c);
            if idx == 0 {
                assert(s_cur[0] == rs[k]);
            } else {
                assert(s_next[idx - 1] == s_cur[idx]);
                lemma_ranges_contains_at(s_next, idx - 1, c);
            }
        }
        if CharRange::spec_contains(rs[k], c) {
            assert(s_cur[0] == rs[k]);
            lemma_ranges_contains_at(s_cur, 0, c);
        }
        if spec_ranges_contains(s_next, c) {
            let idx = choose|j: int|
                0 <= j < s_next.len() && CharRange::spec_contains(#[trigger] s_next[j], c);
            assert(s_cur[idx + 1] == s_next[idx]);
            lemma_ranges_contains_at(s_cur, idx + 1, c);
        }
    };
}

/// Proof helper: in a canonical sequence, every scalar in `rs.skip(k + 1)` is
/// strictly greater than `rs[k].1`.
proof fn lemma_skip_after_gt(rs: Seq<(char, char)>, k: int, c: char)
    requires
        spec_canonical_ranges(rs),
        0 <= k < rs.len(),
        spec_ranges_contains(rs.skip(k + 1), c),
    ensures
        rs[k].1 < c,
{
    let s = rs.skip(k + 1);
    let idx = choose|j: int| 0 <= j < s.len() && CharRange::spec_contains(#[trigger] s[j], c);
    assert(s[idx] == rs[k + 1 + idx]);
    lemma_canonical_ordered(rs, k, k + 1 + idx);
}

/// Proof helper for `intersection`: advancing pointer `i` when `a_m[i].1 <= b_m[j].1`.
proof fn lemma_intersect_step_a(
    a_m: Seq<(char, char)>,
    b_m: Seq<(char, char)>,
    old_out: Seq<(char, char)>,
    new_out: Seq<(char, char)>,
    i: int,
    j: int,
)
    requires
        spec_canonical_ranges(a_m),
        spec_canonical_ranges(b_m),
        0 <= i < a_m.len(),
        0 <= j < b_m.len(),
        a_m[i].1 <= b_m[j].1,
        forall|c: char| #[trigger]
            spec_ranges_contains(new_out, c) <==> (spec_ranges_contains(old_out, c) || (
            CharRange::spec_contains(a_m[i], c) && CharRange::spec_contains(b_m[j], c))),
        forall|c: char| #[trigger]
            spec_ranges_contains(old_out, c) || (spec_ranges_contains(a_m.skip(i), c)
                && spec_ranges_contains(b_m.skip(j), c)) <==> (spec_ranges_contains(a_m, c)
                && spec_ranges_contains(b_m, c)),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(new_out, c) || (spec_ranges_contains(a_m.skip(i + 1), c)
                && spec_ranges_contains(b_m.skip(j), c)) <==> (spec_ranges_contains(a_m, c)
                && spec_ranges_contains(b_m, c)),
{
    lemma_skip_step_contains(a_m, i);
    lemma_skip_step_contains(b_m, j);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(new_out, c) || (spec_ranges_contains(a_m.skip(i + 1), c)
            && spec_ranges_contains(b_m.skip(j), c)) <==> (spec_ranges_contains(a_m, c)
            && spec_ranges_contains(b_m, c)) by {
        assert(spec_ranges_contains(old_out, c) || (spec_ranges_contains(a_m.skip(i), c)
            && spec_ranges_contains(b_m.skip(j), c)) <==> (spec_ranges_contains(a_m, c)
            && spec_ranges_contains(b_m, c)));
        assert(spec_ranges_contains(new_out, c) <==> (spec_ranges_contains(old_out, c) || (
        CharRange::spec_contains(a_m[i], c) && CharRange::spec_contains(b_m[j], c))));
        assert(spec_ranges_contains(a_m.skip(i), c) <==> (CharRange::spec_contains(a_m[i], c)
            || spec_ranges_contains(a_m.skip(i + 1), c)));
        assert(spec_ranges_contains(b_m.skip(j), c) <==> (CharRange::spec_contains(b_m[j], c)
            || spec_ranges_contains(b_m.skip(j + 1), c)));
        if CharRange::spec_contains(a_m[i], c) && spec_ranges_contains(b_m.skip(j + 1), c) {
            lemma_skip_after_gt(b_m, j, c);
            assert(false);
        }
    };
}

/// Proof helper for `intersection`: advancing pointer `j` when `b_m[j].1 < a_m[i].1`.
proof fn lemma_intersect_step_b(
    a_m: Seq<(char, char)>,
    b_m: Seq<(char, char)>,
    old_out: Seq<(char, char)>,
    new_out: Seq<(char, char)>,
    i: int,
    j: int,
)
    requires
        spec_canonical_ranges(a_m),
        spec_canonical_ranges(b_m),
        0 <= i < a_m.len(),
        0 <= j < b_m.len(),
        b_m[j].1 < a_m[i].1,
        forall|c: char| #[trigger]
            spec_ranges_contains(new_out, c) <==> (spec_ranges_contains(old_out, c) || (
            CharRange::spec_contains(a_m[i], c) && CharRange::spec_contains(b_m[j], c))),
        forall|c: char| #[trigger]
            spec_ranges_contains(old_out, c) || (spec_ranges_contains(a_m.skip(i), c)
                && spec_ranges_contains(b_m.skip(j), c)) <==> (spec_ranges_contains(a_m, c)
                && spec_ranges_contains(b_m, c)),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(new_out, c) || (spec_ranges_contains(a_m.skip(i), c)
                && spec_ranges_contains(b_m.skip(j + 1), c)) <==> (spec_ranges_contains(a_m, c)
                && spec_ranges_contains(b_m, c)),
{
    lemma_skip_step_contains(a_m, i);
    lemma_skip_step_contains(b_m, j);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(new_out, c) || (spec_ranges_contains(a_m.skip(i), c)
            && spec_ranges_contains(b_m.skip(j + 1), c)) <==> (spec_ranges_contains(a_m, c)
            && spec_ranges_contains(b_m, c)) by {
        assert(spec_ranges_contains(old_out, c) || (spec_ranges_contains(a_m.skip(i), c)
            && spec_ranges_contains(b_m.skip(j), c)) <==> (spec_ranges_contains(a_m, c)
            && spec_ranges_contains(b_m, c)));
        assert(spec_ranges_contains(new_out, c) <==> (spec_ranges_contains(old_out, c) || (
        CharRange::spec_contains(a_m[i], c) && CharRange::spec_contains(b_m[j], c))));
        assert(spec_ranges_contains(a_m.skip(i), c) <==> (CharRange::spec_contains(a_m[i], c)
            || spec_ranges_contains(a_m.skip(i + 1), c)));
        assert(spec_ranges_contains(b_m.skip(j), c) <==> (CharRange::spec_contains(b_m[j], c)
            || spec_ranges_contains(b_m.skip(j + 1), c)));
        if CharRange::spec_contains(b_m[j], c) && spec_ranges_contains(a_m.skip(i + 1), c) {
            lemma_skip_after_gt(a_m, i, c);
            assert(false);
        }
    };
}

/// Proof helper for `difference`: any scalar in `[rem_lo, b_m[j].0)` is NOT in `b_m`.
proof fn lemma_not_in_b_gap(b_m: Seq<(char, char)>, j: int, rem_lo: char, c: char)
    requires
        spec_canonical_ranges(b_m),
        0 <= j <= b_m.len(),
        j > 0 ==> b_m[j - 1].1 < rem_lo,
        rem_lo <= c,
        j < b_m.len() ==> c < b_m[j].0,
    ensures
        !spec_ranges_contains(b_m, c),
{
    if spec_ranges_contains(b_m, c) {
        let idx = choose|k: int|
            0 <= k < b_m.len() && CharRange::spec_contains(#[trigger] b_m[k], c);
        if idx < j {
            if idx < j - 1 {
                lemma_canonical_ordered(b_m, idx, j - 1);
            }
            assert(b_m[idx].1 < rem_lo);
        } else if idx > j {
            lemma_canonical_ordered(b_m, j, idx);
        }
        assert(false);
    }
}

/// Proof helper for `difference`: inner step when `b_m[j].1 >= a_hi` (consumes
/// the entire remaining tail of `[a_lo..=a_hi]`).
proof fn lemma_diff_step_consumed(
    a_lo: char,
    a_hi: char,
    b_m: Seq<(char, char)>,
    base_out: Seq<(char, char)>,
    old_out: Seq<(char, char)>,
    mid_out: Seq<(char, char)>,
    j: int,
    old_rem_lo: char,
)
    requires
        a_lo <= old_rem_lo <= a_hi,
        spec_canonical_ranges(b_m),
        0 <= j < b_m.len(),
        j > 0 ==> b_m[j - 1].1 < old_rem_lo,
        b_m[j].0 <= a_hi,
        b_m[j].1 >= a_hi,
        forall|c: char| #[trigger]
            spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c
                && c < old_rem_lo && !spec_ranges_contains(b_m, c))),
        forall|c: char| #[trigger]
            spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c) || (old_rem_lo
                <= c && c < b_m[j].0)),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c
                && c <= a_hi && !spec_ranges_contains(b_m, c))),
{
    let b_lo = b_m[j].0;
    assert forall|c: char| #[trigger]
        spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c && c
            <= a_hi && !spec_ranges_contains(b_m, c))) by {
        assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo
            <= c && c < old_rem_lo && !spec_ranges_contains(b_m, c))));
        assert(spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c) || (
        old_rem_lo <= c && c < b_lo)));
        if old_rem_lo <= c && c < b_lo {
            lemma_not_in_b_gap(b_m, j, old_rem_lo, c);
        }
        if b_lo <= c && c <= a_hi {
            lemma_ranges_contains_at(b_m, j, c);
        }
    };
}

/// Proof helper for `difference`: inner step when `b_m[j].1 < a_hi` (advances
/// `rem_lo` past `b_m[j]` to `next_lo = char_succ(b_m[j].1)`).
proof fn lemma_diff_step_advance(
    a_lo: char,
    a_hi: char,
    b_m: Seq<(char, char)>,
    base_out: Seq<(char, char)>,
    old_out: Seq<(char, char)>,
    mid_out: Seq<(char, char)>,
    j: int,
    old_rem_lo: char,
    next_lo: char,
)
    requires
        a_lo <= old_rem_lo <= a_hi,
        spec_canonical_ranges(b_m),
        0 <= j < b_m.len(),
        j > 0 ==> b_m[j - 1].1 < old_rem_lo,
        old_rem_lo <= b_m[j].1,
        b_m[j].0 <= a_hi,
        b_m[j].1 < a_hi,
        spec_char_succ(b_m[j].1) == Some(next_lo),
        forall|c: char| #[trigger]
            spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c
                && c < old_rem_lo && !spec_ranges_contains(b_m, c))),
        forall|c: char| #[trigger]
            spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c) || (old_rem_lo
                <= c && c < b_m[j].0)),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c
                && c < next_lo && !spec_ranges_contains(b_m, c))),
{
    let b_lo = b_m[j].0;
    let b_hi = b_m[j].1;
    lemma_char_succ_exact(b_hi);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c && c
            < next_lo && !spec_ranges_contains(b_m, c))) by {
        assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo
            <= c && c < old_rem_lo && !spec_ranges_contains(b_m, c))));
        assert(spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c) || (
        old_rem_lo <= c && c < b_lo)));
        if old_rem_lo <= c && c < b_lo {
            lemma_not_in_b_gap(b_m, j, old_rem_lo, c);
        }
        if b_lo <= c && c < next_lo {
            assert(c <= b_hi);
            lemma_ranges_contains_at(b_m, j, c);
        }
    };
}

/// Proof helper for `difference`: pushing the surviving tail `[rem_lo..=a_hi]`.
proof fn lemma_diff_step_tail(
    a_lo: char,
    a_hi: char,
    b_m: Seq<(char, char)>,
    base_out: Seq<(char, char)>,
    pre_out: Seq<(char, char)>,
    post_out: Seq<(char, char)>,
    j: int,
    rem_lo: char,
)
    requires
        a_lo <= rem_lo <= a_hi,
        spec_canonical_ranges(b_m),
        0 <= j <= b_m.len(),
        j > 0 ==> b_m[j - 1].1 < rem_lo,
        j < b_m.len() ==> a_hi < b_m[j].0,
        forall|c: char| #[trigger]
            spec_ranges_contains(pre_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c
                && c < rem_lo && !spec_ranges_contains(b_m, c))),
        forall|c: char| #[trigger]
            spec_ranges_contains(post_out, c) <==> (spec_ranges_contains(pre_out, c) || (rem_lo <= c
                && c <= a_hi)),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(post_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c
                && c <= a_hi && !spec_ranges_contains(b_m, c))),
{
    assert forall|c: char| #[trigger]
        spec_ranges_contains(post_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo <= c && c
            <= a_hi && !spec_ranges_contains(b_m, c))) by {
        assert(spec_ranges_contains(pre_out, c) <==> (spec_ranges_contains(base_out, c) || (a_lo
            <= c && c < rem_lo && !spec_ranges_contains(b_m, c))));
        assert(spec_ranges_contains(post_out, c) <==> (spec_ranges_contains(pre_out, c) || (rem_lo
            <= c && c <= a_hi)));
        if rem_lo <= c && c <= a_hi {
            lemma_not_in_b_gap(b_m, j, rem_lo, c);
        }
    };
}

/// Proof helper: characterizes `mid_out` after conditionally pushing
/// `[old_rem_lo ..= char_pred(b_lo)]`.
proof fn lemma_diff_mid_out(
    old_out: Seq<(char, char)>,
    mid_out: Seq<(char, char)>,
    old_rem_lo: char,
    b_lo: char,
    pushed_left: bool,
)
    requires
        pushed_left <==> (old_rem_lo < b_lo),
        !pushed_left ==> mid_out == old_out,
        pushed_left ==> (spec_char_pred(b_lo).is_some() && (forall|c: char| #[trigger]
            spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c)
                || CharRange::spec_contains((old_rem_lo, spec_char_pred(b_lo).unwrap()), c)))),
    ensures
        forall|c: char| #[trigger]
            spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c) || (old_rem_lo
                <= c && c < b_lo)),
{
    lemma_char_pred_exact(b_lo);
    assert forall|c: char| #[trigger]
        spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(old_out, c) || (old_rem_lo <= c
            && c < b_lo)) by {
        if pushed_left {
            let p = spec_char_pred(b_lo).unwrap();
            assert(CharRange::spec_contains((old_rem_lo, p), c) <==> (old_rem_lo <= c && c < b_lo));
        }
    };
}

/// Proof helper: re-establishes strict separation of `mid_out` from `next_lo`
/// and ordering of `next_lo` relative to `b_m[prev_j + 1]`.
proof fn lemma_diff_advance_sep(
    b_m: Seq<(char, char)>,
    old_out: Seq<(char, char)>,
    mid_out: Seq<(char, char)>,
    prev_j: int,
    old_rem_lo: char,
    next_lo: char,
    pushed_left: bool,
)
    requires
        spec_canonical_ranges(b_m),
        0 <= prev_j < b_m.len(),
        old_rem_lo <= b_m[prev_j].1,
        spec_char_succ(b_m[prev_j].1) == Some(next_lo),
        pushed_left <==> (old_rem_lo < b_m[prev_j].0),
        !pushed_left ==> mid_out == old_out,
        !pushed_left && old_out.len() > 0 ==> spec_strictly_separated(old_out.last().1, old_rem_lo),
        pushed_left ==> (mid_out.len() > 0 && spec_char_pred(b_m[prev_j].0) == Some(
            mid_out.last().1,
        )),
    ensures
        prev_j + 1 < b_m.len() ==> next_lo < b_m[prev_j + 1].0,
        mid_out.len() > 0 ==> spec_strictly_separated(mid_out.last().1, next_lo),
{
    lemma_char_succ_exact(b_m[prev_j].1);
    if prev_j + 1 < b_m.len() {
        assert(spec_strictly_separated(b_m[prev_j].1, b_m[prev_j + 1].0));
    }
    if mid_out.len() > 0 {
        if pushed_left {
            lemma_char_succ_pred_inverse(b_m[prev_j].0);
            assert(spec_char_succ(mid_out.last().1) == Some(b_m[prev_j].0));
            assert(b_m[prev_j].0 <= b_m[prev_j].1);
            assert(b_m[prev_j].1 < next_lo);
        } else {
            lemma_strictly_separated_weaken(
                old_out.last().1,
                old_out.last().1,
                old_rem_lo,
                next_lo,
            );
        }
    }
}

/// Subtract canonical `b` from a single range `r_a` and append the resulting
/// strictly separated pieces to `out`, advancing cursor `j` monotonically.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    reason = "Verus proves 0 <= *j < b.len(), endpoint ordering, and inline loop invariants expand line count"
)]
fn subtract_range(r_a: CharRange, b: &[CharRange], j: &mut usize, out: &mut Vec<CharRange>)
    requires
        spec_canonical_ranges(spec_range_slice_model(b@)),
        0 <= *old(j) <= b@.len(),
        *old(j) > 0 ==> spec_range_slice_model(b@)[*old(j) - 1].1 < r_a.model().0,
        old(out).model().len() == 0 || (spec_canonical_ranges(old(out).model())
            && spec_strictly_separated(old(out).model().last().1, r_a.model().0)),
    ensures
        0 <= *final(j) <= b@.len(),
        *final(j) > 0 ==> spec_range_slice_model(b@)[*final(j) - 1].1 < r_a.model().1,
        final(out).model().len() > 0 ==> spec_canonical_ranges(final(out).model()),
        final(out).model().len() > 0 ==> final(out).model().last().1 <= r_a.model().1,
        forall|c: char| #[trigger]
            spec_ranges_contains(final(out).model(), c) <==> (spec_ranges_contains(
                old(out).model(),
                c,
            ) || (CharRange::spec_contains(r_a.model(), c) && !spec_ranges_contains(
                spec_range_slice_model(b@),
                c,
            ))),
{
    proof {
        r_a.lemma_wf();
    }
    let b_len = b.len();
    let ghost b_m = spec_range_slice_model(b@);
    let ghost base_out = old(out).model();
    let a_lo = *r_a.lo();
    let a_hi = *r_a.hi();
    let mut rem_lo = a_lo;

    while *j < b_len && *b[*j].hi() < rem_lo
        invariant
            b_len == b@.len(),
            b_m == spec_range_slice_model(b@),
            spec_canonical_ranges(b_m),
            0 <= *j <= b_len,
            *j > 0 ==> b_m[*j - 1].1 < rem_lo,
        decreases b_len - *j,
    {
        *j += 1;
    }

    while *j < b_len && *b[*j].lo() <= a_hi
        invariant
            b_len == b@.len(),
            b_m == spec_range_slice_model(b@),
            base_out == old(out).model(),
            spec_canonical_ranges(b_m),
            0 <= *j <= b_len,
            a_lo == r_a.model().0,
            a_hi == r_a.model().1,
            a_lo <= rem_lo <= a_hi,
            *j > 0 ==> b_m[*j - 1].1 < rem_lo,
            *j < b_len ==> rem_lo <= b_m[*j as int].1,
            out.model().len() > 0 ==> spec_canonical_ranges(out.model()),
            out.model().len() > 0 ==> spec_strictly_separated(out.model().last().1, rem_lo),
            forall|c: char| #[trigger]
                spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(base_out, c) || (
                a_lo <= c && c < rem_lo && !spec_ranges_contains(b_m, c))),
        decreases b_len - *j,
    {
        let r_b = b[*j];
        let b_lo = *r_b.lo();
        let b_hi = *r_b.hi();
        let ghost old_out = out.model();
        let ghost old_rem_lo = rem_lo;
        let ghost pushed_left = rem_lo < b_lo;

        if rem_lo < b_lo {
            let left_hi = unwrap_proved_some(char_pred(b_lo));
            let left_piece = CharRange::from_proven(rem_lo, left_hi);
            push_strictly_separated(out, left_piece);
        }
        let ghost mid_out = out.model();
        proof {
            lemma_diff_mid_out(old_out, mid_out, old_rem_lo, b_lo, pushed_left);
        }

        if b_hi >= a_hi {
            proof {
                lemma_diff_step_consumed(
                    a_lo,
                    a_hi,
                    b_m,
                    base_out,
                    old_out,
                    mid_out,
                    *j as int,
                    old_rem_lo,
                );
                assert forall|c: char| #[trigger]
                    spec_ranges_contains(mid_out, c) <==> (spec_ranges_contains(base_out, c) || (
                    CharRange::spec_contains(r_a.model(), c) && !spec_ranges_contains(b_m, c))) by {
                    assert(r_a.model() == (a_lo, a_hi));
                    assert(CharRange::spec_contains(r_a.model(), c) <==> (a_lo <= c && c <= a_hi));
                };
                if mid_out.len() > 0 && !pushed_left {
                    lemma_char_succ_exact(old_out.last().1);
                }
            }
            return;
        }
        let next_lo = unwrap_proved_some(char_succ(b_hi));
        let ghost prev_j = *j as int;
        rem_lo = next_lo;
        *j += 1;
        proof {
            lemma_diff_advance_sep(b_m, old_out, mid_out, prev_j, old_rem_lo, next_lo, pushed_left);
            lemma_diff_step_advance(
                a_lo,
                a_hi,
                b_m,
                base_out,
                old_out,
                mid_out,
                prev_j,
                old_rem_lo,
                next_lo,
            );
        }
        ;
    }

    let ghost pre_tail_out = out.model();
    let tail_piece = CharRange::from_proven(rem_lo, a_hi);
    push_strictly_separated(out, tail_piece);
    proof {
        lemma_diff_step_tail(
            a_lo,
            a_hi,
            b_m,
            base_out,
            pre_tail_out,
            out.model(),
            *j as int,
            rem_lo,
        );
    }
    ;
}

/// Append a valid `CharRange` (whose `lo >= out.last().lo` whenever `out` is
/// non-empty) into a canonical accumulator, merging if it overlaps or touches
/// (including across `U+D7FF`/`U+E000`).
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::branches_sharing_code,
    reason = "Verus proves out.len() >= 1 before indexing len - 1 and erases proof blocks to unit"
)]
fn push_or_merge_range(out: &mut Vec<CharRange>, range: CharRange)
    requires
        old(out).model().len() == 0 || (spec_canonical_ranges(old(out).model()) && old(
            out,
        ).model().last().0 <= range.model().0),
    ensures
        spec_canonical_ranges(final(out).model()),
        final(out).model().last().0 <= range.model().0,
        forall|c: char| #[trigger]
            spec_ranges_contains(final(out).model(), c) <==> (spec_ranges_contains(
                old(out).model(),
                c,
            ) || CharRange::spec_contains(range.model(), c)),
{
    proof {
        range.lemma_wf();
    }
    let len = out.len();
    if len == 0 {
        let ghost old_seq = out@;
        let ghost old_m = out.model();
        out.push(range);
        proof {
            lemma_vec_model_push(old_seq, out@, range);
            assert(out.model() =~= spec_range_slice_model(out@));
            assert(old_m =~= spec_range_slice_model(old_seq));
            lemma_push_first_range(old_m, out.model(), range.model());
        }
        ;
    } else {
        let last_idx = len - 1;
        let last = out[last_idx];
        let ghost old_seq = out@;
        let ghost old_m = out.model();
        if is_strictly_separated(*last.hi(), *range.lo()) {
            out.push(range);
            proof {
                lemma_vec_model_push(old_seq, out@, range);
                assert(out.model() =~= spec_range_slice_model(out@));
                assert(old_m =~= spec_range_slice_model(old_seq));
                lemma_push_separated_range(old_m, out.model(), range.model());
            }
            ;
        } else {
            let new_hi = if *range.hi() > *last.hi() {
                *range.hi()
            } else {
                *last.hi()
            };
            proof {
                last.lemma_wf();
            }
            let merged = CharRange::from_proven(*last.lo(), new_hi);
            out.set(last_idx, merged);
            proof {
                lemma_vec_model_update(old_seq, out@, last_idx as int, merged);
                assert(out.model() =~= spec_range_slice_model(out@));
                assert(old_m =~= spec_range_slice_model(old_seq));
                lemma_merge_last_range(old_m, out.model(), range.model(), new_hi);
            }
            ;
        }
    }
}

/// Push a range strictly separated from the previous tail into `out`,
/// maintaining canonicality and exact membership.
fn push_strictly_separated(out: &mut Vec<CharRange>, range: CharRange)
    requires
        old(out).model().len() == 0 || (spec_canonical_ranges(old(out).model())
            && spec_strictly_separated(old(out).model().last().1, range.model().0)),
    ensures
        spec_canonical_ranges(final(out).model()),
        final(out).model().last() == range.model(),
        forall|c: char| #[trigger]
            spec_ranges_contains(final(out).model(), c) <==> (spec_ranges_contains(
                old(out).model(),
                c,
            ) || CharRange::spec_contains(range.model(), c)),
{
    let ghost old_seq = out@;
    let ghost old_m = out.model();
    proof {
        range.lemma_wf();
    }
    out.push(range);
    proof {
        lemma_vec_model_push(old_seq, out@, range);
        assert(out.model() =~= spec_range_slice_model(out@));
        assert(old_m =~= spec_range_slice_model(old_seq));
        if old_m.len() == 0 {
            lemma_push_first_range(old_m, out.model(), range.model());
        } else {
            lemma_push_separated_range(old_m, out.model(), range.model());
        }
    }
    ;
}

// ═════════════════════════════════════════════════════════════════════════════
// 4. Self-Hosted Canonical `CharSet`
// ═════════════════════════════════════════════════════════════════════════════
/// Canonical non-empty set of Unicode scalars (`ARC-L2-01`, `VS-SELF-01`).
///
/// Self-hosted over Layer 0 [`Refined`] wrapping `Vec<CharRange>` with an
/// [`AndLift`] of Layer 2 [`StrictlySeparatedRanges`] and Layer 1
/// `LenItems<1, 556_032>` ([`MAX_CHAR_SET_RANGES`]). Empty, inverted,
/// unsorted, overlapping, surrogate-adjacent (`U+D7FF`/`U+E000`), and
/// post-`char::MAX` range sequences are statically and dynamically
/// unrepresentable.
///
/// # Examples
///
/// ```
/// use vs_core::{CharRange, CharSet, CharSetError};
///
/// let pre = CharSet::from_range(CharRange::try_new('\u{D700}', '\u{D7FF}').unwrap());
/// let post = CharSet::from_range(CharRange::try_new('\u{E000}', '\u{E0FF}').unwrap());
/// let merged = pre.union(&post);
/// assert_eq!(merged, post.union(&pre));
/// assert_eq!(
///     merged.as_ranges(),
///     &[CharRange::try_new('\u{D700}', '\u{E0FF}').unwrap()]
/// );
/// assert!(merged.contains('\u{D7FF}'));
/// assert!(merged.contains('\u{E000}'));
/// assert_eq!(merged.complement_sample(), Some('\0'));
///
/// // Surrogate-adjacent unmerged ranges are rejected by try_new:
/// assert_eq!(
///     CharSet::try_new(vec![
///         CharRange::try_new('\u{D700}', '\u{D7FF}').unwrap(),
///         CharRange::try_new('\u{E000}', '\u{E0FF}').unwrap(),
///     ]),
///     Err(CharSetError::NotStrictlySeparated { index: 1 })
/// );
/// assert_eq!(CharSet::try_new(vec![]), Err(CharSetError::Empty));
/// ```
///
/// External callers cannot bypass [`CharSet::try_new`] via struct literal
/// construction:
///
/// ```compile_fail
/// use vs_core::CharSet;
///
/// let _bypass = CharSet { inner: todo!() };
/// ```
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct CharSet {
    inner: Refined<Vec<CharRange>, CanonicalCharRanges>,
}

impl Model for CharSet {
    type M = Seq<(char, char)>;

    closed spec fn model(&self) -> Seq<(char, char)> {
        self.inner.model()
    }
}

impl StableModel for CharSet {

}

impl VerifiedClone for CharSet {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        proof {
            use_type_invariant(self);
        }
        Self { inner: self.inner.verified_clone() }
    }
}

impl Clone for CharSet {
    #[inline]
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl VerifiedEq for CharSet {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.inner.verified_eq(&other.inner)
    }
}

/// Witness predicate that `a` is lexicographically less than `b` at index `i`.
pub open spec fn spec_ranges_lt_at(a: Seq<(char, char)>, b: Seq<(char, char)>, i: int) -> bool {
    0 <= i <= a.len() && i <= b.len() && (forall|j: int| 0 <= j < i ==> #[trigger] a[j] == b[j])
        && ((i == a.len() && i < b.len()) || (i < a.len() && i < b.len() && (a[i].0 < b[i].0 || (
    a[i].0 == b[i].0 && a[i].1 < b[i].1))))
}

/// Concrete strict lexicographical ordering over canonical range sequences
/// (written directly over `(char, char)` so `VerifiedOrd::spec_lt` stays
/// non-recursive across `Refined<Vec<CharRange>, ...>`).
pub open spec fn spec_ranges_lt(a: Seq<(char, char)>, b: Seq<(char, char)>) -> bool {
    exists|i: int| #[trigger] spec_ranges_lt_at(a, b, i)
}

/// Proves `spec_ranges_lt` coincides with `Vec<CharRange>`'s `VerifiedOrd::spec_lt`.
proof fn lemma_ranges_lt_eq_vec_ord(a: Seq<(char, char)>, b: Seq<(char, char)>)
    ensures
        spec_ranges_lt(a, b) <==> <Vec<CharRange> as VerifiedOrd>::spec_lt(a, b),
{
    assert forall|i: int| spec_ranges_lt_at(a, b, i) <==> spec_seq_lt_at::<CharRange>(a, b, i) by {
        if 0 <= i < a.len() && i < b.len() {
            assert(CharRange::spec_lt(a[i], b[i]) <==> (a[i].0 < b[i].0 || (a[i].0 == b[i].0
                && a[i].1 < b[i].1)));
        }
    };
}

impl VerifiedOrd for CharSet {
    open spec fn spec_lt(a: Seq<(char, char)>, b: Seq<(char, char)>) -> bool {
        spec_ranges_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<(char, char)>) {
        lemma_ranges_lt_eq_vec_ord(a, a);
        <Vec<CharRange> as VerifiedOrd>::lemma_ord_irreflexive(a);
    }

    proof fn lemma_ord_transitive(
        a: Seq<(char, char)>,
        b: Seq<(char, char)>,
        c: Seq<(char, char)>,
    ) {
        lemma_ranges_lt_eq_vec_ord(a, b);
        lemma_ranges_lt_eq_vec_ord(b, c);
        lemma_ranges_lt_eq_vec_ord(a, c);
        <Vec<CharRange> as VerifiedOrd>::lemma_ord_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<(char, char)>, b: Seq<(char, char)>) {
        lemma_ranges_lt_eq_vec_ord(a, b);
        lemma_ranges_lt_eq_vec_ord(b, a);
        <Vec<CharRange> as VerifiedOrd>::lemma_ord_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let ord = self.inner.verified_cmp(&other.inner);
        proof {
            assert(self.model() == self.inner.model());
            assert(other.model() == other.inner.model());
            lemma_ranges_lt_eq_vec_ord(self.model(), other.model());
            lemma_ranges_lt_eq_vec_ord(other.model(), self.model());
        }
        ord
    }
}

impl CharSet {
    /// Type invariant inherited from `self.inner` enforcing canonical non-empty
    /// strictly separated ranges.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_canonical_ranges(self.inner.model())
    }

    /// Expose the carried canonical-ranges invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            spec_canonical_ranges(self.model()),
            self.model().len() <= MAX_CHAR_SET_RANGES as int,
    {
        use_type_invariant(self);
        lemma_strictly_separated_len_bound(self.model());
    }

    /// Logical Unicode scalar membership predicate.
    pub open spec fn spec_contains(self, c: char) -> bool {
        spec_ranges_contains(self.model(), c)
    }

    /// Logical predicate holding iff `self` covers every Unicode scalar.
    pub open spec fn spec_is_full(self) -> bool {
        forall|c: char| self.spec_contains(c)
    }

    /// Construct a `CharSet` directly from an already-canonical range vector
    /// via Layer 1 `Refined::try_new` with zero allocation (`ARC-L2-01`).
    ///
    /// # Errors
    ///
    /// - Returns [`CharSetError::Empty`] if `ranges` is empty.
    /// - Returns [`CharSetError::NotStrictlySeparated`] naming the first
    ///   offending index `>= 1` if any adjacent pair is unsorted, overlapping,
    ///   immediately adjacent (including `U+D7FF`/`U+E000`), or follows
    ///   `char::MAX`.
    #[inline]
    pub fn try_new(ranges: Vec<CharRange>) -> (res: Result<Self, CharSetError>)
        ensures
            res.is_ok() <==> spec_canonical_ranges(ranges.model()),
            match res {
                Ok(cs) => cs.model() == ranges.model() && spec_canonical_ranges(cs.model()),
                Err(CharSetError::Empty) => ranges.model().len() == 0,
                Err(CharSetError::NotStrictlySeparated { index }) => ranges.model().len() >= 1
                    && index as int == spec_first_unseparated(ranges.model(), 1)
                    && !spec_canonical_ranges(ranges.model()),
            },
    {
        let ghost raw_m = ranges.model();
        match Refined::<Vec<CharRange>, CanonicalCharRanges>::try_new(ranges) {
            Ok(inner) => {
                proof {
                    assert(CanonicalCharRanges::spec_carried(inner.model()));
                    assert(spec_canonical_ranges(inner.model()));
                }
                Ok(Self { inner })
            },
            Err(err) => {
                proof {
                    if !StrictlySeparatedRanges::spec_admits(raw_m) {
                        assert(err.model() == SpecCharSetError::NotStrictlySeparated {
                            index: spec_first_unseparated(raw_m, 1),
                        });
                    } else {
                        lemma_strictly_separated_len_bound(raw_m);
                        assert(raw_m.len() <= 556_032);
                        assert(!<LenItems<1, 556_032> as SpecRule<Vec<CharRange>>>::spec_admits(
                            raw_m,
                        ));
                        assert(raw_m.len() == 0);
                        assert(err.model() == SpecCharSetError::Empty);
                    }
                }
                Err(err)
            },
        }
    }

    /// Construct a canonical `CharSet` directly from a statically proved
    /// canonical range vector (`spec_canonical_ranges`).
    #[inline]
    #[must_use]
    pub(crate) const fn from_proven_ranges(ranges: Vec<CharRange>) -> (out: Self)
        requires
            spec_canonical_ranges(ranges.model()),
        ensures
            out.model() == ranges.model(),
            spec_canonical_ranges(out.model()),
    {
        proof {
            lemma_canonical_eq_carried(ranges.model());
        }
        Self { inner: Refined::<Vec<CharRange>, CanonicalCharRanges>::from_proven(ranges) }
    }

    /// Construct a `CharSet` containing exactly one [`CharRange`].
    #[inline]
    #[must_use]
    pub fn from_range(range: CharRange) -> (out: Self)
        ensures
            out.model() == seq![range.model()],
            spec_canonical_ranges(out.model()),
            forall|c: char| #[trigger]
                out.spec_contains(c) <==> CharRange::spec_contains(range.model(), c),
    {
        let mut ranges: Vec<CharRange> = Vec::new();
        let ghost empty_seq = ranges@;
        let ghost empty_m = ranges.model();
        proof {
            range.lemma_wf();
        }
        ranges.push(range);
        proof {
            lemma_vec_model_push(empty_seq, ranges@, range);
            assert(ranges.model() =~= spec_range_slice_model(ranges@));
            assert(empty_m =~= spec_range_slice_model(empty_seq));
            lemma_push_first_range(empty_m, ranges.model(), range.model());
            assert(ranges.model() =~= seq![range.model()]);
            lemma_canonical_eq_carried(ranges.model());
        }
        Self { inner: Refined::<Vec<CharRange>, CanonicalCharRanges>::from_proven(ranges) }
    }

    /// Construct a singleton `CharSet` admitting only scalar `c` (`[c..=c]`).
    #[inline]
    #[must_use]
    pub fn single(c: char) -> (out: Self)
        ensures
            out.model() == seq![(c, c)],
            spec_canonical_ranges(out.model()),
            forall|x: char| #[trigger] out.spec_contains(x) <==> x == c,
    {
        Self::from_range(CharRange::single(c))
    }

    /// Construct the full `CharSet` covering every Unicode scalar
    /// (`'\0'..=char::MAX`).
    #[inline]
    #[must_use]
    pub fn full() -> (out: Self)
        ensures
            out.model() == seq![('\0', '\u{10FFFF}')],
            spec_canonical_ranges(out.model()),
            out.spec_is_full(),
    {
        Self::from_range(CharRange::full())
    }

    /// Canonicalize an arbitrary slice of [`CharRange`]s (unsorted, duplicate,
    /// overlapping, or surrogate-adjacent) into a canonical [`CharSet`],
    /// returning `None` iff `ranges` is empty (`VS-SELF-01`, `ARC-L2-01`).
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves ranges.len() >= 1 and 1 <= i < ranges.len()"
    )]
    #[must_use]
    pub fn from_ranges(ranges: &[CharRange]) -> (out: Option<Self>)
        ensures
            match out {
                Some(cs) => ranges@.len() >= 1 && spec_canonical_ranges(cs.model()) && (forall|
                    c: char,
                | #[trigger]
                    cs.spec_contains(c) <==> spec_ranges_contains(
                        spec_range_slice_model(ranges@),
                        c,
                    )),
                None => ranges@.len() == 0,
            },
    {
        let len = ranges.len();
        if len == 0 {
            return None;
        }
        let ghost all_m = spec_range_slice_model(ranges@);
        let mut acc = Self::from_range(ranges[0]);
        proof {
            assert(all_m.take(1) =~= seq![ranges@[0].model()]);
            assert forall|c: char| #[trigger]
                acc.spec_contains(c) <==> spec_ranges_contains(all_m.take(1), c) by {
                if spec_ranges_contains(all_m.take(1), c) {
                    let idx = choose|k: int|
                        0 <= k < 1 && CharRange::spec_contains(#[trigger] all_m.take(1)[k], c);
                    assert(idx == 0);
                }
                if acc.spec_contains(c) {
                    lemma_ranges_contains_at(all_m.take(1), 0, c);
                }
            };
        }
        let mut i: usize = 1;
        while i < len
            invariant
                len == ranges@.len(),
                all_m == spec_range_slice_model(ranges@),
                1 <= i <= len,
                spec_canonical_ranges(acc.model()),
                forall|c: char| #[trigger]
                    acc.spec_contains(c) <==> spec_ranges_contains(all_m.take(i as int), c),
            decreases len - i,
        {
            let ghost prev_acc = acc;
            let next_range = Self::from_range(ranges[i]);
            acc = acc.union(&next_range);
            proof {
                lemma_take_step_contains(all_m, i as int);
                assert forall|c: char| #[trigger]
                    acc.spec_contains(c) <==> spec_ranges_contains(all_m.take(i + 1), c) by {
                    assert(prev_acc.spec_contains(c) <==> spec_ranges_contains(
                        all_m.take(i as int),
                        c,
                    ));
                    assert(all_m[i as int] == ranges@[i as int].model());
                    assert(spec_ranges_contains(all_m.take(i + 1), c) <==> (spec_ranges_contains(
                        all_m.take(i as int),
                        c,
                    ) || CharRange::spec_contains(all_m[i as int], c)));
                };
            }
            i += 1;
        }
        proof {
            assert(all_m.take(len as int) =~= all_m);
        }
        Some(acc)
    }

    /// Borrow the canonical slice of strictly separated [`CharRange`]s.
    #[inline]
    #[must_use]
    pub const fn as_ranges(&self) -> (s: &[CharRange])
        ensures
            spec_range_slice_model(s@) == self.model(),
            s@.len() == self.model().len(),
            s@.len() >= 1,
            spec_canonical_ranges(self.model()),
    {
        proof {
            use_type_invariant(self);
        }
        let v = self.inner.as_inner();
        let s = v.as_slice();
        proof {
            assert(spec_range_slice_model(s@) =~= v.model());
        }
        s
    }

    /// Borrow the first (lowest) canonical [`CharRange`] (total, panic-free).
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves as_ranges().len() >= 1 from CanonicalCharRanges"
    )]
    #[inline]
    #[must_use]
    pub const fn first_range(&self) -> (r: &CharRange)
        ensures
            self.model().len() >= 1,
            r.model() == self.model()[0],
            spec_canonical_ranges(self.model()),
    {
        &self.as_ranges()[0]
    }

    /// Borrow the last (highest) canonical [`CharRange`] (total, panic-free).
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves as_ranges().len() >= 1 from CanonicalCharRanges"
    )]
    #[inline]
    #[must_use]
    pub const fn last_range(&self) -> (r: &CharRange)
        ensures
            self.model().len() >= 1,
            r.model() == self.model().last(),
            spec_canonical_ranges(self.model()),
    {
        let ranges = self.as_ranges();
        &ranges[ranges.len() - 1]
    }

    /// Exact `O(log n)` Unicode scalar membership test.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::branches_sharing_code,
        clippy::indexing_slicing,
        clippy::integer_division,
        clippy::integer_division_remainder_used,
        reason = "Verus proves 0 <= lo <= mid < hi <= ranges.len(), integer floor midpoint is exact, and Verus erases proof blocks"
    )]
    #[must_use]
    pub const fn contains(&self, c: char) -> (ok: bool)
        ensures
            ok <==> self.spec_contains(c),
    {
        let ranges = self.as_ranges();
        let ghost rs = self.model();
        let mut lo: usize = 0;
        let mut hi: usize = ranges.len();
        while lo < hi
            invariant
                rs == self.model(),
                rs == spec_range_slice_model(ranges@),
                spec_canonical_ranges(rs),
                0 <= lo <= hi <= ranges@.len(),
                forall|k: int| 0 <= k < lo ==> (#[trigger] rs[k]).1 < c,
                forall|k: int| hi <= k < rs.len() ==> c < (#[trigger] rs[k]).0,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let r = ranges[mid];
            if c < *r.lo() {
                proof {
                    assert forall|k: int| mid as int <= k < rs.len() implies c < (
                    #[trigger] rs[k]).0 by {
                        if k == mid as int {
                            assert(rs[k] == r.model());
                        } else if k < hi as int {
                            lemma_canonical_ordered(rs, mid as int, k);
                        }
                    };
                }
                hi = mid;
            } else if c > *r.hi() {
                proof {
                    assert forall|k: int| 0 <= k < (mid + 1) as int implies (#[trigger] rs[k]).1
                        < c by {
                        if k == mid as int {
                            assert(rs[k] == r.model());
                        } else if k >= lo as int {
                            lemma_canonical_ordered(rs, k, mid as int);
                        }
                    };
                }
                lo = mid + 1;
            } else {
                proof {
                    assert(CharRange::spec_contains(rs[mid as int], c));
                    lemma_ranges_contains_at(rs, mid as int, c);
                }
                return true;
            }
        }
        proof {
            if spec_ranges_contains(rs, c) {
                let idx = choose|k: int|
                    0 <= k < rs.len() && CharRange::spec_contains(#[trigger] rs[k], c);
                if idx < lo as int {
                    assert(rs[idx].1 < c);
                } else {
                    assert(c < rs[idx].0);
                }
                assert(false);
            }
        }
        false
    }

    /// Exact, canonical, confluent set union (`VS-SELF-01`, `ARC-L2-01`).
    ///
    /// Automatically merges overlapping and immediately adjacent ranges,
    /// including `U+D7FF` and `U+E000` across the UTF-16 surrogate gap.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::branches_sharing_code,
        clippy::too_many_lines,
        reason = "Verus proves i < lhs_len, j < rhs_len, erases proof blocks to unit, and inline invariants expand line count"
    )]
    #[must_use]
    pub fn union(&self, other: &Self) -> (out: Self)
        ensures
            spec_canonical_ranges(out.model()),
            forall|c: char| #[trigger]
                out.spec_contains(c) <==> (self.spec_contains(c) || other.spec_contains(c)),
    {
        let lhs = self.as_ranges();
        let rhs = other.as_ranges();
        let lhs_len = lhs.len();
        let rhs_len = rhs.len();
        let ghost lhs_m = self.model();
        let ghost rhs_m = other.model();
        let mut out: Vec<CharRange> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < lhs_len || j < rhs_len
            invariant
                lhs_len == lhs@.len(),
                rhs_len == rhs@.len(),
                lhs_m == self.model(),
                rhs_m == other.model(),
                lhs_m == spec_range_slice_model(lhs@),
                rhs_m == spec_range_slice_model(rhs@),
                spec_canonical_ranges(lhs_m),
                spec_canonical_ranges(rhs_m),
                0 <= i <= lhs_len,
                0 <= j <= rhs_len,
                (i == 0 && j == 0) ==> out.model().len() == 0,
                (i > 0 || j > 0) ==> spec_canonical_ranges(out.model()),
                (i > 0 || j > 0) && i < lhs_len ==> out.model().last().0 <= lhs_m[i as int].0,
                (i > 0 || j > 0) && j < rhs_len ==> out.model().last().0 <= rhs_m[j as int].0,
                forall|c: char| #[trigger]
                    spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(
                        lhs_m.take(i as int),
                        c,
                    ) || spec_ranges_contains(rhs_m.take(j as int), c)),
            decreases (lhs_len - i) + (rhs_len - j),
        {
            let take_lhs = if i < lhs_len && j < rhs_len {
                *lhs[i].lo() <= *rhs[j].lo()
            } else {
                i < lhs_len
            };
            let ghost prev_i = i as int;
            let ghost prev_j = j as int;
            let ghost old_out = out.model();
            if take_lhs {
                let range = lhs[i];
                push_or_merge_range(&mut out, range);
                i += 1;
                proof {
                    if i < lhs_len {
                        lemma_canonical_ordered(lhs_m, prev_i, i as int);
                    }
                    lemma_take_step_contains(lhs_m, prev_i);
                    assert forall|c: char| #[trigger]
                        spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(
                            lhs_m.take(i as int),
                            c,
                        ) || spec_ranges_contains(rhs_m.take(j as int), c)) by {
                        assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(
                            lhs_m.take(prev_i),
                            c,
                        ) || spec_ranges_contains(rhs_m.take(j as int), c)));
                        assert(range.model() == lhs_m[prev_i]);
                        assert(spec_ranges_contains(lhs_m.take(prev_i + 1), c) <==> (
                        spec_ranges_contains(lhs_m.take(prev_i), c) || CharRange::spec_contains(
                            lhs_m[prev_i],
                            c,
                        )));
                    };
                }
                ;
            } else {
                let range = rhs[j];
                push_or_merge_range(&mut out, range);
                j += 1;
                proof {
                    if j < rhs_len {
                        lemma_canonical_ordered(rhs_m, prev_j, j as int);
                    }
                    lemma_take_step_contains(rhs_m, prev_j);
                    assert forall|c: char| #[trigger]
                        spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(
                            lhs_m.take(i as int),
                            c,
                        ) || spec_ranges_contains(rhs_m.take(j as int), c)) by {
                        assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(
                            lhs_m.take(i as int),
                            c,
                        ) || spec_ranges_contains(rhs_m.take(prev_j), c)));
                        assert(range.model() == rhs_m[prev_j]);
                        assert(spec_ranges_contains(rhs_m.take(prev_j + 1), c) <==> (
                        spec_ranges_contains(rhs_m.take(prev_j), c) || CharRange::spec_contains(
                            rhs_m[prev_j],
                            c,
                        )));
                    };
                }
                ;
            }
        }
        proof {
            assert(lhs_m.take(lhs_len as int) =~= lhs_m);
            assert(rhs_m.take(rhs_len as int) =~= rhs_m);
            lemma_canonical_eq_carried(out.model());
        }
        Self { inner: Refined::<Vec<CharRange>, CanonicalCharRanges>::from_proven(out) }
    }

    /// Exact, canonical, confluent set intersection (`VS-SELF-01`, `ARC-L2-01`).
    ///
    /// Returns `None` iff `self` and `other` are disjoint.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::branches_sharing_code,
        clippy::too_many_lines,
        reason = "Verus proves i < a_len, j < b_len, erases proof blocks to unit, and inline invariants expand line count"
    )]
    #[must_use]
    pub fn intersection(&self, other: &Self) -> (out: Option<Self>)
        ensures
            match out {
                Some(cs) => spec_canonical_ranges(cs.model()) && (forall|c: char| #[trigger]
                    cs.spec_contains(c) <==> (self.spec_contains(c) && other.spec_contains(c))),
                None => forall|c: char| !(self.spec_contains(c) && other.spec_contains(c)),
            },
    {
        let a = self.as_ranges();
        let b = other.as_ranges();
        let a_len = a.len();
        let b_len = b.len();
        let ghost a_m = self.model();
        let ghost b_m = other.model();
        let mut out: Vec<CharRange> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        proof {
            assert(a_m.skip(0) =~= a_m);
            assert(b_m.skip(0) =~= b_m);
        }
        while i < a_len && j < b_len
            invariant
                a_len == a@.len(),
                b_len == b@.len(),
                a_m == self.model(),
                b_m == other.model(),
                a_m == spec_range_slice_model(a@),
                b_m == spec_range_slice_model(b@),
                spec_canonical_ranges(a_m),
                spec_canonical_ranges(b_m),
                0 <= i <= a_len,
                0 <= j <= b_len,
                out.model().len() > 0 ==> spec_canonical_ranges(out.model()),
                out.model().len() > 0 && i < a_len && j < b_len ==> (spec_strictly_separated(
                    out.model().last().1,
                    a_m[i as int].0,
                ) || spec_strictly_separated(out.model().last().1, b_m[j as int].0)),
                forall|c: char| #[trigger]
                    spec_ranges_contains(out.model(), c) || (spec_ranges_contains(
                        a_m.skip(i as int),
                        c,
                    ) && spec_ranges_contains(b_m.skip(j as int), c)) <==> (spec_ranges_contains(
                        a_m,
                        c,
                    ) && spec_ranges_contains(b_m, c)),
            decreases (a_len - i) + (b_len - j),
        {
            let r_a = a[i];
            let r_b = b[j];
            let ghost prev_i = i as int;
            let ghost prev_j = j as int;
            let ghost old_out = out.model();
            let inter = r_a.intersect(&r_b);
            if let Some(overlap) = inter {
                proof {
                    if old_out.len() > 0 {
                        if spec_strictly_separated(old_out.last().1, a_m[prev_i].0) {
                            lemma_strictly_separated_weaken(
                                old_out.last().1,
                                old_out.last().1,
                                a_m[prev_i].0,
                                overlap.model().0,
                            );
                        } else {
                            lemma_strictly_separated_weaken(
                                old_out.last().1,
                                old_out.last().1,
                                b_m[prev_j].0,
                                overlap.model().0,
                            );
                        }
                    }
                }
                push_strictly_separated(&mut out, overlap);
            }
            proof {
                assert forall|c: char| #[trigger]
                    spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(old_out, c) || (
                    CharRange::spec_contains(a_m[prev_i], c) && CharRange::spec_contains(
                        b_m[prev_j],
                        c,
                    ))) by {
                    match inter {
                        Some(overlap) => {
                            assert(CharRange::spec_contains(overlap.model(), c) <==> (
                            CharRange::spec_contains(r_a.model(), c) && CharRange::spec_contains(
                                r_b.model(),
                                c,
                            )));
                        },
                        None => {
                            assert(out.model() == old_out);
                        },
                    }
                };
            }
            if *r_a.hi() <= *r_b.hi() {
                i += 1;
                proof {
                    if out.model().len() > 0 && i < a_len {
                        if inter.is_some() {
                            assert(out.model().last().1 == a_m[prev_i].1);
                            assert(spec_strictly_separated(a_m[prev_i].1, a_m[i as int].0));
                        } else if spec_strictly_separated(old_out.last().1, a_m[prev_i].0) {
                            lemma_canonical_ordered(a_m, prev_i, i as int);
                            lemma_strictly_separated_weaken(
                                old_out.last().1,
                                old_out.last().1,
                                a_m[prev_i].0,
                                a_m[i as int].0,
                            );
                        }
                    }
                    lemma_intersect_step_a(a_m, b_m, old_out, out.model(), prev_i, prev_j);
                }
                ;
            } else {
                j += 1;
                proof {
                    if out.model().len() > 0 && j < b_len {
                        if inter.is_some() {
                            assert(out.model().last().1 == b_m[prev_j].1);
                            assert(spec_strictly_separated(b_m[prev_j].1, b_m[j as int].0));
                        } else if spec_strictly_separated(old_out.last().1, b_m[prev_j].0) {
                            lemma_canonical_ordered(b_m, prev_j, j as int);
                            lemma_strictly_separated_weaken(
                                old_out.last().1,
                                old_out.last().1,
                                b_m[prev_j].0,
                                b_m[j as int].0,
                            );
                        }
                    }
                    lemma_intersect_step_b(a_m, b_m, old_out, out.model(), prev_i, prev_j);
                }
                ;
            }
        }
        proof {
            assert forall|c: char| #[trigger]
                spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(a_m, c)
                    && spec_ranges_contains(b_m, c)) by {
                assert(spec_ranges_contains(out.model(), c) || (spec_ranges_contains(
                    a_m.skip(i as int),
                    c,
                ) && spec_ranges_contains(b_m.skip(j as int), c)) <==> (spec_ranges_contains(a_m, c)
                    && spec_ranges_contains(b_m, c)));
                assert(a_m.skip(i as int).len() == 0 || b_m.skip(j as int).len() == 0);
            };
        }
        if out.is_empty() {
            proof {
                assert forall|c: char| !(self.spec_contains(c) && other.spec_contains(c)) by {
                    assert(spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(a_m, c)
                        && spec_ranges_contains(b_m, c)));
                };
            }
            None
        } else {
            proof {
                lemma_canonical_eq_carried(out.model());
            }
            Some(Self { inner: Refined::<Vec<CharRange>, CanonicalCharRanges>::from_proven(out) })
        }
    }

    /// Exact, canonical, confluent set difference `self \ other` (`VS-SELF-01`,
    /// `ARC-L2-01`).
    ///
    /// Cleanly handles the `U+D7FF`/`U+E000` surrogate gap as well as the `'\0'`
    /// and `char::MAX` boundaries. Returns `None` iff `self` is a subset of
    /// `other`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::branches_sharing_code,
        clippy::indexing_slicing,
        reason = "Verus proves i < a_len, j <= b.len(), all bounds on endpoints, and erases proof blocks"
    )]
    #[must_use]
    pub fn difference(&self, other: &Self) -> (out: Option<Self>)
        ensures
            match out {
                Some(cs) => spec_canonical_ranges(cs.model()) && (forall|c: char| #[trigger]
                    cs.spec_contains(c) <==> (self.spec_contains(c) && !other.spec_contains(c))),
                None => forall|c: char| self.spec_contains(c) ==> other.spec_contains(c),
            },
    {
        let a = self.as_ranges();
        let b = other.as_ranges();
        let a_len = a.len();
        let ghost a_m = self.model();
        let ghost b_m = other.model();
        let mut out: Vec<CharRange> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;

        while i < a_len
            invariant
                a_len == a@.len(),
                a_m == self.model(),
                b_m == other.model(),
                a_m == spec_range_slice_model(a@),
                b_m == spec_range_slice_model(b@),
                spec_canonical_ranges(a_m),
                spec_canonical_ranges(b_m),
                0 <= i <= a_len,
                0 <= j <= b@.len(),
                out.model().len() > 0 ==> spec_canonical_ranges(out.model()),
                out.model().len() > 0 && i < a_len ==> spec_strictly_separated(
                    out.model().last().1,
                    a_m[i as int].0,
                ),
                j > 0 && i < a_len ==> b_m[j - 1].1 < a_m[i as int].0,
                forall|c: char| #[trigger]
                    spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(
                        a_m.take(i as int),
                        c,
                    ) && !spec_ranges_contains(b_m, c)),
            decreases a_len - i,
        {
            let r_a = a[i];
            let ghost prev_i = i as int;
            let ghost old_out = out.model();
            subtract_range(r_a, b, &mut j, &mut out);
            i += 1;
            proof {
                if i < a_len {
                    lemma_canonical_ordered(a_m, prev_i, i as int);
                    if out.model().len() > 0 {
                        lemma_strictly_separated_weaken(
                            out.model().last().1,
                            a_m[prev_i].1,
                            a_m[i as int].0,
                            a_m[i as int].0,
                        );
                    }
                }
                lemma_take_step_contains(a_m, prev_i);
                assert forall|c: char| #[trigger]
                    spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(
                        a_m.take(i as int),
                        c,
                    ) && !spec_ranges_contains(b_m, c)) by {
                    assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(
                        a_m.take(prev_i),
                        c,
                    ) && !spec_ranges_contains(b_m, c)));
                    assert(r_a.model() == a_m[prev_i]);
                    assert(spec_ranges_contains(a_m.take(prev_i + 1), c) <==> (spec_ranges_contains(
                        a_m.take(prev_i),
                        c,
                    ) || CharRange::spec_contains(a_m[prev_i], c)));
                };
            }
            ;
        }

        proof {
            assert(a_m.take(a_len as int) =~= a_m);
        }
        if out.is_empty() {
            proof {
                assert forall|c: char| self.spec_contains(c) implies other.spec_contains(c) by {
                    assert(spec_ranges_contains(out.model(), c) <==> (spec_ranges_contains(a_m, c)
                        && !spec_ranges_contains(b_m, c)));
                };
            }
            None
        } else {
            proof {
                lemma_canonical_eq_carried(out.model());
            }
            Some(Self { inner: Refined::<Vec<CharRange>, CanonicalCharRanges>::from_proven(out) })
        }
    }

    /// Exact, canonical set complement over the Unicode scalar universe
    /// (`['\0'..=char::MAX] \ self`).
    ///
    /// Returns `None` iff `self` already contains every Unicode scalar.
    #[inline]
    #[must_use]
    pub fn complement(&self) -> (out: Option<Self>)
        ensures
            match out {
                Some(cs) => spec_canonical_ranges(cs.model()) && (forall|c: char| #[trigger]
                    cs.spec_contains(c) <==> !self.spec_contains(c)),
                None => self.spec_is_full(),
            },
    {
        Self::full().difference(self)
    }

    /// Test whether every scalar in `self` is also contained in `other`.
    #[inline]
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> (ok: bool)
        ensures
            ok <==> (forall|c: char| self.spec_contains(c) ==> other.spec_contains(c)),
    {
        let diff = self.difference(other);
        proof {
            if let Some(cs) = &diff {
                let witness = cs.model()[0].0;
                lemma_ranges_contains_at(cs.model(), 0, witness);
                assert(cs.spec_contains(witness));
                assert(self.spec_contains(witness) && !other.spec_contains(witness));
            }
        }
        diff.is_none()
    }

    /// Exact, panic-free `O(1)` complement witness returning the smallest
    /// Unicode scalar not in `self` (`VS-SELF-01`, `ARC-L2-01`).
    ///
    /// Returns `None` iff `self` covers the entire Unicode scalar universe
    /// `['\0'..=char::MAX]`; otherwise returns the least Unicode scalar `c`
    /// such that `!self.spec_contains(c)` (cleanly crossing `U+D7FF -> U+E000`
    /// when the first range is `['\0'..='\u{D7FF}']`).
    #[expect(
        clippy::single_match_else,
        reason = "Verus verifies explicit Option match with branch-local proof blocks"
    )]
    #[must_use]
    pub const fn complement_sample(&self) -> (sample: Option<char>)
        ensures
            match sample {
                Some(c) => !self.spec_contains(c) && (forall|x: char|
                    x < c ==> self.spec_contains(x)),
                None => self.spec_is_full(),
            },
    {
        let first = self.first_range();
        let ghost rs = self.model();
        if *first.lo() > '\0' {
            proof {
                if spec_ranges_contains(rs, '\0') {
                    lemma_canonical_min_lower_bound(rs, '\0');
                    assert(false);
                }
                assert forall|x: char| x < '\0' implies self.spec_contains(x) by {
                    char_is_scalar(x);
                };
            }
            return Some('\0');
        }
        match char_succ(*first.hi()) {
            Some(s) => {
                proof {
                    lemma_char_succ_exact(rs[0].1);
                    if spec_ranges_contains(rs, s) {
                        let idx = choose|i: int|
                            0 <= i < rs.len() && CharRange::spec_contains(#[trigger] rs[i], s);
                        if idx > 1 {
                            lemma_canonical_ordered(rs, 1, idx);
                        }
                        if idx >= 1 {
                            assert(spec_strictly_separated(rs[0].1, rs[1].0));
                        }
                        assert(false);
                    }
                    assert forall|x: char| x < s implies self.spec_contains(x) by {
                        char_is_scalar(x);
                        assert(x <= rs[0].1);
                        lemma_ranges_contains_at(rs, 0, x);
                    };
                }
                Some(s)
            },
            None => {
                proof {
                    assert forall|c: char| self.spec_contains(c) by {
                        char_is_scalar(c);
                        lemma_ranges_contains_at(rs, 0, c);
                    };
                }
                None
            },
        }
    }
}

/// Extensionality of canonical `CharSet`: two `CharSet`s with identical scalar
/// membership have identical canonical models (`VS-SELF-01`, `ARC-L2-01`).
pub proof fn lemma_charset_extensional(tracked a: &CharSet, tracked b: &CharSet)
    requires
        forall|c: char| a.spec_contains(c) <==> b.spec_contains(c),
    ensures
        a.model() == b.model(),
{
    a.lemma_wf();
    b.lemma_wf();
    assert forall|c: char|
        spec_ranges_contains(a.model(), c) <==> spec_ranges_contains(b.model(), c) by {
        assert(a.spec_contains(c) == spec_ranges_contains(a.model(), c));
        assert(b.spec_contains(c) == spec_ranges_contains(b.model(), c));
    };
    lemma_canonical_unique(a.model(), b.model());
}

} // verus!
impl Display for CharSet {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("[")?;
        for (index, range) in self.as_ranges().iter().enumerate() {
            if index > 0 {
                f.write_str(", ")?;
            }
            let lo = *range.lo();
            let hi = *range.hi();
            write!(f, "'{}'", lo.escape_debug())?;
            if lo != hi {
                write!(f, "-'{}'", hi.escape_debug())?;
            }
        }
        f.write_str("]")
    }
}

impl Display for NotStrictlySeparatedError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "character range at index {} is not strictly separated from the preceding range",
            self.index
        )
    }
}

impl core::error::Error for NotStrictlySeparatedError {}

impl Display for CharSetError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("character set must contain at least one range"),
            Self::NotStrictlySeparated { index } => write!(
                f,
                "character range at index {index} is not strictly separated from the preceding range"
            ),
        }
    }
}

impl core::error::Error for CharSetError {}

#[cfg(any(test, verus_only))]
verus! {

/// Proof witness: `CharSet::union` merges across the `U+D7FF`/`U+E000`
/// surrogate gap and is confluent (`a ∪ b` and `b ∪ a` yield the exact same
/// canonical sequence `[('\u{D700}', '\u{E0FF}')]`).
fn witness_surrogate_gap_union_confluent() -> (out: (CharSet, CharSet))
    ensures
        out.0.model() == out.1.model(),
        out.0.model() == seq![('\u{D700}', '\u{E0FF}')],
        out.0.spec_contains('\u{D7FF}'),
        out.0.spec_contains('\u{E000}'),
{
    let a = CharSet::from_range(CharRange::from_proven('\u{D700}', '\u{D7FF}'));
    let b = CharSet::from_range(CharRange::from_proven('\u{E000}', '\u{E0FF}'));
    let ab = a.union(&b);
    let ba = b.union(&a);
    proof {
        lemma_charset_extensional(&ab, &ba);
        let target: Seq<(char, char)> = seq![('\u{D700}', '\u{E0FF}')];
        assert(spec_canonical_ranges(target));
        assert forall|c: char| ab.spec_contains(c) <==> spec_ranges_contains(target, c) by {
            char_is_scalar(c);
            if spec_ranges_contains(target, c) {
                let idx = choose|k: int|
                    0 <= k < target.len() && CharRange::spec_contains(#[trigger] target[k], c);
                assert(idx == 0);
            }
            if ab.spec_contains(c) {
                lemma_ranges_contains_at(target, 0, c);
            }
        };
        lemma_canonical_unique(ab.model(), target);
    }
    (ab, ba)
}

/// Proof witness: `CharSet::try_new` rejects a range after `char::MAX`, and
/// `CharSet::full().complement_sample()` returns `None`.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
)]
fn witness_u10ffff_boundary_and_full_complement() -> (out: (
    Result<CharSet, CharSetError>,
    Option<char>,
))
    ensures
        out.0 == Err(CharSetError::NotStrictlySeparated { index: 1 }),
        out.1.is_none(),
{
    let mut invalid: Vec<CharRange> = Vec::new();
    invalid.push(CharRange::from_proven('\u{FFFE}', '\u{10FFFF}'));
    invalid.push(CharRange::single('\u{10FFFF}'));
    proof {
        assert(invalid.model().len() == 2);
        assert(invalid.model()[0] == ('\u{FFFE}', '\u{10FFFF}'));
        assert(invalid.model()[1] == ('\u{10FFFF}', '\u{10FFFF}'));
        assert(!spec_strictly_separated(invalid.model()[0].1, invalid.model()[1].0));
        assert(spec_first_unseparated(invalid.model(), 1) == 1);
    }
    let rejected = CharSet::try_new(invalid);
    let sample = CharSet::full().complement_sample();
    (rejected, sample)
}

/// Proof witness: `intersection` commutes, `difference` splits cleanly across
/// the `U+D7FF`/`U+E000` surrogate gap, and `complement_sample` returns the
/// exact least non-member scalar across the surrogate gap (`'\u{E000}'`).
fn witness_set_algebra_laws() -> (out: (
    Option<CharSet>,
    Option<CharSet>,
    Option<CharSet>,
    Option<char>,
))
    ensures
        out.0.is_some(),
        out.1.is_some(),
        out.0.model() == out.1.model(),
        out.2.is_some(),
        out.2.model() == Some(seq![('\u{D7F0}', '\u{D7FF}'), ('\u{E001}', '\u{E010}')]),
        out.3 == Some('\u{E000}'),
{
    let a = CharSet::from_range(CharRange::from_proven('a', 'm'));
    let b = CharSet::from_range(CharRange::from_proven('g', 'z'));
    let ab = a.intersection(&b);
    let ba = b.intersection(&a);
    proof {
        assert(a.spec_contains('g') && b.spec_contains('g'));
        match (&ab, &ba) {
            (Some(lhs), Some(rhs)) => lemma_charset_extensional(lhs, rhs),
            _ => assert(false),
        }
    }

    let bridge = CharSet::from_range(CharRange::from_proven('\u{D7F0}', '\u{E010}'));
    let cut = CharSet::single('\u{E000}');
    let diff = bridge.difference(&cut);
    proof {
        let target: Seq<(char, char)> = seq![('\u{D7F0}', '\u{D7FF}'), ('\u{E001}', '\u{E010}')];
        assert(spec_strictly_separated('\u{D7FF}', '\u{E001}'));
        assert(spec_canonical_ranges(target));
        assert(bridge.spec_contains('\u{D7FF}') && !cut.spec_contains('\u{D7FF}'));
        match &diff {
            Some(actual) => {
                assert forall|c: char|
                    actual.spec_contains(c) <==> spec_ranges_contains(target, c) by {
                    char_is_scalar(c);
                    if spec_ranges_contains(target, c) {
                        let idx = choose|k: int|
                            0 <= k < target.len() && CharRange::spec_contains(
                                #[trigger] target[k],
                                c,
                            );
                        assert(idx == 0 || idx == 1);
                    }
                    if actual.spec_contains(c) {
                        if c <= '\u{D7FF}' {
                            lemma_ranges_contains_at(target, 0, c);
                        } else {
                            lemma_ranges_contains_at(target, 1, c);
                        }
                    }
                };
                lemma_canonical_unique(actual.model(), target);
            },
            None => assert(false),
        }
    }

    let low_plane = CharSet::from_range(CharRange::from_proven('\0', '\u{D7FF}'));
    let sample = low_plane.complement_sample();
    proof {
        assert(!low_plane.spec_contains('\u{E000}'));
        match sample {
            Some(c) => {
                char_is_scalar(c);
                if c > '\u{E000}' {
                    assert(low_plane.spec_contains('\u{E000}'));
                    assert(false);
                }
                assert(c == '\u{E000}');
            },
            None => {
                assert(low_plane.spec_contains('\u{E000}'));
                assert(false);
            },
        }
    }

    (ab, ba, diff, sample)
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::cmp::Ordering;
    use core::mem::{align_of, size_of};

    use super::{
        CharSet, CharSetError, NotStrictlySeparatedError, StrictlySeparatedRanges,
        is_strictly_separated, witness_set_algebra_laws, witness_surrogate_gap_union_confluent,
        witness_u10ffff_boundary_and_full_complement,
    };
    use crate::algebra::char_range::CharRange;
    use crate::kernel::{Model, Rule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn assert_stable<T: Model + StableModel>() {}

    fn r(lo: char, hi: char) -> CharRange {
        CharRange::try_new(lo, hi).expect("valid test range")
    }

    #[test]
    fn layout_strict_separation_and_try_new_validation() {
        assert_stable::<CharSet>();
        assert_stable::<CharSetError>();
        assert_stable::<NotStrictlySeparatedError>();
        assert_eq!(size_of::<CharSet>(), size_of::<Vec<CharRange>>());
        assert_eq!(align_of::<CharSet>(), align_of::<Vec<CharRange>>());

        // Strict separation helper boundaries
        assert!(is_strictly_separated('a', 'c'));
        assert!(!is_strictly_separated('a', 'b'));
        assert!(!is_strictly_separated('b', 'a'));
        assert!(!is_strictly_separated('\u{D7FF}', '\u{E000}'));
        assert!(is_strictly_separated('\u{D7FF}', '\u{E001}'));
        assert!(!is_strictly_separated(char::MAX, char::MAX));

        // StrictlySeparatedRanges rule directly (including empty vec)
        assert_eq!(StrictlySeparatedRanges::refine(vec![]), Ok(vec![]));
        assert_eq!(
            StrictlySeparatedRanges::refine(vec![r('a', 'c'), r('e', 'g')]),
            Ok(vec![r('a', 'c'), r('e', 'g')])
        );
        let sep_err = StrictlySeparatedRanges::refine(vec![r('a', 'c'), r('d', 'f')])
            .expect_err("adjacent ranges must reject");
        assert_eq!(sep_err, NotStrictlySeparatedError { index: 1 });
        assert_eq!(
            sep_err.to_string(),
            "character range at index 1 is not strictly separated from the preceding range"
        );

        // CharSet::try_new error cases & Display
        let empty_err = CharSet::try_new(vec![]).expect_err("empty ranges must reject");
        assert_eq!(empty_err, CharSetError::Empty);
        assert_eq!(
            empty_err.to_string(),
            "character set must contain at least one range"
        );

        // Surrogate-gap adjacent ranges rejected
        let surr_err = CharSet::try_new(vec![r('\u{D700}', '\u{D7FF}'), r('\u{E000}', '\u{E0FF}')])
            .expect_err("surrogate-adjacent ranges must reject");
        assert_eq!(surr_err, CharSetError::NotStrictlySeparated { index: 1 });
        assert_eq!(
            surr_err.to_string(),
            "character range at index 1 is not strictly separated from the preceding range"
        );

        // Unsorted, overlapping, and post-char::MAX rejected at exact index
        assert_eq!(
            CharSet::try_new(vec![r('a', 'b'), r('f', 'h'), r('d', 'e')]),
            Err(CharSetError::NotStrictlySeparated { index: 2 })
        );
        assert_eq!(
            CharSet::try_new(vec![r('a', 'e'), r('c', 'g')]),
            Err(CharSetError::NotStrictlySeparated { index: 1 })
        );
        assert_eq!(
            witness_u10ffff_boundary_and_full_complement(),
            (Err(CharSetError::NotStrictlySeparated { index: 1 }), None)
        );

        // Valid canonical construction & accessors
        let cs = CharSet::try_new(vec![r('a', 'c'), r('f', 'h'), r('x', 'z')]).expect("valid");
        assert_eq!(cs.as_ranges(), &[r('a', 'c'), r('f', 'h'), r('x', 'z')]);
        assert_eq!(*cs.first_range(), r('a', 'c'));
        assert_eq!(*cs.last_range(), r('x', 'z'));
    }

    #[test]
    fn constructors_and_from_ranges_confluence() {
        assert_eq!(CharSet::from_ranges(&[]), None);

        let single = CharSet::single('m');
        assert_eq!(single.as_ranges(), &[r('m', 'm')]);
        assert!(!single.contains('l'));
        assert!(single.contains('m'));
        assert!(!single.contains('n'));

        let full = CharSet::full();
        assert_eq!(full.as_ranges(), &[CharRange::full()]);
        assert!(full.contains('\0'));
        assert!(full.contains('\u{D7FF}'));
        assert!(full.contains('\u{E000}'));
        assert!(full.contains(char::MAX));
        assert_eq!(full.complement(), None);
        assert_eq!(full.complement_sample(), None);

        // Unsorted, overlapping, duplicate, and surrogate-adjacent input ranges
        let canonical = CharSet::from_ranges(&[
            r('x', 'z'),
            r('\u{E000}', '\u{E005}'),
            r('a', 'c'),
            r('b', 'd'),
            r('\u{D7FA}', '\u{D7FF}'),
            r('e', 'f'),
            r('x', 'y'),
        ])
        .expect("non-empty");
        let reordered = CharSet::from_ranges(&[
            r('e', 'f'),
            r('x', 'z'),
            r('\u{D7FA}', '\u{D7FF}'),
            r('a', 'd'),
            r('\u{E000}', '\u{E005}'),
        ])
        .expect("non-empty");
        assert_eq!(canonical, reordered);
        assert_eq!(
            canonical.as_ranges(),
            &[r('a', 'f'), r('x', 'z'), r('\u{D7FA}', '\u{E005}')]
        );
    }

    #[test]
    fn contains_binary_search_all_branches() {
        let canonical = CharSet::try_new(vec![r('a', 'f'), r('x', 'z'), r('\u{D7FA}', '\u{E005}')])
            .expect("valid");

        assert!(!canonical.contains('`'));
        assert!(canonical.contains('a'));
        assert!(canonical.contains('d'));
        assert!(canonical.contains('f'));
        assert!(!canonical.contains('g'));
        assert!(!canonical.contains('w'));
        assert!(canonical.contains('x'));
        assert!(canonical.contains('z'));
        assert!(!canonical.contains('{'));
        assert!(canonical.contains('\u{D7FF}'));
        assert!(canonical.contains('\u{E000}'));
        assert!(!canonical.contains('\u{E006}'));
    }

    #[test]
    fn union_and_intersection_confluence() {
        let (ab, ba) = witness_surrogate_gap_union_confluent();
        assert_eq!(ab, ba);
        assert_eq!(ab.as_ranges(), &[r('\u{D700}', '\u{E0FF}')]);

        let (i1, i2, surr_diff, surr_sample) = witness_set_algebra_laws();
        assert_eq!(i1, i2);
        assert_eq!(i1.expect("non-empty").as_ranges(), &[r('g', 'm')]);
        assert_eq!(
            surr_diff.expect("non-empty").as_ranges(),
            &[r('\u{D7F0}', '\u{D7FF}'), r('\u{E001}', '\u{E010}')]
        );
        assert_eq!(surr_sample, Some('\u{E000}'));

        let s1 = CharSet::try_new(vec![r('a', 'c'), r('j', 'm'), r('x', 'z')]).expect("valid");
        let s2 = CharSet::try_new(vec![r('b', 'b'), r('e', 'f'), r('k', 'o')]).expect("valid");
        let u12 = s1.union(&s2);
        let u21 = s2.union(&s1);
        assert_eq!(u12, u21);
        assert_eq!(
            u12.as_ranges(),
            &[r('a', 'c'), r('e', 'f'), r('j', 'o'), r('x', 'z')]
        );

        let inter12 = s1.intersection(&s2).expect("overlap");
        let inter21 = s2.intersection(&s1).expect("overlap");
        assert_eq!(inter12, inter21);
        assert_eq!(inter12.as_ranges(), &[r('b', 'b'), r('k', 'm')]);

        let s3 = CharSet::try_new(vec![r('g', 'h'), r('p', 'r')]).expect("valid");
        assert_eq!(s1.intersection(&s3), None);
        assert_eq!(s3.intersection(&s1), None);

        let high = CharSet::from_range(r('m', 'z'));
        let low = CharSet::try_new(vec![r('a', 'c'), r('p', 'r')]).expect("valid");
        assert_eq!(
            high.intersection(&low).expect("overlap").as_ranges(),
            &[r('p', 'r')]
        );
    }

    #[test]
    fn difference_complement_and_subset_boundaries() {
        let s1 = CharSet::try_new(vec![r('a', 'c'), r('j', 'm'), r('x', 'z')]).expect("valid");
        let s2 = CharSet::try_new(vec![r('b', 'b'), r('e', 'f'), r('k', 'o')]).expect("valid");
        let u12 = s1.union(&s2);

        let d_s1_s2 = s1.difference(&s2).expect("non-empty");
        assert_eq!(
            d_s1_s2.as_ranges(),
            &[r('a', 'a'), r('c', 'c'), r('j', 'j'), r('x', 'z')]
        );
        assert_eq!(s1.difference(&u12), None);
        assert!(s1.is_subset_of(&u12));
        assert!(!u12.is_subset_of(&s1));

        let a_multi = CharSet::try_new(vec![r('d', 'g'), r('m', 'p')]).expect("valid");
        let b_cover = CharSet::try_new(vec![r('a', 'b'), r('d', 'h')]).expect("valid");
        assert_eq!(
            a_multi.difference(&b_cover).expect("non-empty").as_ranges(),
            &[r('m', 'p')]
        );

        let b_span = CharSet::from_range(r('f', 'n'));
        assert_eq!(
            a_multi.difference(&b_span).expect("non-empty").as_ranges(),
            &[r('d', 'e'), r('o', 'p')]
        );

        let full = CharSet::full();
        let no_zero = full.difference(&CharSet::single('\0')).expect("non-empty");
        assert_eq!(no_zero.as_ranges(), &[r('\u{1}', char::MAX)]);
        assert_eq!(no_zero.complement_sample(), Some('\0'));
        assert_eq!(no_zero.complement(), Some(CharSet::single('\0')));

        let no_max = full
            .difference(&CharSet::single(char::MAX))
            .expect("non-empty");
        assert_eq!(no_max.as_ranges(), &[r('\0', '\u{10FFFE}')]);
        assert_eq!(no_max.complement_sample(), Some(char::MAX));

        let surr_bridge = CharSet::from_range(r('\u{D7F0}', '\u{E010}'));
        let cut_d7ff = surr_bridge
            .difference(&CharSet::single('\u{D7FF}'))
            .expect("non-empty");
        assert_eq!(
            cut_d7ff.as_ranges(),
            &[r('\u{D7F0}', '\u{D7FE}'), r('\u{E000}', '\u{E010}')]
        );
    }

    #[test]
    fn clone_and_verified_clone_eq_ord() {
        let lo = CharSet::from_range(r('a', 'c'));
        let mid = CharSet::try_new(vec![r('a', 'c'), r('e', 'f')]).expect("valid");
        let hi = CharSet::from_range(r('b', 'c'));

        assert_eq!(lo.clone(), lo);
        assert_eq!(lo.verified_clone(), lo);
        assert!(lo.verified_eq(&lo));
        assert!(!lo.verified_eq(&mid));
        assert_eq!(lo.verified_cmp(&lo), Ordering::Equal);
        assert_eq!(lo.verified_cmp(&mid), Ordering::Less);
        assert_eq!(mid.verified_cmp(&lo), Ordering::Greater);
        assert_eq!(mid.verified_cmp(&hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(&mid), Ordering::Greater);
    }

    #[test]
    fn display_formats_singleton_ranges_multi_ranges_and_propagates_errors() {
        use alloc::string::ToString;
        use core::fmt::{self, Write as _};

        struct BudgetWriter {
            remaining: usize,
        }

        impl fmt::Write for BudgetWriter {
            fn write_str(&mut self, s: &str) -> fmt::Result {
                if s.len() > self.remaining {
                    return Err(fmt::Error);
                }
                self.remaining -= s.len();
                Ok(())
            }
        }

        let ident = CharSet::try_new(vec![r('_', '_'), r('a', 'z')]).expect("valid");
        let rendered = ident.to_string();
        assert_eq!(rendered, "['_', 'a'-'z']");

        let escaped = CharSet::single('\n');
        assert_eq!(escaped.to_string(), r"['\n']");

        for budget in 0..rendered.len() {
            let mut writer = BudgetWriter { remaining: budget };
            assert!(write!(writer, "{ident}").is_err());
        }
        let mut full_writer = BudgetWriter {
            remaining: rendered.len(),
        };
        write!(full_writer, "{ident}").expect("sufficient budget");
    }
}
