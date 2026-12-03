//! Layer 2 architectural spike witnesses (`SPIKE-03`: `VS-SELF-01`,
//! `VS-SELF-02`, `VS-SCH-01`, `ARC-L2-01`, `ARC-L2-02`).
//!
//! Proves with ZERO `admit`, `assume`, `external_body`, `assume_specification`,
//! `uninterp`, `axiom`, or `unsafe`:
//! 1. Verified `char_succ(c: char) -> Option<char>` handling the Unicode
//!    surrogate gap (`U+D7FF` -> `U+E000`) and maximum scalar boundary
//!    (`U+10FFFF` -> `None`), plus strict separation and merge predicates.
//! 2. Canonical `CharSet` (`Vec<(char, char)>` sorted, disjoint, non-adjacent
//!    across the surrogate gap), extensional-to-structural canonical uniqueness
//!    (`lemma_canonical_unique`), exact `contains`/`union`/`complement_sample`,
//!    and union confluence (`union(a, b) == union(b, a)`).
//! 3. Opaque recursive `BranchList` (`len >= 2`, strictly sorted, flat with
//!    respect to `BranchKind`, no `Schema::Empty` children) inside a sealed
//!    recursive `Schema` with tag-kind agreement (`I_repr = ∅`), recursive
//!    `Model`, recursive `VerifiedClone`, and recursive `VerifiedOrd`.
//! 4. `SchemaValue` and `SchemaRule::lemma_schema_exact` for concrete rules
//!    (`IntRangeRule<LO, HI>` and `SurrogateBridgeCharRule`) plus named
//!    overlap, disjoint, `Schema::Empty`, and recursive `BranchList` witnesses.

use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::trusted_std::char_from_u32;
use alloc::vec::Vec;
use core::cmp::Ordering;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{char_is_scalar, char_u32_cast, is_scalar};

verus! {

// ═════════════════════════════════════════════════════════════════════════════
// 1. Unicode Scalar Successor (`char_succ`) & Surrogate-Gap Separation
// ═════════════════════════════════════════════════════════════════════════════
/// Mathematical Unicode scalar successor (`ARC-L2-01`):
/// - `'\u{10FFFF}'` -> `None`
/// - `'\u{D7FF}'`   -> `Some('\u{E000}')` (bridges `0xD800..=0xDFFF`)
/// - other scalars  -> `Some((c as u32 + 1) as char)`
pub open spec fn spec_char_succ(c: char) -> Option<char> {
    let code = c as u32;
    if code == 0x10_FFFFu32 {
        None
    } else if code == 0xD7FFu32 {
        Some('\u{E000}')
    } else {
        Some(((code + 1) as u32) as char)
    }
}

/// Proves that `spec_char_succ(c)` is the exact order-theoretic least strict
/// upper bound in the Unicode scalar universe (no scalar falls between `c` and
/// its successor; `None` iff `c == '\u{10FFFF}'`).
pub proof fn lemma_spec_char_succ_order(c: char)
    ensures
        match spec_char_succ(c) {
            Some(s) => (c as u32) < (s as u32) && (forall|x: char|
                (c as u32) < #[trigger] (x as u32) ==> (s as u32) <= (x as u32)),
            None => c == '\u{10FFFF}' && (forall|x: char| #[trigger] (x as u32) <= (c as u32)),
        },
{
    char_is_scalar(c);
    let code = c as u32;
    if code == 0x10_FFFFu32 {
        assert forall|x: char| #[trigger] (x as u32) <= (c as u32) by {
            char_is_scalar(x);
        }
    } else if code == 0xD7FFu32 {
        assert forall|x: char| (c as u32) < #[trigger] (x as u32) implies ('\u{E000}' as u32) <= (
        x as u32) by {
            char_is_scalar(x);
        }
    } else {
        let next: u32 = (code + 1) as u32;
        assert(is_scalar(next));
        let s: char = next as char;
        assert((s as u32) == next);
    }
}

/// Verified executable Unicode scalar successor (`VS-SELF-01`, `ARC-L2-01`).
#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    reason = "char -> u32 widening is lossless, and Verus proves code < 0x10_FFFF so code + 1 cannot overflow"
)]
pub const fn char_succ(c: char) -> (out: Option<char>)
    ensures
        out == spec_char_succ(c),
        match out {
            Some(s) => (c as u32) < (s as u32) && (forall|x: char|
                (c as u32) < #[trigger] (x as u32) ==> (s as u32) <= (x as u32)),
            None => c == '\u{10FFFF}' && (forall|x: char| #[trigger] (x as u32) <= (c as u32)),
        },
{
    proof {
        lemma_spec_char_succ_order(c);
        char_is_scalar(c);
    }
    let code: u32 = c as u32;
    if code == 0x10_FFFF {
        None
    } else if code == 0xD7FF {
        Some('\u{E000}')
    } else {
        let next: u32 = code + 1;
        let res = char_from_u32(next);
        proof {
            assert(is_scalar(next));
            let s = res.unwrap();
            char_u32_cast(s, next);
        }
        res
    }
}

/// Two sorted ranges ending at `hi1` and starting at `lo2` are strictly
/// separated iff `char_succ(hi1) == Some(s)` with `s < lo2`.
///
/// This simultaneously enforces:
/// - sorting and disjointness (`hi1 < s < lo2`),
/// - surrogate-gap merging (`hi1 == U+D7FF`, `lo2 == U+E000` -> `false`), and
/// - `U+10FFFF` boundary rejection (`char_succ(U+10FFFF) == None` -> `false`).
pub open spec fn spec_strictly_separated(hi1: char, lo2: char) -> bool {
    match spec_char_succ(hi1) {
        Some(s) => (s as u32) < (lo2 as u32),
        None => false,
    }
}

/// Executable check returning `true` iff two ordered ranges with endpoints
/// `hi1` and `lo2` overlap or are immediately adjacent (including across the
/// `U+D7FF`/`U+E000` surrogate gap) or `hi1 == U+10FFFF`.
#[expect(
    clippy::as_conversions,
    reason = "char -> u32 scalar widening is lossless"
)]
pub const fn ranges_touch_or_overlap(hi1: char, lo2: char) -> (touching: bool)
    ensures
        touching <==> !spec_strictly_separated(hi1, lo2),
{
    match char_succ(hi1) {
        Some(s) => (lo2 as u32) <= (s as u32),
        None => true,
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 2. Canonical `CharSet`: Exactness, Uniqueness, and Confluence
// ═════════════════════════════════════════════════════════════════════════════
/// Non-inverted inclusive character range predicate.
pub open spec fn spec_range_valid(r: (char, char)) -> bool {
    (r.0 as u32) <= (r.1 as u32)
}

/// Canonical `CharSet` invariant: non-empty, valid, strictly separated
/// inclusive scalar ranges.
pub open spec fn spec_canonical_ranges(rs: Seq<(char, char)>) -> bool {
    rs.len() >= 1 && (forall|i: int| 0 <= i < rs.len() ==> spec_range_valid(#[trigger] rs[i])) && (
    forall|i: int|
        0 <= i < rs.len() - 1 ==> spec_strictly_separated((#[trigger] rs[i]).1, rs[i + 1].0))
}

/// Exact membership denotation of a sequence of inclusive character ranges.
pub open spec fn spec_ranges_contains(rs: Seq<(char, char)>, c: char) -> bool {
    exists|i: int|
        0 <= i < rs.len() && ((#[trigger] rs[i]).0 as u32) <= (c as u32) && (c as u32) <= (
        rs[i].1 as u32)
}

/// Helper: witness membership from a known range index `i`.
proof fn lemma_ranges_contains_at(rs: Seq<(char, char)>, i: int, c: char)
    requires
        0 <= i < rs.len(),
        (rs[i].0 as u32) <= (c as u32),
        (c as u32) <= (rs[i].1 as u32),
    ensures
        spec_ranges_contains(rs, c),
{
    let _ = rs[i];
}

/// Helper: in a canonical sequence, every range strictly precedes all later
/// ranges (`rs[i].1 < rs[j].0` for `i < j`).
pub proof fn lemma_canonical_ordered(rs: Seq<(char, char)>, i: int, j: int)
    requires
        spec_canonical_ranges(rs),
        0 <= i < j < rs.len(),
    ensures
        (rs[i].1 as u32) < (rs[j].0 as u32),
        (rs[i].0 as u32) <= (rs[i].1 as u32),
        (rs[j].0 as u32) <= (rs[j].1 as u32),
    decreases j - i,
{
    if j == i + 1 {
        lemma_spec_char_succ_order(rs[i].1);
    } else {
        lemma_canonical_ordered(rs, i, j - 1);
        lemma_spec_char_succ_order(rs[j - 1].1);
    }
}

/// Helper: dropping the first range of a multi-range canonical sequence
/// preserves canonicality.
pub proof fn lemma_canonical_tail(rs: Seq<(char, char)>)
    requires
        spec_canonical_ranges(rs),
        rs.len() >= 2,
    ensures
        spec_canonical_ranges(rs.skip(1)),
{
    let tail = rs.skip(1);
    assert forall|i: int| 0 <= i < tail.len() implies spec_range_valid(#[trigger] tail[i]) by {
        assert(tail[i] == rs[i + 1]);
    }
    assert forall|i: int| 0 <= i < tail.len() - 1 implies spec_strictly_separated(
        (#[trigger] tail[i]).1,
        tail[i + 1].0,
    ) by {
        assert(tail[i] == rs[i + 1]);
        assert(tail[i + 1] == rs[i + 2]);
    }
}

/// Helper: every scalar in `rs` is `>= rs[0].0`.
proof fn lemma_canonical_min_lower_bound(rs: Seq<(char, char)>, c: char)
    requires
        spec_canonical_ranges(rs),
        spec_ranges_contains(rs, c),
    ensures
        (rs[0].0 as u32) <= (c as u32),
{
    let idx = choose|i: int|
        0 <= i < rs.len() && ((#[trigger] rs[i]).0 as u32) <= (c as u32) && (c as u32) <= (
        rs[i].1 as u32);
    if idx > 0 {
        lemma_canonical_ordered(rs, 0, idx);
    }
}

/// Helper: if `a` and `b` are canonical with identical membership, their first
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

    if (a[0].1 as u32) < (b[0].1 as u32) {
        lemma_spec_char_succ_order(a[0].1);
        let s = spec_char_succ(a[0].1).unwrap();
        lemma_ranges_contains_at(b, 0, s);
        let idx = choose|i: int|
            0 <= i < a.len() && ((#[trigger] a[i]).0 as u32) <= (s as u32) && (s as u32) <= (
            a[i].1 as u32);
        if idx > 1 {
            lemma_canonical_ordered(a, 1, idx);
        }
        if idx >= 1 {
            assert(spec_strictly_separated(a[0].1, a[1].0));
        }
        assert(false);
    }
    if (b[0].1 as u32) < (a[0].1 as u32) {
        lemma_spec_char_succ_order(b[0].1);
        let s = spec_char_succ(b[0].1).unwrap();
        lemma_ranges_contains_at(a, 0, s);
        let idx = choose|i: int|
            0 <= i < b.len() && ((#[trigger] b[i]).0 as u32) <= (s as u32) && (s as u32) <= (
            b[i].1 as u32);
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

/// Canonical Representation Uniqueness (`VS-SELF-01`):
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
                    0 <= i < ta.len() && ((#[trigger] ta[i]).0 as u32) <= (c as u32) && (c as u32)
                        <= (ta[i].1 as u32);
                assert(ta[idx] == a[idx + 1]);
                lemma_canonical_ordered(a, 0, idx + 1);
                lemma_ranges_contains_at(a, idx + 1, c);
                let bidx = choose|i: int|
                    0 <= i < b.len() && ((#[trigger] b[i]).0 as u32) <= (c as u32) && (c as u32)
                        <= (b[i].1 as u32);
                assert(bidx >= 1);
                assert(tb[bidx - 1] == b[bidx]);
                lemma_ranges_contains_at(tb, bidx - 1, c);
            }
            if spec_ranges_contains(tb, c) {
                let idx = choose|i: int|
                    0 <= i < tb.len() && ((#[trigger] tb[i]).0 as u32) <= (c as u32) && (c as u32)
                        <= (tb[i].1 as u32);
                assert(tb[idx] == b[idx + 1]);
                lemma_canonical_ordered(b, 0, idx + 1);
                lemma_ranges_contains_at(b, idx + 1, c);
                let aidx = choose|i: int|
                    0 <= i < a.len() && ((#[trigger] a[i]).0 as u32) <= (c as u32) && (c as u32)
                        <= (a[i].1 as u32);
                assert(aidx >= 1);
                assert(ta[aidx - 1] == a[aidx]);
                lemma_ranges_contains_at(ta, aidx - 1, c);
            }
        }
        lemma_canonical_unique(ta, tb);
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            if i > 0 {
                assert(a[i] == ta[i - 1]);
                assert(b[i] == tb[i - 1]);
            }
        }
        assert(a =~= b);
    }
}

/// Canonical non-empty set of Unicode scalars (`VS-SELF-01`, `ARC-L2-01`).
#[derive(Debug, PartialEq, Eq)]
pub struct CharSet {
    ranges: Vec<(char, char)>,
}

impl Model for CharSet {
    type M = Seq<(char, char)>;

    closed spec fn model(&self) -> Seq<(char, char)> {
        self.ranges@
    }
}

impl StableModel for CharSet {

}

impl VerifiedClone for CharSet {
    fn verified_clone(&self) -> (out: Self) {
        proof {
            use_type_invariant(self);
        }
        let ranges = self.ranges.verified_clone();
        proof {
            assert(ranges.model().len() == self.ranges.model().len());
            assert forall|i: int| 0 <= i < ranges@.len() implies #[trigger] ranges@[i]
                == self.ranges@[i] by {
                assert(ranges.model()[i] == self.ranges.model()[i]);
                assert(ranges@[i].model() == self.ranges@[i].model());
                assert(ranges@[i].0 == self.ranges@[i].0 && ranges@[i].1 == self.ranges@[i].1);
            }
            assert(ranges@ =~= self.ranges@);
        }
        Self { ranges }
    }
}

/// Proof helper: extending an empty accumulator with `(lo, hi)`.
proof fn lemma_push_first_range(
    old_rs: Seq<(char, char)>,
    new_rs: Seq<(char, char)>,
    lo: char,
    hi: char,
)
    requires
        old_rs.len() == 0,
        spec_range_valid((lo, hi)),
        new_rs == old_rs.push((lo, hi)),
    ensures
        spec_canonical_ranges(new_rs),
        forall|c: char|
            spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c) || ((lo as u32)
                <= (c as u32) && (c as u32) <= (hi as u32))),
{
    assert forall|c: char|
        spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c) || ((lo as u32) <= (
        c as u32) && (c as u32) <= (hi as u32))) by {
        if spec_ranges_contains(new_rs, c) {
            let idx = choose|i: int|
                0 <= i < new_rs.len() && ((#[trigger] new_rs[i]).0 as u32) <= (c as u32) && (
                c as u32) <= (new_rs[i].1 as u32);
            assert(idx == 0);
        }
        if (lo as u32) <= (c as u32) && (c as u32) <= (hi as u32) {
            lemma_ranges_contains_at(new_rs, 0, c);
        }
    }
}

/// Proof helper: merging a touching/overlapping `(lo, hi)` into the last range.
proof fn lemma_merge_last_range(
    old_rs: Seq<(char, char)>,
    new_rs: Seq<(char, char)>,
    lo: char,
    hi: char,
    new_hi: char,
)
    requires
        spec_canonical_ranges(old_rs),
        spec_range_valid((lo, hi)),
        (old_rs.last().0 as u32) <= (lo as u32),
        !spec_strictly_separated(old_rs.last().1, lo),
        new_hi == if (hi as u32) > (old_rs.last().1 as u32) {
            hi
        } else {
            old_rs.last().1
        },
        new_rs == old_rs.update(old_rs.len() - 1, (old_rs.last().0, new_hi)),
    ensures
        spec_canonical_ranges(new_rs),
        forall|c: char|
            spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c) || ((lo as u32)
                <= (c as u32) && (c as u32) <= (hi as u32))),
{
    let last_idx = old_rs.len() - 1;
    let last = old_rs[last_idx];
    lemma_spec_char_succ_order(last.1);
    assert forall|i: int| 0 <= i < new_rs.len() - 1 implies spec_strictly_separated(
        (#[trigger] new_rs[i]).1,
        new_rs[i + 1].0,
    ) by {
        assert(new_rs[i] == old_rs[i]);
        assert(new_rs[i + 1].0 == old_rs[i + 1].0);
    }
    assert forall|c: char|
        spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c) || ((lo as u32) <= (
        c as u32) && (c as u32) <= (hi as u32))) by {
        if spec_ranges_contains(new_rs, c) {
            let idx = choose|i: int|
                0 <= i < new_rs.len() && ((#[trigger] new_rs[i]).0 as u32) <= (c as u32) && (
                c as u32) <= (new_rs[i].1 as u32);
            if idx < last_idx {
                assert(old_rs[idx] == new_rs[idx]);
                lemma_ranges_contains_at(old_rs, idx, c);
            } else if (c as u32) <= (last.1 as u32) {
                lemma_ranges_contains_at(old_rs, last_idx, c);
            } else {
                assert(spec_char_succ(last.1).is_some());
                let s = spec_char_succ(last.1).unwrap();
                assert((s as u32) <= (c as u32));
                assert((lo as u32) <= (s as u32));
            }
        }
        if spec_ranges_contains(old_rs, c) {
            let idx = choose|i: int|
                0 <= i < old_rs.len() && ((#[trigger] old_rs[i]).0 as u32) <= (c as u32) && (
                c as u32) <= (old_rs[i].1 as u32);
            lemma_ranges_contains_at(new_rs, idx, c);
        }
        if (lo as u32) <= (c as u32) && (c as u32) <= (hi as u32) {
            lemma_ranges_contains_at(new_rs, last_idx, c);
        }
    }
}

/// Proof helper: pushing a strictly separated `(lo, hi)` after `old_rs`.
proof fn lemma_push_separated_range(
    old_rs: Seq<(char, char)>,
    new_rs: Seq<(char, char)>,
    lo: char,
    hi: char,
)
    requires
        spec_canonical_ranges(old_rs),
        spec_range_valid((lo, hi)),
        spec_strictly_separated(old_rs.last().1, lo),
        new_rs == old_rs.push((lo, hi)),
    ensures
        spec_canonical_ranges(new_rs),
        forall|c: char|
            spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c) || ((lo as u32)
                <= (c as u32) && (c as u32) <= (hi as u32))),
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
            assert(new_rs[i + 1] == (lo, hi));
        }
    }
    assert forall|c: char|
        spec_ranges_contains(new_rs, c) <==> (spec_ranges_contains(old_rs, c) || ((lo as u32) <= (
        c as u32) && (c as u32) <= (hi as u32))) by {
        if spec_ranges_contains(new_rs, c) {
            let idx = choose|i: int|
                0 <= i < new_rs.len() && ((#[trigger] new_rs[i]).0 as u32) <= (c as u32) && (
                c as u32) <= (new_rs[i].1 as u32);
            if idx < old_rs.len() {
                assert(old_rs[idx] == new_rs[idx]);
                lemma_ranges_contains_at(old_rs, idx, c);
            }
        }
        if spec_ranges_contains(old_rs, c) {
            let idx = choose|i: int|
                0 <= i < old_rs.len() && ((#[trigger] old_rs[i]).0 as u32) <= (c as u32) && (
                c as u32) <= (old_rs[i].1 as u32);
            assert(new_rs[idx] == old_rs[idx]);
            lemma_ranges_contains_at(new_rs, idx, c);
        }
        if (lo as u32) <= (c as u32) && (c as u32) <= (hi as u32) {
            lemma_ranges_contains_at(new_rs, old_rs.len() as int, c);
        }
    }
}

/// Proof helper: advancing `take(k)` to `take(k + 1)` adds range `rs[k]`.
proof fn lemma_take_step_contains(rs: Seq<(char, char)>, k: int)
    requires
        0 <= k < rs.len(),
    ensures
        forall|c: char|
            spec_ranges_contains(rs.take(k + 1), c) <==> (spec_ranges_contains(rs.take(k), c) || ((
            rs[k].0 as u32) <= (c as u32) && (c as u32) <= (rs[k].1 as u32))),
{
    let t_new = rs.take(k + 1);
    let t_old = rs.take(k);
    let r = rs[k];
    assert forall|c: char|
        spec_ranges_contains(t_new, c) <==> (spec_ranges_contains(t_old, c) || ((r.0 as u32) <= (
        c as u32) && (c as u32) <= (r.1 as u32))) by {
        if spec_ranges_contains(t_new, c) {
            let idx = choose|j: int|
                0 <= j < t_new.len() && ((#[trigger] t_new[j]).0 as u32) <= (c as u32) && (c as u32)
                    <= (t_new[j].1 as u32);
            if idx < k {
                assert(t_old[idx] == t_new[idx]);
                lemma_ranges_contains_at(t_old, idx, c);
            } else {
                assert(t_new[idx] == r);
            }
        }
        if spec_ranges_contains(t_old, c) {
            let idx = choose|j: int|
                0 <= j < t_old.len() && ((#[trigger] t_old[j]).0 as u32) <= (c as u32) && (c as u32)
                    <= (t_old[j].1 as u32);
            assert(t_new[idx] == t_old[idx]);
            lemma_ranges_contains_at(t_new, idx, c);
        }
        if (r.0 as u32) <= (c as u32) && (c as u32) <= (r.1 as u32) {
            assert(t_new[k] == r);
            lemma_ranges_contains_at(t_new, k, c);
        }
    }
}

/// Helper: append a valid range `(lo, hi)` (whose `lo` is `>= out.last().0`
/// whenever `out` is non-empty) into a canonical accumulator, merging if it
/// overlaps or touches (including across `U+D7FF`/`U+E000`).
#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::branches_sharing_code,
    reason = "char -> u32 widening is lossless; Verus proves out.len() >= 1 and erases proof blocks to unit"
)]
fn push_or_merge_range(out: &mut Vec<(char, char)>, lo: char, hi: char)
    requires
        spec_range_valid((lo, hi)),
        old(out)@.len() == 0 || (spec_canonical_ranges(old(out)@) && (old(out)@.last().0 as u32)
            <= (lo as u32)),
    ensures
        spec_canonical_ranges(final(out)@),
        (final(out)@.last().0 as u32) <= (lo as u32),
        forall|c: char|
            spec_ranges_contains(final(out)@, c) <==> (spec_ranges_contains(old(out)@, c) || ((
            lo as u32) <= (c as u32) && (c as u32) <= (hi as u32))),
{
    let len = out.len();
    if len == 0 {
        out.push((lo, hi));
        proof {
            lemma_push_first_range(old(out)@, out@, lo, hi);
        }
        ;
    } else {
        let last_idx = len - 1;
        let last = out[last_idx];
        if ranges_touch_or_overlap(last.1, lo) {
            let new_hi = if (hi as u32) > (last.1 as u32) {
                hi
            } else {
                last.1
            };
            out.set(last_idx, (last.0, new_hi));
            proof {
                lemma_merge_last_range(old(out)@, out@, lo, hi, new_hi);
            }
            ;
        } else {
            out.push((lo, hi));
            proof {
                lemma_push_separated_range(old(out)@, out@, lo, hi);
            }
            ;
        }
    }
}

impl CharSet {
    /// Type invariant enforcing canonical non-empty strictly separated ranges.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_canonical_ranges(self.ranges@)
    }

    /// Logical membership predicate.
    pub open spec fn spec_contains(self, c: char) -> bool {
        spec_ranges_contains(self.model(), c)
    }

    /// Construct a `CharSet` from raw ranges, rejecting empty, inverted,
    /// unsorted, overlapping, surrogate-adjacent, or post-`U+10FFFF` inputs.
    #[expect(
        clippy::as_conversions,
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "char -> u32 widening is lossless; Verus proves i < ranges.len() and i >= 1 before indexing i - 1"
    )]
    pub fn try_new(ranges: Vec<(char, char)>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_canonical_ranges(ranges@),
            match res {
                Some(cs) => cs.model() == ranges@,
                None => !spec_canonical_ranges(ranges@),
            },
    {
        let len = ranges.len();
        if len == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < len
            invariant
                len == ranges@.len(),
                0 <= i <= len,
                forall|k: int| 0 <= k < i ==> spec_range_valid(#[trigger] ranges@[k]),
                forall|k: int|
                    0 <= k < i - 1 ==> spec_strictly_separated(
                        (#[trigger] ranges@[k]).1,
                        ranges@[k + 1].0,
                    ),
            decreases len - i,
        {
            let cur = ranges[i];
            if (cur.0 as u32) > (cur.1 as u32) {
                proof {
                    assert(!spec_range_valid(ranges@[i as int]));
                }
                return None;
            }
            if i > 0 {
                let prev = ranges[i - 1];
                if ranges_touch_or_overlap(prev.1, cur.0) {
                    proof {
                        assert(!spec_strictly_separated(ranges@[i - 1].1, ranges@[i as int].0));
                    }
                    return None;
                }
            }
            i += 1;
        }
        Some(Self { ranges })
    }

    /// Construct a single-scalar `CharSet` (`[c..=c]`).
    #[expect(
        clippy::vec_init_then_push,
        reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
    )]
    pub fn singleton(c: char) -> (out: Self)
        ensures
            out.model() == seq![(c, c)],
            forall|x: char| out.spec_contains(x) <==> x == c,
    {
        let mut ranges: Vec<(char, char)> = Vec::new();
        ranges.push((c, c));
        proof {
            assert(ranges@ =~= seq![(c, c)]);
            assert forall|x: char| spec_ranges_contains(ranges@, x) <==> x == c by {
                if spec_ranges_contains(ranges@, x) {
                    let idx = choose|i: int|
                        0 <= i < ranges@.len() && ((#[trigger] ranges@[i]).0 as u32) <= (x as u32)
                            && (x as u32) <= (ranges@[i].1 as u32);
                    assert(idx == 0);
                }
                if x == c {
                    lemma_ranges_contains_at(ranges@, 0, x);
                }
            }
        }
        Self { ranges }
    }

    /// Borrow the canonical range slice.
    #[must_use]
    pub const fn as_slice(&self) -> (s: &[(char, char)])
        ensures
            s@ == self.model(),
            spec_canonical_ranges(s@),
    {
        proof {
            use_type_invariant(self);
        }
        self.ranges.as_slice()
    }

    /// Exact executable membership test.
    #[expect(
        clippy::as_conversions,
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "char -> u32 widening is lossless; Verus proves i < self.ranges.len()"
    )]
    #[must_use]
    pub fn contains(&self, c: char) -> (ok: bool)
        ensures
            ok <==> self.spec_contains(c),
    {
        proof {
            use_type_invariant(self);
        }
        let len = self.ranges.len();
        let mut i: usize = 0;
        while i < len
            invariant
                len == self.ranges@.len(),
                0 <= i <= len,
                forall|k: int|
                    0 <= k < i ==> !(((#[trigger] self.ranges@[k]).0 as u32) <= (c as u32) && (
                    c as u32) <= (self.ranges@[k].1 as u32)),
            decreases len - i,
        {
            let r = self.ranges[i];
            if (r.0 as u32) <= (c as u32) && (c as u32) <= (r.1 as u32) {
                proof {
                    lemma_ranges_contains_at(self.ranges@, i as int, c);
                }
                return true;
            }
            i += 1;
        }
        false
    }

    /// Exact, canonical, confluent set union (`VS-SELF-01`, `ARC-L2-01`).
    ///
    /// Automatically merges overlapping and immediately adjacent ranges,
    /// including `U+D7FF` and `U+E000` across the surrogate gap.
    #[expect(
        clippy::as_conversions,
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::branches_sharing_code,
        reason = "char -> u32 widening is lossless; Verus proves i < a_len, j < b_len, and erases proof blocks to unit"
    )]
    #[must_use]
    pub fn union(&self, other: &Self) -> (out: Self)
        ensures
            spec_canonical_ranges(out.model()),
            forall|c: char|
                out.spec_contains(c) <==> (self.spec_contains(c) || other.spec_contains(c)),
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let a_len = self.ranges.len();
        let b_len = other.ranges.len();
        let mut out: Vec<(char, char)> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < a_len || j < b_len
            invariant
                a_len == self.ranges@.len(),
                b_len == other.ranges@.len(),
                spec_canonical_ranges(self.ranges@),
                spec_canonical_ranges(other.ranges@),
                0 <= i <= a_len,
                0 <= j <= b_len,
                (i == 0 && j == 0) ==> out@.len() == 0,
                (i > 0 || j > 0) ==> spec_canonical_ranges(out@),
                (i > 0 || j > 0) && i < a_len ==> (out@.last().0 as u32) <= (
                self.ranges@[i as int].0 as u32),
                (i > 0 || j > 0) && j < b_len ==> (out@.last().0 as u32) <= (
                other.ranges@[j as int].0 as u32),
                forall|c: char| #[trigger]
                    spec_ranges_contains(out@, c) <==> (spec_ranges_contains(
                        self.ranges@.take(i as int),
                        c,
                    ) || spec_ranges_contains(other.ranges@.take(j as int), c)),
            decreases (a_len - i) + (b_len - j),
        {
            let take_a = if i < a_len && j < b_len {
                (self.ranges[i].0 as u32) <= (other.ranges[j].0 as u32)
            } else {
                i < a_len
            };
            let ghost prev_i = i as int;
            let ghost prev_j = j as int;
            let ghost old_out = out@;
            if take_a {
                let r = self.ranges[i];
                push_or_merge_range(&mut out, r.0, r.1);
                i += 1;
                proof {
                    if i < a_len {
                        lemma_canonical_ordered(self.ranges@, prev_i, i as int);
                    }
                    lemma_take_step_contains(self.ranges@, prev_i);
                    assert forall|c: char| #[trigger]
                        spec_ranges_contains(out@, c) <==> (spec_ranges_contains(
                            self.ranges@.take(i as int),
                            c,
                        ) || spec_ranges_contains(other.ranges@.take(j as int), c)) by {
                        assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(
                            self.ranges@.take(prev_i),
                            c,
                        ) || spec_ranges_contains(other.ranges@.take(j as int), c)));
                    }
                }
                ;
            } else {
                let r = other.ranges[j];
                push_or_merge_range(&mut out, r.0, r.1);
                j += 1;
                proof {
                    if j < b_len {
                        lemma_canonical_ordered(other.ranges@, prev_j, j as int);
                    }
                    lemma_take_step_contains(other.ranges@, prev_j);
                    assert forall|c: char| #[trigger]
                        spec_ranges_contains(out@, c) <==> (spec_ranges_contains(
                            self.ranges@.take(i as int),
                            c,
                        ) || spec_ranges_contains(other.ranges@.take(j as int), c)) by {
                        assert(spec_ranges_contains(old_out, c) <==> (spec_ranges_contains(
                            self.ranges@.take(i as int),
                            c,
                        ) || spec_ranges_contains(other.ranges@.take(prev_j), c)));
                    }
                }
                ;
            }
        }
        proof {
            assert(self.ranges@.take(a_len as int) =~= self.ranges@);
            assert(other.ranges@.take(b_len as int) =~= other.ranges@);
        }
        Self { ranges: out }
    }

    /// Exact, panic-free `O(1)` complement witness (`VS-SELF-01`, `ARC-L2-01`).
    ///
    /// Returns `None` iff `self` covers the entire Unicode scalar universe
    /// `['\0'..='\u{10FFFF}']`; otherwise returns a scalar guaranteed NOT in
    /// `self`.
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        clippy::single_match_else,
        clippy::option_if_let_else,
        reason = "char -> u32 widening is lossless; Verus verifies explicit Option match and proves self.ranges.len() >= 1"
    )]
    #[must_use]
    pub fn complement_sample(&self) -> (sample: Option<char>)
        ensures
            match sample {
                Some(c) => !self.spec_contains(c),
                None => forall|c: char| self.spec_contains(c),
            },
    {
        proof {
            use_type_invariant(self);
        }
        let first = self.ranges[0];
        if (first.0 as u32) > 0 {
            proof {
                if spec_ranges_contains(self.ranges@, '\0') {
                    lemma_canonical_min_lower_bound(self.ranges@, '\0');
                    assert(false);
                }
            }
            return Some('\0');
        }
        match char_succ(first.1) {
            Some(s) => {
                proof {
                    if spec_ranges_contains(self.ranges@, s) {
                        let idx = choose|i: int|
                            0 <= i < self.ranges@.len() && ((#[trigger] self.ranges@[i]).0 as u32)
                                <= (s as u32) && (s as u32) <= (self.ranges@[i].1 as u32);
                        if idx > 1 {
                            lemma_canonical_ordered(self.ranges@, 1, idx);
                        }
                        if idx >= 1 {
                            assert(spec_strictly_separated(self.ranges@[0].1, self.ranges@[1].0));
                        }
                        assert(false);
                    }
                }
                Some(s)
            },
            None => {
                proof {
                    assert forall|c: char| self.spec_contains(c) by {
                        char_is_scalar(c);
                        lemma_ranges_contains_at(self.ranges@, 0, c);
                    }
                }
                None
            },
        }
    }
}

/// Confluence of `CharSet::union`: `union(a, b)` and `union(b, a)` produce the
/// EXACT same canonical range sequence (`ab.model() == ba.model()`).
pub proof fn lemma_charset_union_confluent(a: &CharSet, b: &CharSet, ab: &CharSet, ba: &CharSet)
    requires
        spec_canonical_ranges(ab.model()),
        spec_canonical_ranges(ba.model()),
        forall|c: char| ab.spec_contains(c) <==> (a.spec_contains(c) || b.spec_contains(c)),
        forall|c: char| ba.spec_contains(c) <==> (b.spec_contains(c) || a.spec_contains(c)),
    ensures
        ab.model() == ba.model(),
{
    assert forall|c: char|
        spec_ranges_contains(ab.model(), c) <==> spec_ranges_contains(ba.model(), c) by {
        assert(ab.spec_contains(c) == spec_ranges_contains(ab.model(), c));
        assert(ba.spec_contains(c) == spec_ranges_contains(ba.model(), c));
    }
    lemma_canonical_unique(ab.model(), ba.model());
}

/// Associativity of `CharSet::union`: `(a ∪ b) ∪ c` and `a ∪ (b ∪ c)` have
/// identical canonical range sequences.
pub proof fn lemma_charset_union_associative(
    a: &CharSet,
    b: &CharSet,
    c: &CharSet,
    ab_c: &CharSet,
    a_bc: &CharSet,
)
    requires
        spec_canonical_ranges(ab_c.model()),
        spec_canonical_ranges(a_bc.model()),
        forall|x: char|
            ab_c.spec_contains(x) <==> ((a.spec_contains(x) || b.spec_contains(x))
                || c.spec_contains(x)),
        forall|x: char|
            a_bc.spec_contains(x) <==> (a.spec_contains(x) || (b.spec_contains(x)
                || c.spec_contains(x))),
    ensures
        ab_c.model() == a_bc.model(),
{
    assert forall|x: char|
        spec_ranges_contains(ab_c.model(), x) <==> spec_ranges_contains(a_bc.model(), x) by {
        assert(ab_c.spec_contains(x) == spec_ranges_contains(ab_c.model(), x));
        assert(a_bc.spec_contains(x) == spec_ranges_contains(a_bc.model(), x));
    }
    lemma_canonical_unique(ab_c.model(), a_bc.model());
}

// ═════════════════════════════════════════════════════════════════════════════
// 3. Opaque Recursive `BranchList` Inside Sealed `Schema` (`ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════
/// Branch combinator kind (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchKind {
    /// Disjunction of `>= 2` canonical non-`Empty`, non-`Union` schemas.
    Union,
    /// Conjunction of `>= 2` canonical non-`Empty`, non-`Intersection` schemas.
    Intersection,
}

/// Well-typed value universe for schema denotation (`ARC-L2-02`).
#[cfg_attr(
    not(verus_only),
    expect(dead_code, reason = "spec-only Verus denotation universe")
)]
pub enum SpecSchemaValue {
    /// Mathematical integer value.
    Int(int),
    /// Unicode scalar character value.
    Char(char),
}

/// Abstract canonical schema model (`ARC-L2-02`).
#[cfg_attr(
    not(verus_only),
    expect(dead_code, reason = "spec-only Verus canonical schema model")
)]
pub enum SpecSchema {
    /// Explicit empty denotation (`∅`).
    Empty,
    /// Closed integer interval `[lo, hi]` (`lo <= hi`).
    IntRange { lo: int, hi: int },
    /// Canonical non-empty Unicode scalar set.
    CharSet(Seq<(char, char)>),
    /// Canonical union of `>= 2` flat sorted branches.
    Union(Seq<Self>),
    /// Canonical intersection of `>= 2` flat sorted branches.
    Intersection(Seq<Self>),
}

/// Discriminant rank for canonical total ordering on `SpecSchema`.
pub open spec fn spec_schema_rank(s: SpecSchema) -> nat {
    match s {
        SpecSchema::Empty => 0,
        SpecSchema::IntRange { .. } => 1,
        SpecSchema::CharSet(_) => 2,
        SpecSchema::Union(_) => 3,
        SpecSchema::Intersection(_) => 4,
    }
}

/// Strict lexicographical order on canonical range sequences.
pub open spec fn spec_ranges_lt(a: Seq<(char, char)>, b: Seq<(char, char)>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] == b[0] {
        spec_ranges_lt(a.skip(1), b.skip(1))
    } else {
        (a[0].0 as u32) < (b[0].0 as u32) || (a[0].0 == b[0].0 && (a[0].1 as u32) < (b[0].1 as u32))
    }
}

/// Strict lexicographical order on `Seq<SpecSchema>`.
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

/// Strict canonical total order on `SpecSchema`.
pub open spec fn spec_schema_lt(a: SpecSchema, b: SpecSchema) -> bool
    decreases a, b, 1nat,
{
    if spec_schema_rank(a) != spec_schema_rank(b) {
        spec_schema_rank(a) < spec_schema_rank(b)
    } else {
        match (a, b) {
            (SpecSchema::Empty, SpecSchema::Empty) => false,
            (SpecSchema::IntRange { lo: l1, hi: h1 }, SpecSchema::IntRange { lo: l2, hi: h2 }) => {
                l1 < l2 || (l1 == l2 && h1 < h2)
            },
            (SpecSchema::CharSet(r1), SpecSchema::CharSet(r2)) => spec_ranges_lt(r1, r2),
            (SpecSchema::Union(xs), SpecSchema::Union(ys)) => spec_schema_seq_lt(xs, ys),
            (SpecSchema::Intersection(xs), SpecSchema::Intersection(ys)) => {
                spec_schema_seq_lt(xs, ys)
            },
            _ => false,
        }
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

proof fn lemma_ranges_lt_irreflexive(a: Seq<(char, char)>)
    ensures
        !spec_ranges_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_ranges_lt_irreflexive(a.skip(1));
    }
}

proof fn lemma_ranges_lt_transitive(
    a: Seq<(char, char)>,
    b: Seq<(char, char)>,
    c: Seq<(char, char)>,
)
    requires
        spec_ranges_lt(a, b),
        spec_ranges_lt(b, c),
    ensures
        spec_ranges_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_ranges_lt_transitive(a.skip(1), b.skip(1), c.skip(1));
    }
}

proof fn lemma_ranges_lt_total(a: Seq<(char, char)>, b: Seq<(char, char)>)
    ensures
        spec_ranges_lt(a, b) || a == b || spec_ranges_lt(b, a),
    decreases a.len(),
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_ranges_lt_total(a.skip(1), b.skip(1));
        if a.skip(1) == b.skip(1) {
            lemma_seq_head_tail_eq(a, b);
        }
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
        SpecSchema::Empty | SpecSchema::IntRange { .. } => {},
        SpecSchema::CharSet(r) => lemma_ranges_lt_irreflexive(r),
        SpecSchema::Union(xs) | SpecSchema::Intersection(xs) => {
            lemma_schema_seq_lt_irreflexive(xs);
        },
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
            (SpecSchema::CharSet(r1), SpecSchema::CharSet(r2), SpecSchema::CharSet(r3)) => {
                lemma_ranges_lt_transitive(r1, r2, r3);
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys), SpecSchema::Union(zs))
            | (
                SpecSchema::Intersection(xs),
                SpecSchema::Intersection(ys),
                SpecSchema::Intersection(zs),
            ) => {
                lemma_schema_seq_lt_transitive(xs, ys, zs);
            },
            _ => {},
        }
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
            (SpecSchema::CharSet(r1), SpecSchema::CharSet(r2)) => {
                lemma_ranges_lt_total(r1, r2);
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys))
            | (SpecSchema::Intersection(xs), SpecSchema::Intersection(ys)) => {
                lemma_schema_seq_lt_total(xs, ys);
            },
            _ => {},
        }
    }
}

impl SpecSchema {
    /// Denotational semantics `⟦self⟧(val)` over well-typed `SpecSchemaValue`.
    pub open spec fn denotes(self, val: SpecSchemaValue) -> bool
        decreases self,
    {
        match self {
            Self::Empty => false,
            Self::IntRange { lo, hi } => match val {
                SpecSchemaValue::Int(n) => lo <= n && n <= hi,
                SpecSchemaValue::Char(_) => false,
            },
            Self::CharSet(ranges) => match val {
                SpecSchemaValue::Char(c) => spec_ranges_contains(ranges, c),
                SpecSchemaValue::Int(_) => false,
            },
            Self::Union(branches) => exists|i: int|
                0 <= i < branches.len() && (#[trigger] branches[i]).denotes(val),
            Self::Intersection(branches) => forall|i: int|
                0 <= i < branches.len() ==> (#[trigger] branches[i]).denotes(val),
        }
    }
}

/// Sealed integer interval carrying `lo <= hi` (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntInterval {
    lo: i64,
    hi: i64,
}

impl IntInterval {
    /// Type invariant: non-inverted integer interval (`lo <= hi`).
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.lo <= self.hi
    }

    /// Logical `(lo, hi)` model.
    pub closed spec fn spec_bounds(self) -> (int, int) {
        (self.lo as int, self.hi as int)
    }

    /// Checked constructor rejecting inverted intervals (`lo > hi`).
    pub const fn try_new(lo: i64, hi: i64) -> (res: Option<Self>)
        ensures
            res.is_some() <==> lo <= hi,
            match res {
                Some(iv) => iv.spec_bounds() == (lo as int, hi as int),
                None => lo > hi,
            },
    {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Read `(lo, hi)` while proving `lo <= hi`.
    pub const fn bounds(&self) -> (b: (i64, i64))
        ensures
            b.0 <= b.1,
            (b.0 as int, b.1 as int) == self.spec_bounds(),
    {
        proof {
            use_type_invariant(self);
        }
        (self.lo, self.hi)
    }
}

/// Private structural node backing sealed [`Schema`].
///
/// Wrapping `SchemaNode` inside an opaque [`Schema`] eliminates the
/// tag-vs-`BranchList.kind` mismatch state (`Schema::Union` holding an
/// `Intersection` `BranchList`), achieving `I_repr = ∅` structurally.
#[derive(Debug)]
enum SchemaNode {
    Empty,
    IntRange(IntInterval),
    CharSet(CharSet),
    Union(BranchList),
    Intersection(BranchList),
}

/// Opaque recursive canonical branch list (`VS-SELF-02`, `ARC-L2-02`).
///
/// Enforces via `#[verifier::type_invariant]`:
/// 1. `items.len() >= 2`
/// 2. No `Schema::Empty` children
/// 3. Flatness wrt `self.kind` (no nested `Union` in `Union`, no nested
///    `Intersection` in `Intersection`)
/// 4. Strict canonical ordering (`spec_schema_lt(m[i], m[i + 1])`)
#[derive(Debug)]
pub struct BranchList {
    kind: BranchKind,
    items: Vec<Schema>,
}

/// Sealed canonical schema carrying `I_repr = ∅` (`VS-SELF-02`, `ARC-L2-02`).
#[derive(Debug)]
pub struct Schema {
    node: SchemaNode,
}

/// Specification predicate: is `child` allowed inside a `BranchList` of `kind`?
pub open spec fn spec_spec_child_allowed(kind: BranchKind, child: SpecSchema) -> bool {
    match child {
        SpecSchema::Empty => false,
        SpecSchema::Union(_) => kind != BranchKind::Union,
        SpecSchema::Intersection(_) => kind != BranchKind::Intersection,
        SpecSchema::IntRange { .. } | SpecSchema::CharSet(_) => true,
    }
}

/// Specification predicate: is `items` a valid canonical branch list for `kind`?
pub open spec fn spec_branch_models_valid(kind: BranchKind, models: Seq<SpecSchema>) -> bool {
    models.len() >= 2 && (forall|i: int|
        0 <= i < models.len() ==> spec_spec_child_allowed(kind, #[trigger] models[i])) && (forall|
        i: int,
    |
        0 <= i < models.len() - 1 ==> spec_schema_lt(#[trigger] models[i], models[i + 1]))
}

impl Model for Schema {
    type M = SpecSchema;

    closed spec fn model(&self) -> SpecSchema {
        self.spec_model()
    }
}

impl StableModel for Schema {

}

impl BranchList {
    /// Logical branch combinator kind.
    pub closed spec fn spec_kind(self) -> BranchKind {
        self.kind
    }

    /// Deep sequence of child [`SpecSchema`] models.
    ///
    /// Note the explicit bounds guard inside the `Seq::new` closure so Verus
    /// proves termination for every universally quantified `i: int`.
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

    /// Type invariant: `len >= 2`, no `Empty`, flat wrt `self.kind`, and
    /// strictly sorted under `spec_schema_lt`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_branch_models_valid(self.kind, self.spec_items_model())
    }

    /// Read the combinator kind.
    #[must_use]
    pub const fn kind(&self) -> (k: BranchKind)
        ensures
            k == self.spec_kind(),
    {
        self.kind
    }

    /// Number of branches (statically proved `>= 2`).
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

    /// Checked constructor with biconditional postcondition enforcing `len >= 2`,
    /// no `Empty`, flatness wrt `kind`, and strict canonical sorting.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves 0 <= i < len and i >= 1 before indexing i - 1"
    )]
    pub fn try_new(kind: BranchKind, items: Vec<Schema>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_branch_models_valid(kind, items.model()),
            match res {
                Some(bl) => bl.spec_kind() == kind && bl.spec_items_model() == items.model(),
                None => !spec_branch_models_valid(kind, items.model()),
            },
    {
        let len = items.len();
        if len < 2 {
            return None;
        }
        let mut i: usize = 0;
        while i < len
            invariant
                len == items@.len(),
                len >= 2,
                0 <= i <= len,
                forall|k: int|
                    0 <= k < i ==> spec_spec_child_allowed(kind, #[trigger] items.model()[k]),
                forall|k: int|
                    0 <= k < i - 1 ==> spec_schema_lt(
                        #[trigger] items.model()[k],
                        items.model()[k + 1],
                    ),
            decreases len - i,
        {
            let allowed = match &items[i].node {
                SchemaNode::Empty => false,
                SchemaNode::Union(_) => !matches!(kind, BranchKind::Union),
                SchemaNode::Intersection(_) => !matches!(kind, BranchKind::Intersection),
                SchemaNode::IntRange(_) | SchemaNode::CharSet(_) => true,
            };
            if !allowed {
                proof {
                    assert(!spec_spec_child_allowed(kind, items.model()[i as int]));
                }
                return None;
            }
            if i > 0 && !matches!(items[i - 1].verified_cmp(&items[i]), Ordering::Less) {
                proof {
                    assert(!spec_schema_lt(items.model()[i - 1], items.model()[i as int]));
                }
                return None;
            }
            i += 1;
        }
        proof {
            let ghost candidate = Self { kind, items };
            assert(candidate.spec_items_model() =~= items.model());
            assert(spec_branch_models_valid(kind, candidate.spec_items_model()));
        }
        let out = Self { kind, items };
        proof {
            assert(out.spec_items_model() =~= items.model());
        }
        Some(out)
    }
}

#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "char -> u32 widening is lossless; Verus proves 0 <= i < a.len() and 0 <= i < b.len()"
)]
const fn cmp_ranges(a: &[(char, char)], b: &[(char, char)]) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_ranges_lt(a@, b@),
        (ord == Ordering::Equal) <==> (a@ == b@),
        (ord == Ordering::Greater) <==> spec_ranges_lt(b@, a@),
{
    let a_len = a.len();
    let b_len = b.len();
    proof {
        assert(a@.skip(0) =~= a@);
        assert(b@.skip(0) =~= b@);
    }
    let mut i: usize = 0;
    while i < a_len && i < b_len
        invariant
            a_len == a@.len(),
            b_len == b@.len(),
            0 <= i <= a_len,
            0 <= i <= b_len,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
            spec_ranges_lt(a@, b@) <==> spec_ranges_lt(a@.skip(i as int), b@.skip(i as int)),
            spec_ranges_lt(b@, a@) <==> spec_ranges_lt(b@.skip(i as int), a@.skip(i as int)),
        decreases a_len - i,
    {
        let ra = a[i];
        let rb = b[i];
        let ghost sa = a@.skip(i as int);
        let ghost sb = b@.skip(i as int);
        proof {
            assert(sa[0] == ra);
            assert(sb[0] == rb);
        }
        if (ra.0 as u32) != (rb.0 as u32) {
            return if (ra.0 as u32) < (rb.0 as u32) {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if (ra.1 as u32) != (rb.1 as u32) {
            return if (ra.1 as u32) < (rb.1 as u32) {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        proof {
            assert(sa.skip(1) =~= a@.skip(i + 1));
            assert(sb.skip(1) =~= b@.skip(i + 1));
        }
        i += 1;
    }
    proof {
        assert(a@.skip(i as int).len() == a_len - i);
        assert(b@.skip(i as int).len() == b_len - i);
    }
    if a_len == b_len {
        proof {
            assert(a@ =~= b@);
        }
        Ordering::Equal
    } else if a_len < b_len {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::comparison_chain,
    clippy::indexing_slicing,
    reason = "Verus proves 0 <= i < a.items.len() and 0 <= i < b.items.len() and verifies explicit `<`/`==` branches directly"
)]
fn cmp_branch_lists(a: &BranchList, b: &BranchList) -> (ord: Ordering)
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
    if a_len == b_len {
        proof {
            assert(am =~= bm);
        }
        Ordering::Equal
    } else if a_len < b_len {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

const fn cmp_intervals(iv1: IntInterval, iv2: IntInterval) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> (iv1.spec_bounds().0 < iv2.spec_bounds().0 || (
        iv1.spec_bounds().0 == iv2.spec_bounds().0 && iv1.spec_bounds().1 < iv2.spec_bounds().1)),
        (ord == Ordering::Equal) <==> (iv1.spec_bounds() == iv2.spec_bounds()),
        (ord == Ordering::Greater) <==> (iv2.spec_bounds().0 < iv1.spec_bounds().0 || (
        iv2.spec_bounds().0 == iv1.spec_bounds().0 && iv2.spec_bounds().1 < iv1.spec_bounds().1)),
{
    let (l1, h1) = iv1.bounds();
    let (l2, h2) = iv2.bounds();
    if l1 != l2 {
        if l1 < l2 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else if h1 != h2 {
        if h1 < h2 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else {
        Ordering::Equal
    }
}

/// Total recursive comparison over [`Schema`] with ZERO dead arms.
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
            SchemaNode::IntRange(_)
            | SchemaNode::CharSet(_)
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_) => Ordering::Less,
        },
        SchemaNode::IntRange(iv1) => match &b.node {
            SchemaNode::Empty => Ordering::Greater,
            SchemaNode::IntRange(iv2) => cmp_intervals(*iv1, *iv2),
            SchemaNode::CharSet(_) | SchemaNode::Union(_) | SchemaNode::Intersection(_) => {
                Ordering::Less
            },
        },
        SchemaNode::CharSet(c1) => match &b.node {
            SchemaNode::Empty | SchemaNode::IntRange(_) => Ordering::Greater,
            SchemaNode::CharSet(c2) => cmp_ranges(c1.as_slice(), c2.as_slice()),
            SchemaNode::Union(_) | SchemaNode::Intersection(_) => Ordering::Less,
        },
        SchemaNode::Union(b1) => match &b.node {
            SchemaNode::Empty | SchemaNode::IntRange(_) | SchemaNode::CharSet(_) => {
                Ordering::Greater
            },
            SchemaNode::Union(b2) => cmp_branch_lists(b1, b2),
            SchemaNode::Intersection(_) => Ordering::Less,
        },
        SchemaNode::Intersection(b1) => match &b.node {
            SchemaNode::Empty
            | SchemaNode::IntRange(_)
            | SchemaNode::CharSet(_)
            | SchemaNode::Union(_) => Ordering::Greater,
            SchemaNode::Intersection(b2) => cmp_branch_lists(b1, b2),
        },
    }
}

impl VerifiedEq for Schema {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(cmp_schemas(self, other), Ordering::Equal)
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
        let cloned_models = Seq::new(
            items@.len(),
            |k: int|
                if 0 <= k < items@.len() {
                    items@[k].spec_model()
                } else {
                    SpecSchema::Empty
                },
        );
        assert(cloned_models =~= src_models);
        assert(spec_branch_models_valid(bl.kind, cloned_models));
    }
    BranchList { kind: bl.kind, items }
}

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
        SchemaNode::IntRange(iv) => Schema { node: SchemaNode::IntRange(*iv) },
        SchemaNode::CharSet(cs) => Schema { node: SchemaNode::CharSet(cs.verified_clone()) },
        SchemaNode::Union(bl) => Schema { node: SchemaNode::Union(clone_branch_list(bl)) },
        SchemaNode::Intersection(bl) => {
            Schema { node: SchemaNode::Intersection(clone_branch_list(bl)) }
        },
    }
}

impl VerifiedClone for Schema {
    fn verified_clone(&self) -> (out: Self) {
        clone_schema(self)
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

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        cmp_schemas(self, other)
    }
}

impl Schema {
    /// Recursive abstract model projection into [`SpecSchema`].
    pub closed spec fn spec_model(self) -> SpecSchema
        decreases self,
    {
        match self.node {
            SchemaNode::Empty => SpecSchema::Empty,
            SchemaNode::IntRange(iv) => SpecSchema::IntRange {
                lo: iv.spec_bounds().0,
                hi: iv.spec_bounds().1,
            },
            SchemaNode::CharSet(cs) => SpecSchema::CharSet(cs.model()),
            SchemaNode::Union(bl) => SpecSchema::Union(bl.spec_items_model()),
            SchemaNode::Intersection(bl) => SpecSchema::Intersection(bl.spec_items_model()),
        }
    }

    /// Type invariant ensuring `Union`/`Intersection` tags agree with their
    /// inner `BranchList::spec_kind()`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        match self.node {
            SchemaNode::Union(bl) => bl.spec_kind() == BranchKind::Union,
            SchemaNode::Intersection(bl) => bl.spec_kind() == BranchKind::Intersection,
            SchemaNode::Empty | SchemaNode::IntRange(_) | SchemaNode::CharSet(_) => true,
        }
    }

    /// Construct the explicit empty schema (`∅`).
    #[must_use]
    pub const fn empty() -> (s: Self)
        ensures
            s.model() == SpecSchema::Empty,
    {
        Self { node: SchemaNode::Empty }
    }

    /// Construct a closed integer interval schema (`lo <= hi`).
    pub const fn try_int_range(lo: i64, hi: i64) -> (res: Option<Self>)
        ensures
            res.is_some() <==> lo <= hi,
            match res {
                Some(s) => s.model() == (SpecSchema::IntRange { lo: lo as int, hi: hi as int }),
                None => lo > hi,
            },
    {
        match IntInterval::try_new(lo, hi) {
            Some(iv) => Some(Self { node: SchemaNode::IntRange(iv) }),
            None => None,
        }
    }

    /// Construct a `CharSet` schema.
    #[must_use]
    pub const fn char_set(cs: CharSet) -> (s: Self)
        ensures
            s.model() == SpecSchema::CharSet(cs.model()),
    {
        Self { node: SchemaNode::CharSet(cs) }
    }

    /// Construct a canonical `Union` schema from a verified `BranchList` of
    /// kind `BranchKind::Union`.
    #[expect(
        clippy::manual_map,
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Option match directly without closure spec plumbing"
    )]
    pub fn try_union(items: Vec<Self>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_branch_models_valid(BranchKind::Union, items.model()),
            match res {
                Some(s) => s.model() == SpecSchema::Union(items.model()),
                None => !spec_branch_models_valid(BranchKind::Union, items.model()),
            },
    {
        match BranchList::try_new(BranchKind::Union, items) {
            Some(bl) => Some(Self { node: SchemaNode::Union(bl) }),
            None => None,
        }
    }

    /// Construct a canonical `Intersection` schema from a verified `BranchList`
    /// of kind `BranchKind::Intersection`.
    #[expect(
        clippy::manual_map,
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Option match directly without closure spec plumbing"
    )]
    pub fn try_intersection(items: Vec<Self>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_branch_models_valid(BranchKind::Intersection, items.model()),
            match res {
                Some(s) => s.model() == SpecSchema::Intersection(items.model()),
                None => !spec_branch_models_valid(BranchKind::Intersection, items.model()),
            },
    {
        match BranchList::try_new(BranchKind::Intersection, items) {
            Some(bl) => Some(Self { node: SchemaNode::Intersection(bl) }),
            None => None,
        }
    }

    /// Total, panic-free intersection of two integer intervals returning
    /// `Schema::empty()` whenever the intervals are disjoint (`VS-SELF-02`).
    #[must_use]
    pub const fn intersect_int_intervals(a: IntInterval, b: IntInterval) -> (s: Self)
        ensures
            ({
                let lo = if a.spec_bounds().0 > b.spec_bounds().0 {
                    a.spec_bounds().0
                } else {
                    b.spec_bounds().0
                };
                let hi = if a.spec_bounds().1 < b.spec_bounds().1 {
                    a.spec_bounds().1
                } else {
                    b.spec_bounds().1
                };
                s.model() == if lo <= hi {
                    SpecSchema::IntRange { lo, hi }
                } else {
                    SpecSchema::Empty
                }
            }),
            forall|v: SpecSchemaValue| #[trigger]
                s.model().denotes(v) <==> (SpecSchema::IntRange {
                    lo: a.spec_bounds().0,
                    hi: a.spec_bounds().1,
                }.denotes(v) && SpecSchema::IntRange {
                    lo: b.spec_bounds().0,
                    hi: b.spec_bounds().1,
                }.denotes(v)),
    {
        let (a_lo, a_hi) = a.bounds();
        let (b_lo, b_hi) = b.bounds();
        let lo = if a_lo > b_lo {
            a_lo
        } else {
            b_lo
        };
        let hi = if a_hi < b_hi {
            a_hi
        } else {
            b_hi
        };
        match IntInterval::try_new(lo, hi) {
            Some(iv) => Self { node: SchemaNode::IntRange(iv) },
            None => Self::empty(),
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 4. `SchemaValue`, `SchemaRule::lemma_schema_exact`, and Named Witnesses
// ═════════════════════════════════════════════════════════════════════════════
/// Carrier projection into the well-typed schema value universe (`ARC-L2-02`).
pub trait SchemaValue: StableModel {
    /// Embed a logical carrier model into [`SpecSchemaValue`].
    spec fn to_schema_val(v: Self::M) -> SpecSchemaValue;
}

impl SchemaValue for i64 {
    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
        SpecSchemaValue::Int(v)
    }
}

impl SchemaValue for char {
    open spec fn to_schema_val(v: char) -> SpecSchemaValue {
        SpecSchemaValue::Char(v)
    }
}

/// Verified schema reflection contract (`VS-SCH-01`, `ARC-L2-02`).
pub trait SchemaRule<T: SchemaValue + 'static>: SpecRule<T> {
    /// Canonical specification schema for this rule.
    spec fn spec_schema() -> SpecSchema;

    /// Executable canonical schema matching [`Self::spec_schema`].
    fn schema() -> (s: Schema)
        requires
            Self::rule_wf(),
        ensures
            s.model() == Self::spec_schema(),
    ;

    /// Machine-checked denotational exactness (`⟦schema()⟧ = carried(R)`).
    proof fn lemma_schema_exact(v: T::M)
        requires
            Self::rule_wf(),
        ensures
            Self::spec_schema().denotes(T::to_schema_val(v)) <==> Self::spec_carried(v),
    ;
}

/// Typed rejection error for [`IntRangeRule`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutOfIntRange;

impl Model for OutOfIntRange {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Concrete closed integer interval rule `LO <= x <= HI` implementing
/// `SpecRule`, `Rule`, and `SchemaRule`.
pub struct IntRangeRule<const LO: i64, const HI: i64>;

impl<const LO: i64, const HI: i64> SpecRule<i64> for IntRangeRule<LO, HI> {
    type Error = OutOfIntRange;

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

    open spec fn spec_error(raw: int) -> OutOfIntRange {
        OutOfIntRange
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl<const LO: i64, const HI: i64> Rule<i64> for IntRangeRule<LO, HI> {
    fn refine(raw: i64) -> (res: Result<i64, OutOfIntRange>) {
        if LO <= raw && raw <= HI {
            Ok(raw)
        } else {
            Err(OutOfIntRange)
        }
    }
}

impl<const LO: i64, const HI: i64> SchemaRule<i64> for IntRangeRule<LO, HI> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::IntRange { lo: LO as int, hi: HI as int }
    }

    fn schema() -> (s: Schema) {
        crate::kernel::unwrap_proved_some(Schema::try_int_range(LO, HI))
    }

    proof fn lemma_schema_exact(v: int) {
    }
}

/// Typed rejection error for [`SurrogateBridgeCharRule`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutsideSurrogateBridge;

impl Model for OutsideSurrogateBridge {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Concrete `CharSet`-backed `SchemaRule<char>` admitting scalars in
/// `['\u{D700}'..='\u{E0FF}']`.
pub struct SurrogateBridgeCharRule;

impl SpecRule<char> for SurrogateBridgeCharRule {
    type Error = OutsideSurrogateBridge;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: char) -> bool {
        ('\u{D700}' as u32) <= (raw as u32) && (raw as u32) <= ('\u{E0FF}' as u32)
    }

    open spec fn spec_canon(raw: char) -> char {
        raw
    }

    open spec fn spec_carried(val: char) -> bool {
        ('\u{D700}' as u32) <= (val as u32) && (val as u32) <= ('\u{E0FF}' as u32)
    }

    open spec fn spec_error(raw: char) -> OutsideSurrogateBridge {
        OutsideSurrogateBridge
    }

    proof fn lemma_canon_carried(raw: char) {
    }

    proof fn lemma_carried_admits(val: char) {
    }

    proof fn lemma_carried_idempotent(val: char) {
    }
}

impl Rule<char> for SurrogateBridgeCharRule {
    #[expect(
        clippy::as_conversions,
        reason = "char -> u32 scalar widening is lossless"
    )]
    fn refine(raw: char) -> (res: Result<char, OutsideSurrogateBridge>) {
        if ('\u{D700}' as u32) <= (raw as u32) && (raw as u32) <= ('\u{E0FF}' as u32) {
            Ok(raw)
        } else {
            Err(OutsideSurrogateBridge)
        }
    }
}

impl SchemaRule<char> for SurrogateBridgeCharRule {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::CharSet(seq![('\u{D700}', '\u{E0FF}')])
    }

    #[expect(
        clippy::vec_init_then_push,
        reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
    )]
    fn schema() -> (s: Schema) {
        let mut ranges: Vec<(char, char)> = Vec::new();
        ranges.push(('\u{D700}', '\u{E0FF}'));
        proof {
            assert(ranges@ =~= seq![('\u{D700}', '\u{E0FF}')]);
        }
        let cs = crate::kernel::unwrap_proved_some(CharSet::try_new(ranges));
        Schema::char_set(cs)
    }

    proof fn lemma_schema_exact(v: char) {
        let ranges = seq![('\u{D700}', '\u{E0FF}')];
        if spec_ranges_contains(ranges, v) {
            let idx = choose|i: int|
                0 <= i < ranges.len() && ((#[trigger] ranges[i]).0 as u32) <= (v as u32) && (
                v as u32) <= (ranges[i].1 as u32);
            assert(idx == 0);
        }
        if ('\u{D700}' as u32) <= (v as u32) && (v as u32) <= ('\u{E0FF}' as u32) {
            lemma_ranges_contains_at(ranges, 0, v);
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// Named Spike Witnesses (discharged by Verus AND exercised at runtime)
// ═════════════════════════════════════════════════════════════════════════════
/// Witness 1a: `char_succ` bridges the surrogate gap `U+D7FF` -> `U+E000` and
/// marks `['\u{D700}'..='\u{D7FF}']` + `['\u{E000}'..='\u{E0FF}']` as touching.
const fn witness_char_succ_surrogate_gap() -> (out: (Option<char>, bool))
    ensures
        out.0 == Some('\u{E000}'),
        out.1,
        !spec_strictly_separated('\u{D7FF}', '\u{E000}'),
{
    (char_succ('\u{D7FF}'), ranges_touch_or_overlap('\u{D7FF}', '\u{E000}'))
}

/// Witness 1b: `char_succ('\u{10FFFF}') == None` and no range can follow
/// `U+10FFFF` without overlap/rejection.
const fn witness_char_succ_max_boundary() -> (out: (Option<char>, bool))
    ensures
        out.0.is_none(),
        out.1,
        forall|lo2: char| !spec_strictly_separated('\u{10FFFF}', lo2),
{
    (char_succ('\u{10FFFF}'), ranges_touch_or_overlap('\u{10FFFF}', '\u{10FFFF}'))
}

/// Witness 2a: `CharSet::union` merges across the `U+D7FF`/`U+E000` surrogate
/// gap into a single canonical range `['\u{D700}'..='\u{E0FF}']` confluently
/// regardless of operand order.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
)]
fn witness_charset_surrogate_merge_confluent() -> (out: (CharSet, CharSet))
    ensures
        out.0.model() == seq![('\u{D700}', '\u{E0FF}')],
        out.0.model() == out.1.model(),
{
    let mut r_lo: Vec<(char, char)> = Vec::new();
    r_lo.push(('\u{D700}', '\u{D7FF}'));
    let mut r_hi: Vec<(char, char)> = Vec::new();
    r_hi.push(('\u{E000}', '\u{E0FF}'));
    let a = crate::kernel::unwrap_proved_some(CharSet::try_new(r_lo));
    let b = crate::kernel::unwrap_proved_some(CharSet::try_new(r_hi));
    let ab = a.union(&b);
    let ba = b.union(&a);
    proof {
        let expected = seq![('\u{D700}', '\u{E0FF}')];
        assert forall|c: char|
            spec_ranges_contains(ab.model(), c) <==> #[trigger] spec_ranges_contains(
                expected,
                c,
            ) by {
            char_is_scalar(c);
            assert(ab.spec_contains(c) == spec_ranges_contains(ab.model(), c));
            if ab.spec_contains(c) {
                lemma_ranges_contains_at(expected, 0, c);
            }
            if spec_ranges_contains(expected, c) {
                let idx = choose|i: int|
                    0 <= i < expected.len() && ((#[trigger] expected[i]).0 as u32) <= (c as u32)
                        && (c as u32) <= (expected[i].1 as u32);
                assert(idx == 0);
                if (c as u32) <= ('\u{D7FF}' as u32) {
                    lemma_ranges_contains_at(a.model(), 0, c);
                } else {
                    lemma_ranges_contains_at(b.model(), 0, c);
                }
            }
        }
        lemma_canonical_unique(ab.model(), expected);
        lemma_charset_union_confluent(&a, &b, &ab, &ba);
    }
    (ab, ba)
}

/// Witness 2b: `CharSet::try_new` rejects any second range after `U+10FFFF`,
/// and `complement_sample` returns `None` for the full Unicode scalar universe.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
)]
fn witness_charset_u10ffff_boundary() -> (out: (Option<CharSet>, Option<char>))
    ensures
        out.0.is_none(),
        out.1.is_none(),
{
    let mut invalid: Vec<(char, char)> = Vec::new();
    invalid.push(('\u{FFFE}', '\u{10FFFF}'));
    invalid.push(('\u{10FFFF}', '\u{10FFFF}'));
    proof {
        assert(!spec_strictly_separated(invalid@[0].1, invalid@[1].0));
    }
    let rejected = CharSet::try_new(invalid);

    let mut full: Vec<(char, char)> = Vec::new();
    full.push(('\0', '\u{10FFFF}'));
    let all = crate::kernel::unwrap_proved_some(CharSet::try_new(full));
    let sample = all.complement_sample();
    proof {
        if let Some(c) = sample {
            char_is_scalar(c);
            lemma_ranges_contains_at(all.model(), 0, c);
            assert(false);
        }
    }
    (rejected, sample)
}

/// Witness 3: Opaque recursive `BranchList` inside `Schema`:
/// `Union([IntRange(0, 5), Intersection([IntRange(10, 20), IntRange(15, 25)])])`
/// verifies non-empty, `len >= 2`, strict canonical ordering, flatness wrt
/// `BranchKind` (allowing `Intersection` nested inside `Union`), and exact
/// recursive denotation.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
)]
fn witness_recursive_branch_list() -> (s: Schema)
    ensures
        s.model().denotes(SpecSchemaValue::Int(3)),
        s.model().denotes(SpecSchemaValue::Int(17)),
        !s.model().denotes(SpecSchemaValue::Int(12)),
        !s.model().denotes(SpecSchemaValue::Int(30)),
{
    let s_a = IntRangeRule::<0, 5>::schema();
    let s_b = IntRangeRule::<10, 20>::schema();
    let s_c = IntRangeRule::<15, 25>::schema();

    let mut inter_items: Vec<Schema> = Vec::new();
    inter_items.push(s_b);
    inter_items.push(s_c);
    proof {
        let m = inter_items.model();
        assert(m.len() == 2);
        assert(m[0] == (SpecSchema::IntRange { lo: 10, hi: 20 }));
        assert(m[1] == (SpecSchema::IntRange { lo: 15, hi: 25 }));
        assert(spec_schema_lt(m[0], m[1]));
        assert(spec_branch_models_valid(BranchKind::Intersection, m));
    }
    let inter = crate::kernel::unwrap_proved_some(Schema::try_intersection(inter_items));

    let mut union_items: Vec<Schema> = Vec::new();
    union_items.push(s_a);
    union_items.push(inter);
    proof {
        let m = union_items.model();
        assert(m.len() == 2);
        assert(m[0] == (SpecSchema::IntRange { lo: 0, hi: 5 }));
        assert(spec_schema_rank(m[0]) == 1);
        assert(spec_schema_rank(m[1]) == 4);
        assert(spec_schema_lt(m[0], m[1]));
        assert(spec_branch_models_valid(BranchKind::Union, m));
    }
    let union = crate::kernel::unwrap_proved_some(Schema::try_union(union_items));
    proof {
        match union.model() {
            SpecSchema::Union(ub) => {
                assert(ub.len() == 2);
                assert(ub[0] == (SpecSchema::IntRange { lo: 0, hi: 5 }));
                assert(ub[0].denotes(SpecSchemaValue::Int(3)));
                match ub[1] {
                    SpecSchema::Intersection(ib) => {
                        assert(ib.len() == 2);
                        assert(ib[0] == (SpecSchema::IntRange { lo: 10, hi: 20 }));
                        assert(ib[1] == (SpecSchema::IntRange { lo: 15, hi: 25 }));
                        assert forall|i: int| 0 <= i < ib.len() implies (#[trigger] ib[i]).denotes(
                            SpecSchemaValue::Int(17),
                        ) by {
                            if i == 0 {
                            } else {
                                assert(i == 1);
                            }
                        }
                        assert(ub[1].denotes(SpecSchemaValue::Int(17)));
                        assert(!ib[1].denotes(SpecSchemaValue::Int(12)));
                        assert(!ub[1].denotes(SpecSchemaValue::Int(12)));
                        assert(!ub[0].denotes(SpecSchemaValue::Int(12)));
                        assert forall|i: int| 0 <= i < ub.len() implies !(#[trigger] ub[i]).denotes(
                            SpecSchemaValue::Int(12),
                        ) by {
                            if i == 0 {
                            } else {
                                assert(i == 1);
                            }
                        }
                        assert(!ib[0].denotes(SpecSchemaValue::Int(30)));
                        assert(!ub[1].denotes(SpecSchemaValue::Int(30)));
                        assert(!ub[0].denotes(SpecSchemaValue::Int(30)));
                        assert forall|i: int| 0 <= i < ub.len() implies !(#[trigger] ub[i]).denotes(
                            SpecSchemaValue::Int(30),
                        ) by {
                            if i == 0 {
                            } else {
                                assert(i == 1);
                            }
                        }
                    },
                    _ => assert(false),
                }
            },
            _ => assert(false),
        }
    }
    union
}

/// Witness 4a (overlap): `IntRangeRule<0, 10>` and `IntRangeRule<5, 15>`
/// share the concrete witness value `7`, linked via `lemma_schema_exact`.
fn witness_schema_overlap() -> (out: (Schema, Schema))
    ensures
        out.0.model().denotes(SpecSchemaValue::Int(7)),
        out.1.model().denotes(SpecSchemaValue::Int(7)),
        IntRangeRule::<0, 10>::spec_carried(7),
        IntRangeRule::<5, 15>::spec_carried(7),
{
    let s1 = IntRangeRule::<0, 10>::schema();
    let s2 = IntRangeRule::<5, 15>::schema();
    proof {
        IntRangeRule::<0, 10>::lemma_schema_exact(7);
        IntRangeRule::<5, 15>::lemma_schema_exact(7);
    }
    (s1, s2)
}

/// Witness 4b (disjoint): `IntRangeRule<0, 5>` and `IntRangeRule<10, 20>` have
/// empty intersection (`forall|v| !(s1.denotes(v) && s2.denotes(v))`), and
/// `Schema::intersect_int_intervals` evaluates to `Schema::Empty`.
fn witness_schema_disjoint() -> (out: (Schema, Schema, Schema))
    ensures
        forall|v: SpecSchemaValue| !(out.0.model().denotes(v) && out.1.model().denotes(v)),
        out.2.model() == SpecSchema::Empty,
{
    let s1 = IntRangeRule::<0, 5>::schema();
    let s2 = IntRangeRule::<10, 20>::schema();
    let iv1 = crate::kernel::unwrap_proved_some(IntInterval::try_new(0, 5));
    let iv2 = crate::kernel::unwrap_proved_some(IntInterval::try_new(10, 20));
    let inter = Schema::intersect_int_intervals(iv1, iv2);
    proof {
        assert forall|v: SpecSchemaValue| !(s1.model().denotes(v) && s2.model().denotes(v)) by {
            match v {
                SpecSchemaValue::Int(n) => {
                    IntRangeRule::<0, 5>::lemma_schema_exact(n);
                    IntRangeRule::<10, 20>::lemma_schema_exact(n);
                },
                SpecSchemaValue::Char(_) => {},
            }
        }
        assert(inter.model() == SpecSchema::Empty);
    }
    (s1, s2, inter)
}

/// Witness 4c (`Schema::Empty`): denotes no value in `SpecSchemaValue`.
const fn witness_schema_empty() -> (s: Schema)
    ensures
        s.model() == SpecSchema::Empty,
        forall|v: SpecSchemaValue| !s.model().denotes(v),
{
    Schema::empty()
}

} // verus!
impl Clone for Schema {
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl PartialEq for Schema {
    fn eq(&self, other: &Self) -> bool {
        self.verified_eq(other)
    }
}

impl Eq for Schema {}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use core::cmp::Ordering;

    use super::{
        BranchKind, BranchList, CharSet, IntInterval, IntRangeRule, OutOfIntRange,
        OutsideSurrogateBridge, Schema, SchemaRule, SurrogateBridgeCharRule, char_succ,
        ranges_touch_or_overlap, witness_char_succ_max_boundary, witness_char_succ_surrogate_gap,
        witness_charset_surrogate_merge_confluent, witness_charset_u10ffff_boundary,
        witness_recursive_branch_list, witness_schema_disjoint, witness_schema_empty,
        witness_schema_overlap,
    };
    use crate::kernel::traits::{Rule, VerifiedClone, VerifiedEq, VerifiedOrd};

    #[test]
    fn char_succ_surrogate_gap_and_max_boundary() {
        assert_eq!(char_succ('a'), Some('b'));
        assert_eq!(witness_char_succ_surrogate_gap(), (Some('\u{E000}'), true));
        assert_eq!(witness_char_succ_max_boundary(), (None, true));
        assert!(!ranges_touch_or_overlap('a', 'c'));
        assert!(ranges_touch_or_overlap('a', 'b'));
        assert!(!ranges_touch_or_overlap('\u{D7FF}', '\u{E001}'));
    }

    #[test]
    fn charset_validation_membership_union_confluence_and_complement() {
        assert!(CharSet::try_new(vec![]).is_none());
        assert!(CharSet::try_new(vec![('z', 'a')]).is_none());
        assert!(
            CharSet::try_new(vec![('\u{D700}', '\u{D7FF}'), ('\u{E000}', '\u{E0FF}')]).is_none()
        );
        assert_eq!(witness_charset_u10ffff_boundary(), (None, None));

        let (ab, ba) = witness_charset_surrogate_merge_confluent();
        assert_eq!(ab, ba);
        assert_eq!(ab.verified_clone(), ab);
        assert_eq!(ab.as_slice(), &[('\u{D700}', '\u{E0FF}')]);
        assert!(ab.contains('\u{D7FF}'));
        assert!(ab.contains('\u{E000}'));
        assert!(!ab.contains('a'));
        assert_eq!(ab.complement_sample(), Some('\0'));

        let a = CharSet::try_new(vec![('a', 'c'), ('x', 'z')]).expect("canonical a");
        let b = CharSet::try_new(vec![('b', 'b'), ('e', 'f')]).expect("canonical b");
        let u1 = a.union(&b);
        let u2 = b.union(&a);
        assert_eq!(u1, u2);
        assert_eq!(u1.as_slice(), &[('a', 'c'), ('e', 'f'), ('x', 'z')]);
        assert!(u1.contains('f'));
        assert!(!u1.contains('d'));

        let zero_only = CharSet::singleton('\0');
        assert!(zero_only.contains('\0'));
        assert!(!zero_only.contains('\u{1}'));
        assert_eq!(zero_only.complement_sample(), Some('\u{1}'));
    }

    #[test]
    fn branch_list_invariants_and_interval_intersections() {
        assert!(IntInterval::try_new(10, 5).is_none());
        let iv_a = IntInterval::try_new(0, 10).expect("valid");
        let iv_b = IntInterval::try_new(5, 15).expect("valid");
        let iv_c = IntInterval::try_new(20, 30).expect("valid");
        assert_eq!(
            Schema::intersect_int_intervals(iv_a, iv_b),
            Schema::try_int_range(5, 10).expect("valid")
        );
        assert_eq!(
            Schema::intersect_int_intervals(iv_b, iv_a),
            Schema::try_int_range(5, 10).expect("valid")
        );
        assert_eq!(Schema::intersect_int_intervals(iv_a, iv_c), Schema::empty());
        assert!(Schema::try_int_range(5, 0).is_none());

        let r1 = IntRangeRule::<0, 5>::schema();
        let r2 = IntRangeRule::<0, 10>::schema();
        let r3 = IntRangeRule::<1, 5>::schema();
        assert!(BranchList::try_new(BranchKind::Union, vec![r1.clone()]).is_none());
        assert!(Schema::try_union(vec![r1.clone()]).is_none());
        assert!(Schema::try_intersection(vec![r1.clone()]).is_none());
        assert!(Schema::try_union(vec![Schema::empty(), r1.clone()]).is_none());
        assert!(Schema::try_union(vec![r2.clone(), r1.clone()]).is_none());
        assert!(Schema::try_union(vec![r1.clone(), r1.clone()]).is_none());

        let u_valid = Schema::try_union(vec![r1.clone(), r2.clone()]).expect("valid union");
        let i_valid = Schema::try_intersection(vec![r1.clone(), r2.clone()]).expect("valid inter");
        assert!(Schema::try_union(vec![r3.clone(), u_valid.clone()]).is_none());
        assert!(Schema::try_intersection(vec![r3, i_valid.clone()]).is_none());

        let rec = witness_recursive_branch_list();
        let nested_in_inter =
            Schema::try_intersection(vec![r1.clone(), u_valid]).expect("cross-kind ok");
        assert!(rec.verified_eq(&rec.clone()));
        assert!(!rec.verified_eq(&nested_in_inter));
        let empty_s = Schema::empty();
        assert_eq!(empty_s.verified_clone(), empty_s);
        assert_eq!(i_valid.clone(), i_valid);

        let bl = BranchList::try_new(BranchKind::Union, vec![r1, r2]).expect("valid branch list");
        assert_eq!(bl.kind(), BranchKind::Union);
        assert_eq!(bl.len(), 2);
    }

    #[test]
    fn schema_total_ordering_covers_all_variant_pairs() {
        let empty = witness_schema_empty();
        let r1 = IntRangeRule::<0, 5>::schema();
        let r2 = IntRangeRule::<0, 10>::schema();
        let r3 = IntRangeRule::<1, 5>::schema();
        let cs1 = Schema::char_set(CharSet::try_new(vec![('a', 'b')]).expect("cs1"));
        let cs2 = Schema::char_set(CharSet::try_new(vec![('a', 'c')]).expect("cs2"));
        let cs3 = Schema::char_set(CharSet::try_new(vec![('b', 'c')]).expect("cs3"));
        let cs_long =
            Schema::char_set(CharSet::try_new(vec![('a', 'b'), ('d', 'e')]).expect("cs_long"));
        let u1 = Schema::try_union(vec![r1.clone(), r2.clone()]).expect("u1");
        let u2 = Schema::try_union(vec![r1.clone(), r3.clone()]).expect("u2");
        let u3 = Schema::try_union(vec![r1.clone(), r2.clone(), r3.clone()]).expect("u3");
        let inter = Schema::try_intersection(vec![r1.clone(), r2.clone()]).expect("inter");

        // Cross-variant ordering across all 5 variants (both directions).
        let ladder = [empty, r1.clone(), cs1.clone(), u1.clone(), inter];
        for (i, lhs) in ladder.iter().enumerate() {
            assert_eq!(lhs.verified_cmp(lhs), Ordering::Equal);
            for rhs in ladder.iter().skip(i + 1) {
                assert_eq!(lhs.verified_cmp(rhs), Ordering::Less);
                assert_eq!(rhs.verified_cmp(lhs), Ordering::Greater);
            }
        }
        assert_eq!(cs1.clone(), cs1);

        // Within-variant IntRange, CharSet, and BranchList comparisons.
        assert_eq!(r1.verified_cmp(&r3), Ordering::Less);
        assert_eq!(r3.verified_cmp(&r1), Ordering::Greater);
        assert_eq!(r1.verified_cmp(&r2), Ordering::Less);
        assert_eq!(r2.verified_cmp(&r1), Ordering::Greater);

        assert_eq!(cs1.verified_cmp(&cs3), Ordering::Less);
        assert_eq!(cs3.verified_cmp(&cs1), Ordering::Greater);
        assert_eq!(cs1.verified_cmp(&cs2), Ordering::Less);
        assert_eq!(cs2.verified_cmp(&cs1), Ordering::Greater);
        assert_eq!(cs1.verified_cmp(&cs_long), Ordering::Less);
        assert_eq!(cs_long.verified_cmp(&cs1), Ordering::Greater);

        assert_eq!(u1.verified_cmp(&u2), Ordering::Less);
        assert_eq!(u2.verified_cmp(&u1), Ordering::Greater);
        assert_eq!(u1.verified_cmp(&u3), Ordering::Less);
        assert_eq!(u3.verified_cmp(&u1), Ordering::Greater);
    }

    #[test]
    fn schema_rule_exactness_and_named_witnesses() {
        assert_eq!(IntRangeRule::<0, 10>::refine(7), Ok(7));
        assert_eq!(IntRangeRule::<0, 10>::refine(-1), Err(OutOfIntRange));
        assert_eq!(IntRangeRule::<0, 10>::refine(11), Err(OutOfIntRange));

        assert_eq!(SurrogateBridgeCharRule::refine('\u{D7FF}'), Ok('\u{D7FF}'));
        assert_eq!(SurrogateBridgeCharRule::refine('\u{E000}'), Ok('\u{E000}'));
        assert_eq!(
            SurrogateBridgeCharRule::refine('A'),
            Err(OutsideSurrogateBridge)
        );
        assert_eq!(
            SurrogateBridgeCharRule::refine('\u{F000}'),
            Err(OutsideSurrogateBridge)
        );
        let bridge_schema = SurrogateBridgeCharRule::schema();
        assert_eq!(
            bridge_schema,
            Schema::char_set(CharSet::try_new(vec![('\u{D700}', '\u{E0FF}')]).expect("valid"))
        );

        let (o1, o2) = witness_schema_overlap();
        assert_eq!(o1.verified_cmp(&o2), Ordering::Less);

        let (d1, d2, d_inter) = witness_schema_disjoint();
        assert_eq!(d1.verified_cmp(&d2), Ordering::Less);
        assert_eq!(d_inter, Schema::empty());
    }
}
