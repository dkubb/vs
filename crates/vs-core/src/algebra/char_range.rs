//! Layer 2 self-hosted inclusive Unicode scalar range `CharRange` and
//! surrogate-aware scalar successor `char_succ` (`ARC-L2-01`, `VS-SELF-01`,
//! `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Built via Layer 1 [`crate::record_core!`] over `(lo: char, hi: char)`
//! enforcing `lo <= hi`. `char_succ` skips the UTF-16 surrogate gap
//! (`U+D7FF` -> `Some(U+E000)`) and terminates at `char::MAX`
//! (`U+10FFFF` -> `None`), so `is_adjacent_or_overlapping` and
//! `merge_if_touching` are exact over the discrete Unicode scalar universe.

#[cfg(verus_only)]
use crate::kernel::Model;
use crate::kernel::Refined;
use crate::trusted_std::char_from_u32;
use vstd::prelude::*;

crate::record_core! {
    /// Inclusive non-empty Unicode scalar range (`lo <= hi`) (`ARC-L2-01`, `VS-SELF-01`).
    ///
    /// Self-hosted on Layer 1 [`crate::record_core!`] over `(lo: char, hi: char)`.
    /// Inverted ranges (`lo > hi`) are rejected by [`CharRange::try_new`] with
    /// [`CharRangeError::Inverted`].
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::{CharRange, CharRangeError, char_succ};
    ///
    /// let lower = CharRange::try_new('a', 'f').unwrap();
    /// let upper = CharRange::try_new('g', 'z').unwrap();
    /// assert!(lower.contains('c'));
    /// assert!(lower.is_adjacent_or_overlapping(&upper));
    /// assert_eq!(
    ///     lower.merge_if_touching(&upper),
    ///     Some(CharRange::try_new('a', 'z').unwrap())
    /// );
    /// assert_eq!(char_succ('\u{D7FF}'), Some('\u{E000}'));
    /// assert_eq!(char_succ(char::MAX), None);
    /// assert_eq!(CharRange::try_new('z', 'a'), Err(CharRangeError::Inverted));
    /// ```
    ///
    /// External callers cannot bypass [`CharRange::try_new`] via tuple construction:
    ///
    /// ```compile_fail
    /// let _bypass = vs_core::CharRange(todo!());
    /// ```
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct CharRange {
        /// Lower Unicode scalar endpoint (inclusive).
        lo: char,
        /// Upper Unicode scalar endpoint (inclusive).
        hi: char,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(CharRangeError::Inverted)
        }
    }

    verified(Clone, Eq, Ord)

    /// Error returned by [`CharRange::try_new`] when `lo > hi`.
    #[derive(Clone, Copy)]
    error CharRangeError {
        /// Lower scalar endpoint exceeds upper scalar endpoint.
        Inverted => "lower char must not exceed upper char",
    }
}

verus! {

/// Mathematical successor on the Unicode scalar universe (`ARC-L2-01`).
///
/// Maps `'\u{D7FF}'` to `Some('\u{E000}')` (bridging the surrogate gap),
/// `'\u{10FFFF}'` (`char::MAX`) to `None`, and every other scalar `c` to
/// `Some(((c as u32) + 1) as char)`.
pub open spec fn spec_char_succ(c: char) -> Option<char> {
    if c == '\u{D7FF}' {
        Some('\u{E000}')
    } else if c == '\u{10FFFF}' {
        None
    } else {
        Some((((c as u32) + 1) as u32) as char)
    }
}

/// Proof that `spec_char_succ(c)` is the immediate successor of `c` in the
/// Unicode scalar order (no `char` lies strictly between `c` and `s`, and
/// `None` occurs iff `c == char::MAX`).
pub proof fn lemma_char_succ_exact(c: char)
    ensures
        match spec_char_succ(c) {
            Some(s) => (c as u32) < (s as u32) && (forall|mid: char|
                !((c as u32) < (#[trigger] (mid as u32)) && (mid as u32) < (s as u32))),
            None => c == '\u{10FFFF}' && (forall|other: char|
                (#[trigger] (other as u32)) <= (c as u32)),
        },
{
    vstd::utf8::char_is_scalar(c);
    if c == '\u{D7FF}' {
        assert forall|mid: char|
            !((c as u32) < (#[trigger] (mid as u32)) && (mid as u32) < (0xE000u32)) by {
            vstd::utf8::char_is_scalar(mid);
        };
    } else if c == '\u{10FFFF}' {
        assert forall|other: char| (#[trigger] (other as u32)) <= (c as u32) by {
            vstd::utf8::char_is_scalar(other);
        };
    } else {
        let next_u32 = ((c as u32) + 1) as u32;
        assert(vstd::utf8::is_scalar(next_u32));
        let s = next_u32 as char;
        assert((s as u32) == next_u32);
    }
}

/// Verified Unicode scalar successor (`ARC-L2-01`, `VS-SELF-01`).
///
/// Maps `'\u{D7FF}'` across the UTF-16 surrogate gap to `Some('\u{E000}')`,
/// maps `char::MAX` (`'\u{10FFFF}'`) to `None`, and increments every other
/// scalar by `1`.
#[inline]
#[must_use]
pub const fn char_succ(c: char) -> (out: Option<char>)
    ensures
        out == spec_char_succ(c),
        match out {
            Some(s) => (c as u32) < (s as u32) && (forall|mid: char|
                !((c as u32) < (#[trigger] (mid as u32)) && (mid as u32) < (s as u32))),
            None => c == '\u{10FFFF}' && (forall|other: char|
                (#[trigger] (other as u32)) <= (c as u32)),
        },
{
    proof {
        lemma_char_succ_exact(c);
    }
    if c == '\u{D7FF}' {
        Some('\u{E000}')
    } else if c == '\u{10FFFF}' {
        None
    } else {
        #[expect(
            clippy::as_conversions,
            reason = "every Rust char is a lossless Unicode scalar in 0..=0x10FFFF"
        )]
        let code = c as u32;
        let next_code = code.wrapping_add(1);
        proof {
            vstd::utf8::char_is_scalar(c);
            assert(code < 0x10FFFFu32);
            assert(next_code == (code + 1) as u32);
            assert(vstd::utf8::is_scalar(next_code));
        }
        let out = char_from_u32(next_code);
        proof {
            match out {
                Some(s) => {
                    vstd::utf8::char_u32_cast(s, next_code);
                },
                None => {},
            }
        }
        out
    }
}

/// Mathematical predecessor on the Unicode scalar universe (`ARC-L2-01`).
///
/// Maps `'\u{E000}'` to `Some('\u{D7FF}')` (bridging the surrogate gap
/// backwards), `'\0'` (`U+0000`) to `None`, and every other scalar `c` to
/// `Some(((c as u32) - 1) as char)`.
pub open spec fn spec_char_pred(c: char) -> Option<char> {
    if c == '\u{E000}' {
        Some('\u{D7FF}')
    } else if c == '\0' {
        None
    } else {
        Some((((c as u32) - 1) as u32) as char)
    }
}

/// Proof that `spec_char_pred(c)` is the immediate predecessor of `c` in the
/// Unicode scalar order (no `char` lies strictly between `p` and `c`, and
/// `None` occurs iff `c == '\0'`).
pub proof fn lemma_char_pred_exact(c: char)
    ensures
        match spec_char_pred(c) {
            Some(p) => (p as u32) < (c as u32) && (forall|mid: char|
                !((p as u32) < (#[trigger] (mid as u32)) && (mid as u32) < (c as u32))),
            None => c == '\0' && (forall|other: char| (c as u32) <= (#[trigger] (other as u32))),
        },
{
    vstd::utf8::char_is_scalar(c);
    if c == '\u{E000}' {
        assert forall|mid: char|
            !((0xD7FFu32) < (#[trigger] (mid as u32)) && (mid as u32) < (c as u32)) by {
            vstd::utf8::char_is_scalar(mid);
        };
    } else if c == '\0' {
        assert forall|other: char| (c as u32) <= (#[trigger] (other as u32)) by {
            vstd::utf8::char_is_scalar(other);
        };
    } else {
        let prev_u32 = ((c as u32) - 1) as u32;
        assert(vstd::utf8::is_scalar(prev_u32));
        let p = prev_u32 as char;
        assert((p as u32) == prev_u32);
    }
}

/// Proves that `spec_char_succ` and `spec_char_pred` are exact partial inverses
/// across the Unicode scalar universe (including across `U+D7FF` <-> `U+E000`).
pub proof fn lemma_char_succ_pred_inverse(c: char)
    ensures
        match spec_char_succ(c) {
            Some(s) => spec_char_pred(s) == Some(c),
            None => true,
        },
        match spec_char_pred(c) {
            Some(p) => spec_char_succ(p) == Some(c),
            None => true,
        },
{
    vstd::utf8::char_is_scalar(c);
    lemma_char_succ_exact(c);
    lemma_char_pred_exact(c);
    match spec_char_succ(c) {
        Some(s) => {
            lemma_char_pred_exact(s);
            if c == '\u{D7FF}' {
                assert(s == '\u{E000}');
            } else {
                let next_u32 = ((c as u32) + 1) as u32;
                assert(vstd::utf8::is_scalar(next_u32));
                assert((s as u32) == next_u32);
                assert(s != '\0');
                assert(s != '\u{E000}');
                let back_u32 = ((s as u32) - 1) as u32;
                assert(back_u32 == c as u32);
                assert((back_u32 as char) == c);
            }
        },
        None => {},
    }
    match spec_char_pred(c) {
        Some(p) => {
            lemma_char_succ_exact(p);
            if c == '\u{E000}' {
                assert(p == '\u{D7FF}');
            } else {
                let prev_u32 = ((c as u32) - 1) as u32;
                assert(vstd::utf8::is_scalar(prev_u32));
                assert((p as u32) == prev_u32);
                assert(p != '\u{10FFFF}');
                assert(p != '\u{D7FF}');
                let fwd_u32 = ((p as u32) + 1) as u32;
                assert(fwd_u32 == c as u32);
                assert((fwd_u32 as char) == c);
            }
        },
        None => {},
    }
}

/// Verified Unicode scalar predecessor (`ARC-L2-01`, `VS-SELF-01`).
///
/// Maps `'\u{E000}'` across the UTF-16 surrogate gap to `Some('\u{D7FF}')`,
/// maps `'\0'` (`U+0000`) to `None`, and decrements every other scalar by `1`.
#[inline]
#[must_use]
pub const fn char_pred(c: char) -> (out: Option<char>)
    ensures
        out == spec_char_pred(c),
        match out {
            Some(p) => (p as u32) < (c as u32) && (forall|mid: char|
                !((p as u32) < (#[trigger] (mid as u32)) && (mid as u32) < (c as u32))),
            None => c == '\0' && (forall|other: char| (c as u32) <= (#[trigger] (other as u32))),
        },
{
    proof {
        lemma_char_pred_exact(c);
    }
    if c == '\u{E000}' {
        Some('\u{D7FF}')
    } else if c == '\0' {
        None
    } else {
        #[expect(
            clippy::as_conversions,
            reason = "every Rust char is a lossless Unicode scalar in 0..=0x10FFFF"
        )]
        let code = c as u32;
        let prev_code = code.wrapping_sub(1);
        proof {
            vstd::utf8::char_is_scalar(c);
            assert(code > 0u32);
            assert(prev_code == (code - 1) as u32);
            assert(vstd::utf8::is_scalar(prev_code));
        }
        let out = char_from_u32(prev_code);
        proof {
            match out {
                Some(p) => {
                    vstd::utf8::char_u32_cast(p, prev_code);
                },
                None => {},
            }
        }
        out
    }
}

/// True iff `hi` reaches or touches `target_lo` without leaving a Unicode
/// scalar gap strictly between `hi` and `target_lo`.
#[inline]
const fn range_reaches(hi: char, target_lo: char) -> (ok: bool)
    ensures
        ok <==> match spec_char_succ(hi) {
            Some(s) => target_lo <= s,
            None => true,
        },
{
    match char_succ(hi) {
        Some(s) => target_lo <= s,
        None => true,
    }
}

impl CharRange {
    /// Logical membership predicate for a character range model.
    pub open spec fn spec_contains(bounds: (char, char), c: char) -> bool {
        bounds.0 <= c && c <= bounds.1
    }

    /// Exact mathematical intersection of two character ranges.
    pub open spec fn spec_intersect(lhs: (char, char), rhs: (char, char)) -> Option<(char, char)> {
        let lo = if lhs.0 >= rhs.0 {
            lhs.0
        } else {
            rhs.0
        };
        let hi = if lhs.1 <= rhs.1 {
            lhs.1
        } else {
            rhs.1
        };
        if lo <= hi {
            Some((lo, hi))
        } else {
            None
        }
    }

    /// True iff `lhs` and `rhs` overlap or are immediately adjacent in the
    /// Unicode scalar order (including across the `U+D7FF`/`U+E000` surrogate
    /// gap), so their union is a single contiguous `CharRange`.
    pub open spec fn spec_is_adjacent_or_overlapping(lhs: (char, char), rhs: (char, char)) -> bool {
        (match spec_char_succ(lhs.1) {
            Some(s) => rhs.0 <= s,
            None => true,
        }) && (match spec_char_succ(rhs.1) {
            Some(s) => lhs.0 <= s,
            None => true,
        })
    }

    /// Crate-internal proof-carrying constructor for verified Layer 2 algebra
    /// operations (`ARC-L2-01`).
    #[inline]
    pub(crate) const fn from_proven(lo: char, hi: char) -> (out: Self)
        requires
            lo <= hi,
        ensures
            out.model() == (lo, hi),
    {
        Self(Refined::from_proven((lo, hi)))
    }

    /// Construct a singleton range admitting only `c` (`c..=c`).
    #[inline]
    #[must_use]
    pub const fn single(c: char) -> (out: Self)
        ensures
            out.model() == (c, c),
            forall|ch: char| Self::spec_contains(out.model(), ch) <==> ch == c,
    {
        Self::from_proven(c, c)
    }

    /// Construct the full Unicode scalar range `'\0'..=char::MAX`.
    #[inline]
    #[must_use]
    pub const fn full() -> (out: Self)
        ensures
            out.model() == ('\0', '\u{10FFFF}'),
            forall|ch: char| Self::spec_contains(out.model(), ch),
    {
        proof {
            assert forall|ch: char| Self::spec_contains(('\0', '\u{10FFFF}'), ch) by {
                vstd::utf8::char_is_scalar(ch);
            };
        }
        Self::from_proven('\0', '\u{10FFFF}')
    }

    /// Test whether `c` lies inside `self` (`*self.lo() <= c <= *self.hi()`).
    #[inline]
    #[must_use]
    pub const fn contains(&self, c: char) -> (ok: bool)
        ensures
            ok <==> Self::spec_contains(self.model(), c),
    {
        *self.lo() <= c && c <= *self.hi()
    }

    /// Compute the exact intersection of `self` and `other`, returning `None`
    /// when the ranges are disjoint.
    #[inline]
    #[must_use]
    pub const fn intersect(&self, other: &Self) -> (out: Option<Self>)
        ensures
            out.model() == Self::spec_intersect(self.model(), other.model()),
            match out {
                Some(r) => forall|c: char|
                    Self::spec_contains(r.model(), c) <==> (Self::spec_contains(self.model(), c)
                        && Self::spec_contains(other.model(), c)),
                None => forall|c: char|
                    !(Self::spec_contains(self.model(), c) && Self::spec_contains(
                        other.model(),
                        c,
                    )),
            },
    {
        let lo = if *self.lo() >= *other.lo() {
            *self.lo()
        } else {
            *other.lo()
        };
        let hi = if *self.hi() <= *other.hi() {
            *self.hi()
        } else {
            *other.hi()
        };
        if lo <= hi {
            Some(Self(Refined::from_proven((lo, hi))))
        } else {
            None
        }
    }

    /// Test whether `self` and `other` overlap or are immediately adjacent in
    /// the Unicode scalar order (including `U+D7FF` adjacent to `U+E000`).
    #[inline]
    #[must_use]
    pub const fn is_adjacent_or_overlapping(&self, other: &Self) -> (ok: bool)
        ensures
            ok <==> Self::spec_is_adjacent_or_overlapping(self.model(), other.model()),
    {
        range_reaches(*self.hi(), *other.lo()) && range_reaches(*other.hi(), *self.lo())
    }

    /// Merge `self` and `other` into a single exact range if they overlap or
    /// are immediately adjacent in the Unicode scalar order; otherwise return
    /// `None`.
    #[inline]
    #[must_use]
    pub const fn merge_if_touching(&self, other: &Self) -> (out: Option<Self>)
        ensures
            out.is_some() <==> Self::spec_is_adjacent_or_overlapping(self.model(), other.model()),
            match out {
                Some(merged) => {
                    let lo = if self.model().0 <= other.model().0 {
                        self.model().0
                    } else {
                        other.model().0
                    };
                    let hi = if self.model().1 >= other.model().1 {
                        self.model().1
                    } else {
                        other.model().1
                    };
                    merged.model() == (lo, hi) && (forall|c: char|
                        Self::spec_contains(merged.model(), c) <==> (Self::spec_contains(
                            self.model(),
                            c,
                        ) || Self::spec_contains(other.model(), c)))
                },
                None => exists|gap: char|
                    !Self::spec_contains(self.model(), gap) && !Self::spec_contains(
                        other.model(),
                        gap,
                    ) && ((self.model().1 < gap && gap < other.model().0) || (other.model().1 < gap
                        && gap < self.model().0)),
            },
    {
        if self.is_adjacent_or_overlapping(other) {
            let lo = if *self.lo() <= *other.lo() {
                *self.lo()
            } else {
                *other.lo()
            };
            let hi = if *self.hi() >= *other.hi() {
                *self.hi()
            } else {
                *other.hi()
            };
            proof {
                self.lemma_wf();
                other.lemma_wf();
                lemma_char_succ_exact(self.model().1);
                lemma_char_succ_exact(other.model().1);
            }
            Some(Self(Refined::from_proven((lo, hi))))
        } else {
            proof {
                self.lemma_wf();
                other.lemma_wf();
                lemma_char_succ_exact(self.model().1);
                lemma_char_succ_exact(other.model().1);
                match spec_char_succ(self.model().1) {
                    Some(s) => {
                        if s < other.model().0 {
                            assert(!Self::spec_contains(self.model(), s));
                            assert(!Self::spec_contains(other.model(), s));
                            assert(self.model().1 < s && s < other.model().0);
                        } else {
                            match spec_char_succ(other.model().1) {
                                Some(t) => {
                                    assert(!Self::spec_contains(self.model(), t));
                                    assert(!Self::spec_contains(other.model(), t));
                                    assert(other.model().1 < t && t < self.model().0);
                                },
                                None => {},
                            }
                        }
                    },
                    None => {
                        match spec_char_succ(other.model().1) {
                            Some(t) => {
                                assert(!Self::spec_contains(self.model(), t));
                                assert(!Self::spec_contains(other.model(), t));
                                assert(other.model().1 < t && t < self.model().0);
                            },
                            None => {},
                        }
                    },
                }
            }
            None
        }
    }
}

} // verus!

#[cfg(any(test, verus_only))]
verus! {

/// Proof witness: merging across the Unicode surrogate gap (`U+D7FF` and
/// `U+E000`) succeeds and produces an exact contiguous range.
const fn witness_surrogate_gap_merge() -> (out: Option<CharRange>)
    ensures
        out.is_some(),
        out.model() == Some(('\u{D7FF}', '\u{E000}')),
{
    let lo = CharRange::single('\u{D7FF}');
    let hi = CharRange::single('\u{E000}');
    lo.merge_if_touching(&hi)
}

/// Proof witness: touching ranges at `char::MAX` merge cleanly without overflow.
const fn witness_char_max_merge() -> (out: Option<CharRange>)
    ensures
        out.is_some(),
        out.model() == Some(('\u{10FFFE}', '\u{10FFFF}')),
{
    let prev = CharRange::single('\u{10FFFE}');
    let max = CharRange::single('\u{10FFFF}');
    prev.merge_if_touching(&max)
}

} // verus!

#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use core::cmp::Ordering;
    use core::mem::{align_of, size_of};

    use super::{
        CharRange, CharRangeError, char_pred, char_succ, witness_char_max_merge,
        witness_surrogate_gap_merge,
    };
    use crate::kernel::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn assert_stable<T: Model + StableModel>() {}

    #[test]
    fn char_succ_and_pred_boundaries_surrogate_gap_and_max() {
        assert_eq!(char_succ('\0'), Some('\u{1}'));
        assert_eq!(char_succ('a'), Some('b'));
        assert_eq!(char_succ('\u{D7FE}'), Some('\u{D7FF}'));
        assert_eq!(char_succ('\u{D7FF}'), Some('\u{E000}'));
        assert_eq!(char_succ('\u{E000}'), Some('\u{E001}'));
        assert_eq!(char_succ('\u{10FFFE}'), Some(char::MAX));
        assert_eq!(char_succ(char::MAX), None);

        assert_eq!(char_pred('\0'), None);
        assert_eq!(char_pred('\u{1}'), Some('\0'));
        assert_eq!(char_pred('b'), Some('a'));
        assert_eq!(char_pred('\u{D7FF}'), Some('\u{D7FE}'));
        assert_eq!(char_pred('\u{E000}'), Some('\u{D7FF}'));
        assert_eq!(char_pred('\u{E001}'), Some('\u{E000}'));
        assert_eq!(char_pred(char::MAX), Some('\u{10FFFE}'));

        let all = CharRange::full();
        assert_eq!((*all.lo(), *all.hi()), ('\0', char::MAX));
        assert!(all.contains('\0'));
        assert!(all.contains('\u{D7FF}'));
        assert!(all.contains('\u{E000}'));
        assert!(all.contains(char::MAX));
    }

    #[test]
    fn try_new_single_contains_and_inverted_rejection() {
        assert_stable::<CharRange>();
        assert_eq!(size_of::<CharRange>(), size_of::<(char, char)>());
        assert_eq!(align_of::<CharRange>(), align_of::<(char, char)>());

        assert_eq!(CharRange::try_new('z', 'a'), Err(CharRangeError::Inverted));
        assert_eq!(
            CharRange::try_new('\u{E000}', '\u{D7FF}'),
            Err(CharRangeError::Inverted)
        );
        assert_eq!(
            CharRange::try_new(char::MAX, '\0'),
            Err(CharRangeError::Inverted)
        );
        assert_eq!(
            CharRangeError::Inverted.to_string(),
            "lower char must not exceed upper char"
        );

        let a_to_f = CharRange::try_new('a', 'f').expect("'a' <= 'f'");
        assert_eq!((*a_to_f.lo(), *a_to_f.hi()), ('a', 'f'));
        assert_eq!(a_to_f.into_parts(), ('a', 'f'));
        assert!(!a_to_f.contains('`'));
        assert!(a_to_f.contains('a'));
        assert!(a_to_f.contains('d'));
        assert!(a_to_f.contains('f'));
        assert!(!a_to_f.contains('g'));

        let only_max = CharRange::single(char::MAX);
        assert!(only_max.contains(char::MAX));
        assert!(!only_max.contains('\u{10FFFE}'));
    }

    #[test]
    fn intersect_overlap_and_disjoint() {
        let a = CharRange::try_new('a', 'm').expect("'a' <= 'm'");
        let b = CharRange::try_new('g', 'z').expect("'g' <= 'z'");
        let c = CharRange::try_new('n', 'z').expect("'n' <= 'z'");

        assert_eq!(
            a.intersect(&b),
            Some(CharRange::try_new('g', 'm').expect("'g' <= 'm'"))
        );
        assert_eq!(
            b.intersect(&a),
            Some(CharRange::try_new('g', 'm').expect("'g' <= 'm'"))
        );
        assert_eq!(a.intersect(&c), None);
        assert_eq!(c.intersect(&a), None);
    }

    #[test]
    fn adjacency_and_merge_including_surrogate_gap_and_char_max() {
        let a_to_c = CharRange::try_new('a', 'c').expect("'a' <= 'c'");
        let d_to_f = CharRange::try_new('d', 'f').expect("'d' <= 'f'");
        let e_to_g = CharRange::try_new('e', 'g').expect("'e' <= 'g'");
        let b_to_e = CharRange::try_new('b', 'e').expect("'b' <= 'e'");

        // Adjacent both orders
        assert!(a_to_c.is_adjacent_or_overlapping(&d_to_f));
        assert!(d_to_f.is_adjacent_or_overlapping(&a_to_c));
        assert_eq!(
            a_to_c.merge_if_touching(&d_to_f),
            Some(CharRange::try_new('a', 'f').expect("'a' <= 'f'"))
        );
        assert_eq!(
            d_to_f.merge_if_touching(&a_to_c),
            Some(CharRange::try_new('a', 'f').expect("'a' <= 'f'"))
        );

        // Overlapping
        assert!(a_to_c.is_adjacent_or_overlapping(&b_to_e));
        assert_eq!(
            a_to_c.merge_if_touching(&b_to_e),
            Some(CharRange::try_new('a', 'e').expect("'a' <= 'e'"))
        );

        // Strictly separated both orders
        assert!(!a_to_c.is_adjacent_or_overlapping(&e_to_g));
        assert!(!e_to_g.is_adjacent_or_overlapping(&a_to_c));
        assert_eq!(a_to_c.merge_if_touching(&e_to_g), None);
        assert_eq!(e_to_g.merge_if_touching(&a_to_c), None);

        // Surrogate gap merge (U+D7FF adjacent to U+E000)
        assert_eq!(
            witness_surrogate_gap_merge(),
            Some(CharRange::try_new('\u{D7FF}', '\u{E000}').expect("U+D7FF <= U+E000"))
        );
        let pre_surr = CharRange::try_new('\u{D7F0}', '\u{D7FF}').expect("valid");
        let post_surr = CharRange::try_new('\u{E000}', '\u{E010}').expect("valid");
        assert!(pre_surr.is_adjacent_or_overlapping(&post_surr));
        assert!(post_surr.is_adjacent_or_overlapping(&pre_surr));
        assert_eq!(
            pre_surr.merge_if_touching(&post_surr),
            Some(CharRange::try_new('\u{D7F0}', '\u{E010}').expect("valid"))
        );

        // char::MAX adjacency, overlap, and disjointness both orders
        assert_eq!(
            witness_char_max_merge(),
            Some(CharRange::try_new('\u{10FFFE}', char::MAX).expect("valid"))
        );
        let max_only = CharRange::single(char::MAX);
        assert!(max_only.is_adjacent_or_overlapping(&max_only));
        assert_eq!(max_only.merge_if_touching(&max_only), Some(max_only));
        assert!(!a_to_c.is_adjacent_or_overlapping(&max_only));
        assert!(!max_only.is_adjacent_or_overlapping(&a_to_c));
        assert_eq!(max_only.merge_if_touching(&a_to_c), None);
    }

    #[test]
    fn verified_clone_eq_ord() {
        let lo = CharRange::try_new('a', 'f').expect("'a' <= 'f'");
        let hi = CharRange::try_new('g', 'z').expect("'g' <= 'z'");

        assert_eq!(lo.verified_clone(), lo);
        assert!(lo.verified_eq(&lo));
        assert!(!lo.verified_eq(&hi));
        assert_eq!(lo.verified_cmp(&lo), Ordering::Equal);
        assert_eq!(lo.verified_cmp(&hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(&lo), Ordering::Greater);
    }
}
