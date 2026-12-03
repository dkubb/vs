//! Layer 1 core [`ClosedSet`] bijection contract and runtime table verifier
//! (`ARC-L1-04`, `ARC-MIG-01`, `VS-PRIM-06`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! A closed set declares a finite, non-empty, alias-free bijection between
//! wire strings and enum variants through a **single authoritative**
//! [`ClosedSet::members`] table linked pointwise to `ClosedSet::spec_members`
//! (replacing legacy `ClosedSet::MEMBERS` so no diverging shadow table can
//! exist).
//!
//! - Under Verus, `ClosedSet::lemma_table_wf` and `ClosedSet::lemma_bijection`
//!   discharge non-emptiness, pairwise wire/variant injectivity, and total
//!   variant coverage statically at verification time.
//! - Under ordinary non-Verus Rust, hand-written implementations can call
//!   [`verify_table`] in tests to mechanically check every runtime-observable
//!   obligation against [`ClosedSet::members`].

use crate::kernel::traits::{Model, StableModel};
use alloc::vec::Vec;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;

verus! {

/// Constructive closed-set contract linking a single authoritative executable
/// member table to a proved total bijection (`ARC-L1-04`, `VS-PRIM-06`,
/// `VS-VERUS-02`).
///
/// [`Self::members`] is the single executable source of truth linked pointwise
/// to `Self::spec_members` — there is no separate `const MEMBERS` table that
/// could diverge from the specification.
pub trait ClosedSet: Copy + PartialEq + Sized + 'static {
    /// Abstract mathematical member table `(wire_string, variant)` in
    /// declaration order.
    spec fn spec_members() -> Seq<(Seq<char>, Self)>;

    /// Total slot index of `self` in [`Self::spec_members`].
    spec fn spec_index(self) -> int;

    /// Single authoritative executable table linked directly to
    /// `spec_members()` (no separate `const MEMBERS` that could diverge).
    #[must_use]
    fn members() -> (table: &'static [(&'static str, Self)])
        ensures
            table@.len() == Self::spec_members().len(),
            forall|i: int|
                #![trigger table@[i]]
                #![trigger Self::spec_members()[i]]
                0 <= i < table@.len() ==> table@[i].0@ == Self::spec_members()[i].0 && table@[i].1
                    == Self::spec_members()[i].1,
    ;

    /// Total fallible indexed access (no erased bounds precondition).
    #[expect(
        clippy::indexing_slicing,
        clippy::if_then_some_else_none,
        reason = "guarded by `idx < table.len()` and proved in-bounds by Verus without closure spec plumbing"
    )]
    #[must_use]
    fn member_at(idx: usize) -> (entry: Option<(&'static str, Self)>)
        ensures
            match entry {
                Some((s, v)) => idx < Self::spec_members().len() && s@
                    == Self::spec_members()[idx as int].0 && v
                    == Self::spec_members()[idx as int].1,
                None => idx >= Self::spec_members().len(),
            },
    {
        let table = Self::members();
        if idx < table.len() {
            Some(table[idx])
        } else {
            None
        }
    }

    /// Parameterless non-emptiness and table injectivity.
    proof fn lemma_table_wf()
        ensures
            Self::spec_members().len() > 0,
            forall|i: int, j: int|
                0 <= i < j < Self::spec_members().len() ==> (#[trigger] Self::spec_members()[i]).0
                    != (#[trigger] Self::spec_members()[j]).0 && Self::spec_members()[i].1
                    != Self::spec_members()[j].1,
    ;

    /// Total variant coverage (`Self <-> 0..spec_members().len()`).
    proof fn lemma_bijection(v: Self)
        ensures
            0 <= Self::spec_index(v) < Self::spec_members().len(),
            Self::spec_members()[Self::spec_index(v)].1 == v,
    ;

    /// Verified total index lookup (`0..spec_members().len()`).
    #[must_use]
    fn index_of(self) -> (idx: usize)
        ensures
            idx as int == Self::spec_index(self),
            idx < Self::spec_members().len(),
    ;

    /// Verified total lossless wire-string inverse.
    #[must_use]
    fn as_str(self) -> (s: &'static str)
        ensures
            s@ == Self::spec_members()[Self::spec_index(self)].0,
    ;
}

/// Corollary of [`ClosedSet::lemma_bijection`]: `spec_index` is injective.
pub proof fn lemma_closed_set_index_injective<E: ClosedSet>(a: E, b: E)
    ensures
        (E::spec_index(a) == E::spec_index(b)) <==> (a == b),
{
    E::lemma_bijection(a);
    E::lemma_bijection(b);
}

/// Corollary of [`ClosedSet::lemma_table_wf`] and [`ClosedSet::lemma_bijection`]:
/// every table slot round-trips through `spec_index`.
pub proof fn lemma_closed_set_member_index_roundtrip<E: ClosedSet>(i: int)
    requires
        0 <= i < E::spec_members().len(),
    ensures
        E::spec_index(E::spec_members()[i].1) == i,
{
    E::lemma_table_wf();
    let v = E::spec_members()[i].1;
    E::lemma_bijection(v);
}

/// Corollary of [`ClosedSet::lemma_table_wf`] and [`ClosedSet::lemma_bijection`]:
/// distinct variants have distinct wire strings.
pub proof fn lemma_closed_set_wire_injective<E: ClosedSet>(a: E, b: E)
    ensures
        (E::spec_members()[E::spec_index(a)].0 == E::spec_members()[E::spec_index(b)].0) <==> (a
            == b),
{
    E::lemma_table_wf();
    E::lemma_bijection(a);
    E::lemma_bijection(b);
}

/// Structured violation reported by [`verify_table`] when a hand-written
/// [`ClosedSet`] implementation breaks the closed-set contract (`VS-CORE-05`,
/// `VS-PRIM-06`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClosedSetTableError {
    /// [`ClosedSet::members`] returned an empty slice.
    EmptyTable,
    /// Two table rows share the same wire string.
    DuplicateWire {
        /// Index of the first row declaring `wire`.
        first: usize,
        /// Index of a later row declaring the same `wire` (`first < second`).
        second: usize,
        /// Duplicated wire string.
        wire: &'static str,
    },
    /// Two table rows declare the same enum variant (aliases are forbidden).
    DuplicateVariant {
        /// Index of the first row declaring the variant.
        first: usize,
        /// Index of a later row declaring the same variant (`first < second`).
        second: usize,
    },
    /// [`ClosedSet::member_at`] at `index` disagreed with [`ClosedSet::members`].
    MemberAtMismatch {
        /// In-bounds table index where `member_at(index)` failed to match `members()[index]`.
        index: usize,
    },
    /// [`ClosedSet::member_at`] returned `Some` at the out-of-bounds index `members().len()`.
    MemberAtOutOfBounds {
        /// Out-of-bounds index (`members().len()`) that returned `Some`.
        index: usize,
    },
    /// [`ClosedSet::index_of`] returned an out-of-bounds slot index.
    IndexOutOfBounds {
        /// Table row index whose variant produced the out-of-bounds index.
        index: usize,
        /// Out-of-bounds index returned by `index_of`.
        reported: usize,
        /// Length of [`ClosedSet::members`].
        len: usize,
    },
    /// [`ClosedSet::index_of`] returned an in-bounds slot that does not match the variant's row.
    IndexMismatch {
        /// Table row index of the variant.
        index: usize,
        /// Different in-bounds index returned by `index_of`.
        reported: usize,
    },
    /// [`ClosedSet::as_str`] returned a wire string different from the variant's table row.
    AsStrMismatch {
        /// Table row index of the variant.
        index: usize,
        /// Wire string declared in `members()[index]`.
        expected: &'static str,
        /// Different wire string returned by `as_str`.
        actual: &'static str,
    },
}

impl Model for ClosedSetTableError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for ClosedSetTableError {

}

} // verus!
impl Display for ClosedSetTableError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyTable => f.write_str("closed-set table must not be empty"),
            Self::DuplicateWire {
                first,
                second,
                wire,
            } => write!(
                f,
                "duplicate closed-set wire string \"{}\" at indices {first} and {second}",
                wire.escape_debug(),
            ),
            Self::DuplicateVariant { first, second } => write!(
                f,
                "duplicate closed-set variant at indices {first} and {second}"
            ),
            Self::MemberAtMismatch { index } => write!(
                f,
                "closed-set member_at({index}) does not match members()[{index}]"
            ),
            Self::MemberAtOutOfBounds { index } => write!(
                f,
                "closed-set member_at({index}) returned Some for out-of-bounds index"
            ),
            Self::IndexOutOfBounds {
                index,
                reported,
                len,
            } => write!(
                f,
                "closed-set variant at index {index} reported out-of-bounds index_of() == {reported} (table len {len})"
            ),
            Self::IndexMismatch { index, reported } => write!(
                f,
                "closed-set variant at index {index} reported mismatched index_of() == {reported}"
            ),
            Self::AsStrMismatch {
                index,
                expected,
                actual,
            } => write!(
                f,
                "closed-set variant at index {index} reported as_str() == \"{}\", expected \"{}\"",
                actual.escape_debug(),
                expected.escape_debug(),
            ),
        }
    }
}

impl core::error::Error for ClosedSetTableError {}

/// Monomorphic snapshot of one row from [`ClosedSet::members`].
struct TableRow {
    index: usize,
    wire: &'static str,
    member_at_ok: bool,
    index_of: usize,
    as_str: &'static str,
}

/// Monomorphic snapshot of an ordered pair `(first < second)` from [`ClosedSet::members`].
struct TablePair {
    first: usize,
    second: usize,
    wire_a: &'static str,
    wire_b: &'static str,
    same_variant: bool,
}

/// Non-generic core verifier so every error branch lives in a single
/// monomorphic function rather than being split across per-`E` instantiations.
fn verify_table_snapshot(
    rows: &[TableRow],
    pairs: &[TablePair],
    member_at_oob_some: bool,
) -> Result<(), ClosedSetTableError> {
    if rows.is_empty() {
        return Err(ClosedSetTableError::EmptyTable);
    }

    for pair in pairs {
        if pair.wire_a == pair.wire_b {
            return Err(ClosedSetTableError::DuplicateWire {
                first: pair.first,
                second: pair.second,
                wire: pair.wire_a,
            });
        }
        if pair.same_variant {
            return Err(ClosedSetTableError::DuplicateVariant {
                first: pair.first,
                second: pair.second,
            });
        }
    }

    for row in rows {
        if !row.member_at_ok {
            return Err(ClosedSetTableError::MemberAtMismatch { index: row.index });
        }
    }
    if member_at_oob_some {
        return Err(ClosedSetTableError::MemberAtOutOfBounds { index: rows.len() });
    }

    for row in rows {
        if row.index_of >= rows.len() {
            return Err(ClosedSetTableError::IndexOutOfBounds {
                index: row.index,
                reported: row.index_of,
                len: rows.len(),
            });
        }
        if row.index_of != row.index {
            return Err(ClosedSetTableError::IndexMismatch {
                index: row.index,
                reported: row.index_of,
            });
        }
    }

    for row in rows {
        if row.as_str != row.wire {
            return Err(ClosedSetTableError::AsStrMismatch {
                index: row.index,
                expected: row.wire,
                actual: row.as_str,
            });
        }
    }

    Ok(())
}

/// Mechanically check every runtime-observable [`ClosedSet`] obligation for a
/// hand-written non-Verus implementation (`ARC-L1-04`, `ARC-MIG-01`).
///
/// Checks in deterministic precedence order:
/// 1. **Non-emptiness**: `E::members()` has at least one row.
/// 2. **Pairwise distinctness**: no two rows share a wire string or variant.
/// 3. **`member_at` consistency**: every in-bounds index matches `E::members()`
///    and `E::member_at(E::members().len())` returns `None`.
/// 4. **Bijection & `member_at`/`index_of` round-trip**: for every row
///    `(index, (_, variant))`, `variant.index_of() == index` (which, together
///    with step 3, implies `E::member_at(variant.index_of()) == Some((wire, variant))`).
/// 5. **`as_str` consistency & uniqueness**: for every row
///    `(index, (wire, variant))`, `variant.as_str() == wire` (which, together
///    with step 2, implies distinct variants yield distinct wire strings).
///
/// # Scope Limit
///
/// Rust does not support generic enum-variant reflection, so `verify_table`
/// cannot discover an enum variant omitted from `E::members()` altogether.
/// Verus verification (`ClosedSet::lemma_bijection`) and the `closed_set!`
/// macro close that gap statically.
///
/// # Errors
///
/// Returns the first [`ClosedSetTableError`] encountered in the precedence
/// order above.
pub fn verify_table<E: ClosedSet>() -> Result<(), ClosedSetTableError> {
    let table = E::members();
    let mut rows = Vec::with_capacity(table.len());
    let mut pairs = Vec::new();
    for (index, &(wire, variant)) in table.iter().enumerate() {
        rows.push(TableRow {
            index,
            wire,
            member_at_ok: E::member_at(index) == Some((wire, variant)),
            index_of: variant.index_of(),
            as_str: variant.as_str(),
        });
        for (second, &(wire_b, variant_b)) in table.iter().enumerate().skip(index).skip(1) {
            pairs.push(TablePair {
                first: index,
                second,
                wire_a: wire,
                wire_b,
                same_variant: variant == variant_b,
            });
        }
    }
    let member_at_oob_some = E::member_at(table.len()).is_some();
    verify_table_snapshot(&rows, &pairs, member_at_oob_some)
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::ToString;

    use super::{ClosedSet, ClosedSetTableError, verify_table};

    #[test]
    fn verify_table_rejects_empty_table() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Empty {}

        impl ClosedSet for Empty {
            fn members() -> &'static [(&'static str, Self)] {
                &[]
            }

            fn index_of(self) -> usize {
                match self {}
            }

            fn as_str(self) -> &'static str {
                match self {}
            }
        }

        let err = verify_table::<Empty>().expect_err("empty table must fail");
        assert_eq!(err, ClosedSetTableError::EmptyTable);
        assert_eq!(err.to_string(), "closed-set table must not be empty");
    }

    #[test]
    fn verify_table_rejects_duplicate_wire_string() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum DupWire {
            A,
            B,
            C,
        }

        impl ClosedSet for DupWire {
            fn members() -> &'static [(&'static str, Self)] {
                &[("ok", Self::A), ("same", Self::B), ("same", Self::C)]
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "same"
            }
        }

        let err = verify_table::<DupWire>().expect_err("duplicate wire must fail");
        assert_eq!(
            err,
            ClosedSetTableError::DuplicateWire {
                first: 1,
                second: 2,
                wire: "same",
            }
        );
        assert_eq!(
            err.to_string(),
            "duplicate closed-set wire string \"same\" at indices 1 and 2"
        );
    }

    #[test]
    fn verify_table_rejects_duplicate_variant() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum DupVariant {
            A,
            B,
        }

        impl ClosedSet for DupVariant {
            fn members() -> &'static [(&'static str, Self)] {
                &[("zero", Self::A), ("one", Self::B), ("two", Self::B)]
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "zero"
            }
        }

        let err = verify_table::<DupVariant>().expect_err("duplicate variant must fail");
        assert_eq!(
            err,
            ClosedSetTableError::DuplicateVariant {
                first: 1,
                second: 2,
            }
        );
        assert_eq!(
            err.to_string(),
            "duplicate closed-set variant at indices 1 and 2"
        );
    }

    #[test]
    fn verify_table_rejects_member_at_none() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadMemberAtNone {
            A,
        }

        impl ClosedSet for BadMemberAtNone {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A)]
            }

            fn member_at(_idx: usize) -> Option<(&'static str, Self)> {
                None
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "a"
            }
        }

        let err =
            verify_table::<BadMemberAtNone>().expect_err("member_at returning None must fail");
        assert_eq!(err, ClosedSetTableError::MemberAtMismatch { index: 0 });
        assert_eq!(
            err.to_string(),
            "closed-set member_at(0) does not match members()[0]"
        );
    }

    #[test]
    fn verify_table_rejects_member_at_wrong_wire() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadMemberAtWire {
            A,
        }

        impl ClosedSet for BadMemberAtWire {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A)]
            }

            fn member_at(_idx: usize) -> Option<(&'static str, Self)> {
                Some(("wrong", Self::A))
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "a"
            }
        }

        assert_eq!(
            verify_table::<BadMemberAtWire>(),
            Err(ClosedSetTableError::MemberAtMismatch { index: 0 })
        );
    }

    #[test]
    fn verify_table_rejects_member_at_wrong_variant() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadMemberAtVariant {
            A,
            B,
        }

        impl ClosedSet for BadMemberAtVariant {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A), ("b", Self::B)]
            }

            fn member_at(_idx: usize) -> Option<(&'static str, Self)> {
                Some(("a", Self::B))
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "a"
            }
        }

        assert_eq!(
            verify_table::<BadMemberAtVariant>(),
            Err(ClosedSetTableError::MemberAtMismatch { index: 0 })
        );
    }

    #[test]
    fn verify_table_rejects_member_at_out_of_bounds() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadMemberAtOob {
            A,
        }

        impl ClosedSet for BadMemberAtOob {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A)]
            }

            fn member_at(_idx: usize) -> Option<(&'static str, Self)> {
                Some(("a", Self::A))
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "a"
            }
        }

        let err =
            verify_table::<BadMemberAtOob>().expect_err("member_at returning Some OOB must fail");
        assert_eq!(err, ClosedSetTableError::MemberAtOutOfBounds { index: 1 });
        assert_eq!(
            err.to_string(),
            "closed-set member_at(1) returned Some for out-of-bounds index"
        );
    }

    #[test]
    fn verify_table_rejects_index_out_of_bounds() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadIndexOob {
            A,
            B,
        }

        impl ClosedSet for BadIndexOob {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A), ("b", Self::B)]
            }

            fn index_of(self) -> usize {
                match self {
                    Self::A => 0,
                    Self::B => 2,
                }
            }

            fn as_str(self) -> &'static str {
                "a"
            }
        }

        let err = verify_table::<BadIndexOob>().expect_err("oob index_of must fail");
        assert_eq!(
            err,
            ClosedSetTableError::IndexOutOfBounds {
                index: 1,
                reported: 2,
                len: 2,
            }
        );
        assert_eq!(
            err.to_string(),
            "closed-set variant at index 1 reported out-of-bounds index_of() == 2 (table len 2)"
        );
    }

    #[test]
    fn verify_table_rejects_index_mismatch() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadIndexSwap {
            A,
            B,
        }

        impl ClosedSet for BadIndexSwap {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A), ("b", Self::B)]
            }

            fn index_of(self) -> usize {
                0
            }

            fn as_str(self) -> &'static str {
                "a"
            }
        }

        let err = verify_table::<BadIndexSwap>().expect_err("mismatched index_of must fail");
        assert_eq!(
            err,
            ClosedSetTableError::IndexMismatch {
                index: 1,
                reported: 0,
            }
        );
        assert_eq!(
            err.to_string(),
            "closed-set variant at index 1 reported mismatched index_of() == 0"
        );
    }

    #[test]
    fn verify_table_rejects_as_str_mismatch() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BadAsStr {
            A,
            B,
        }

        impl ClosedSet for BadAsStr {
            fn members() -> &'static [(&'static str, Self)] {
                &[("a", Self::A), ("b", Self::B)]
            }

            fn index_of(self) -> usize {
                match self {
                    Self::A => 0,
                    Self::B => 1,
                }
            }

            fn as_str(self) -> &'static str {
                match self {
                    Self::A | Self::B => "a",
                }
            }
        }

        let err = verify_table::<BadAsStr>().expect_err("mismatched as_str must fail");
        assert_eq!(
            err,
            ClosedSetTableError::AsStrMismatch {
                index: 1,
                expected: "b",
                actual: "a",
            }
        );
        assert_eq!(
            err.to_string(),
            "closed-set variant at index 1 reported as_str() == \"a\", expected \"b\""
        );
        let debug_text = format!("{err:?}");
        assert!(debug_text.contains("AsStrMismatch"));
    }
}
