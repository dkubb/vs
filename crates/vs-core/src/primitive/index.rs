//! `usize`-native finite-index rules (`ARC-L1-01`, `VS-PRIM-01`, `VS-VERUS-02`,
//! `VS-VERUS-04`).
//!
//! [`IndexBelow<N>`] is the stable-Rust spelling of a finite index (`Fin N`):
//! the carried `usize` is statically proved strictly less than `N`. It is a
//! separate rule family from [`crate::primitive::numeric`] because numeric
//! rules use `i128` const generics, whereas stable Rust does not permit
//! `{ N as i128 }` in generic const-expression positions.

use crate::kernel::carrier::Refined;
use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel};
use crate::trusted_std::{Gate, force_gate, sealed::GateSealed};
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;

verus! {

/// Sealed compile-time gate enforcing `N > 0` for [`IndexBelow<N>`].
pub(crate) struct IndexBelowGate<const N: usize>;

impl<const N: usize> GateSealed for IndexBelowGate<N> {

}

impl<const N: usize> Gate for IndexBelowGate<N> {
    #[verifier::external_body]
    const VALID: () = assert!(N > 0, "IndexBelow: N must be greater than zero");

    open spec fn gate_wf() -> bool {
        N > 0
    }
}

/// A `usize` index satisfying `value < N` (`ARC-L1-01`).
///
/// `N` must be non-zero. The rule's sealed compile-time [`Gate`] is forced on
/// every construction and checked-arithmetic path, so `IndexBelow<0>` fails to
/// compile when instantiated rather than describing an empty domain.
///
/// For Fin-like indexing, use the SAME `N` for both this rule and the indexed
/// `[T; N]` array: [`Refined::get_from`] and [`Refined::get_mut_from`] prove
/// statically that indexing cannot panic.
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{IndexBelow, IndexError};
///
/// type StateId = Refined<usize, IndexBelow<4>>;
///
/// let state: StateId = Refined::try_new(3).unwrap();
/// assert_eq!(*state.as_inner(), 3);
/// assert_eq!(
///     Refined::<usize, IndexBelow<4>>::try_new(4),
///     Err(IndexError::OutOfRange { value: 4 }),
/// );
/// ```
///
/// A zero upper bound leaves no possible index and fails to compile:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::IndexBelow;
///
/// let _ = Refined::<usize, IndexBelow<0>>::try_new(0);
/// ```
///
/// Const construction also rejects `IndexBelow<0>` at compile time:
///
/// ```compile_fail
/// use vs_core::primitive::IndexBelow;
///
/// let _ = IndexBelow::<0>::try_new(0);
/// ```
pub struct IndexBelow<const N: usize>;

/// Construction error for [`IndexBelow`] (`VS-CORE-05`).
///
/// The offending value stays in its native `usize` representation with no
/// `i128` widening or narrowing seam.
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{IndexBelow, IndexError};
///
/// let error = Refined::<usize, IndexBelow<8>>::try_new(8).unwrap_err();
/// assert_eq!(error, IndexError::OutOfRange { value: 8 });
/// assert_eq!(error.to_string(), "index 8 is not below its upper bound");
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexError {
    /// The supplied index is greater than or equal to the rule's
    /// exclusive upper bound.
    OutOfRange {
        /// Offending index in its native representation.
        value: usize,
    },
}

impl Model for IndexError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for IndexError {

}

impl<const N: usize> SpecRule<usize> for IndexBelow<N> {
    type Error = IndexError;

    open spec fn rule_wf() -> bool {
        N > 0
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        0 <= raw && raw < N as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        0 <= val && val < N as int
    }

    open spec fn spec_error(raw: int) -> IndexError {
        IndexError::OutOfRange { value: raw as usize }
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<const N: usize> Rule<usize> for IndexBelow<N> {
    #[inline]
    fn refine(raw: usize) -> (res: Result<usize, IndexError>) {
        force_gate::<IndexBelowGate<N>>();
        if raw < N {
            Ok(raw)
        } else {
            Err(IndexError::OutOfRange { value: raw })
        }
    }
}

impl<const N: usize> PureSealed<usize> for IndexBelow<N> {

}

impl<const N: usize> PureFilter<usize> for IndexBelow<N> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<const N: usize> IndexBelow<N> {
    /// Const-capable construction of an index strictly below `N`.
    ///
    /// Forces `N > 0` at compile time and calls `Refined::from_proven` directly
    /// inside `verus!`, so known protocol/table constants can be constructed in
    /// `const` initializers.
    ///
    /// # Errors
    ///
    /// Returns [`IndexError::OutOfRange`] when `raw >= N`.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Refined;
    /// use vs_core::primitive::IndexBelow;
    ///
    /// const START: Refined<usize, IndexBelow<4>> =
    ///     match IndexBelow::<4>::try_new(0) {
    ///         Ok(index) => index,
    ///         Err(_) => panic!("invalid index literal"),
    ///     };
    ///
    /// assert_eq!(*START.as_inner(), 0);
    /// assert!(IndexBelow::<4>::try_new(4).is_err());
    /// ```
    #[inline]
    pub const fn try_new(raw: usize) -> (res: Result<Refined<usize, Self>, IndexError>)
        ensures
            N > 0,
            res.is_ok() <==> raw < N,
            match res {
                Ok(v) => v.model() == raw as int && v.model() < N as int,
                Err(e) => e == IndexError::OutOfRange { value: raw },
            },
    {
        force_gate::<IndexBelowGate<N>>();
        if raw < N {
            Ok(Refined::from_proven(raw))
        } else {
            Err(IndexError::OutOfRange { value: raw })
        }
    }
}

impl<const N: usize> Refined<usize, IndexBelow<N>> {
    /// Add `rhs` while preserving the `< N` proof.
    ///
    /// Returns `Some` if and only if mathematical addition `self + rhs < N`
    /// (rejecting both native `usize` overflow and values `>= N`), leaving
    /// `self` usable in either case.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Refined;
    /// use vs_core::primitive::IndexBelow;
    ///
    /// let index: Refined<usize, IndexBelow<5>> = Refined::try_new(2).unwrap();
    /// assert_eq!(index.checked_add(2).map(|next| *next.as_inner()), Some(4));
    /// assert_eq!(index.checked_add(3), None);
    /// ```
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves raw < N (no underflow on N - raw) and rhs < N - raw (no overflow on raw + rhs)"
    )]
    #[inline]
    #[must_use]
    pub const fn checked_add(self, rhs: usize) -> (out: Option<Self>)
        ensures
            0 <= self.model() && self.model() < N as int,
            match out {
                Some(next) => (self.model() + rhs as int) < (N as int) && next.model()
                    == self.model() + rhs as int,
                None => self.model() + rhs as int >= N as int,
            },
    {
        force_gate::<IndexBelowGate<N>>();
        let raw = *self.as_inner();
        if rhs < N - raw {
            Some(Self::from_proven(raw + rhs))
        } else {
            None
        }
    }

    /// Subtract `rhs` while preserving the `< N` proof.
    ///
    /// Subtraction cannot violate the upper bound because it only decreases an
    /// already-admissible index. Returns `None` on underflow (`rhs > self`).
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Refined;
    /// use vs_core::primitive::IndexBelow;
    ///
    /// let index: Refined<usize, IndexBelow<5>> = Refined::try_new(3).unwrap();
    /// assert_eq!(index.checked_sub(2).map(|next| *next.as_inner()), Some(1));
    /// assert_eq!(index.checked_sub(4), None);
    /// ```
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves rhs <= raw before computing raw - rhs"
    )]
    #[inline]
    #[must_use]
    pub const fn checked_sub(self, rhs: usize) -> (out: Option<Self>)
        ensures
            0 <= self.model() && self.model() < N as int,
            match out {
                Some(next) => self.model() - rhs as int >= 0 && next.model() == self.model()
                    - rhs as int,
                None => (self.model() - rhs as int) < 0,
            },
    {
        force_gate::<IndexBelowGate<N>>();
        let raw = *self.as_inner();
        if rhs <= raw {
            Some(Self::from_proven(raw - rhs))
        } else {
            None
        }
    }

    /// Statically proved panic-free array lookup (`usize::M = int`, `ARC-L1-01`).
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Refined;
    /// use vs_core::primitive::IndexBelow;
    ///
    /// let states = ["idle", "running", "done"];
    /// let idx: Refined<usize, IndexBelow<3>> = Refined::try_new(1).unwrap();
    /// assert_eq!(*idx.get_from(&states), "running");
    /// ```
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves idx < N == array.len() from Refined<usize, IndexBelow<N>> invariant"
    )]
    #[inline]
    #[must_use]
    pub const fn get_from<'arr, T>(&self, array: &'arr [T; N]) -> (item: &'arr T)
        ensures
            *item == array@[self.model() as int],
    {
        let idx = *self.as_inner();
        &array[idx]
    }

    /// Statically proved panic-free mutable array lookup (`ARC-L1-01`).
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::Refined;
    /// use vs_core::primitive::IndexBelow;
    ///
    /// let mut counts = [10, 20, 30];
    /// let idx: Refined<usize, IndexBelow<3>> = Refined::try_new(1).unwrap();
    /// *idx.get_mut_from(&mut counts) = 99;
    /// assert_eq!(counts, [10, 99, 30]);
    /// ```
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves idx < N == array.len() from Refined<usize, IndexBelow<N>> invariant"
    )]
    #[inline]
    #[must_use]
    pub const fn get_mut_from<'arr, T>(&self, array: &'arr mut [T; N]) -> (item: &'arr mut T)
        ensures
            old(array)@[self.model() as int] == *item,
            final(array)@ == old(array)@.update(self.model() as int, *final(item)),
    {
        let idx = *self.as_inner();
        &mut array[idx]
    }
}

} // verus!

impl Display for IndexError {
    #[inline]
    fn fmt(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::OutOfRange { value } => {
                write!(formatter, "index {value} is not below its upper bound")
            }
        }
    }
}

impl core::error::Error for IndexError {}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::ToString;
    use core::fmt;

    use super::{IndexBelow, IndexError};
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Model, Rule, StableModel};

    type Index = Refined<usize, IndexBelow<5>>;

    struct FailingWriter;
    impl fmt::Write for FailingWriter {
        fn write_str(&mut self, _text: &str) -> fmt::Result {
            Err(fmt::Error)
        }
    }

    #[test]
    fn try_new_admits_zero_and_the_last_index() {
        assert_eq!(*IndexBelow::<5>::try_new(0).expect("0 < 5").as_inner(), 0);
        assert_eq!(*IndexBelow::<5>::try_new(4).expect("4 < 5").as_inner(), 4);
    }

    #[test]
    fn try_new_rejects_the_bound_and_larger_values() {
        assert_eq!(
            IndexBelow::<5>::try_new(5),
            Err(IndexError::OutOfRange { value: 5 }),
        );
        assert_eq!(
            IndexBelow::<5>::try_new(usize::MAX),
            Err(IndexError::OutOfRange { value: usize::MAX }),
        );
    }

    #[test]
    fn try_new_constructs_in_a_const_context() {
        const LAST: Index = match IndexBelow::<5>::try_new(4) {
            Ok(index) => index,
            Err(_) => panic!("valid fixture"),
        };

        assert_eq!(*LAST.as_inner(), 4);
    }

    #[test]
    fn refine_is_the_identity_exactly_below_the_bound() {
        assert_eq!(IndexBelow::<5>::refine(4), Ok(4));
        assert!(IndexBelow::<5>::accepts(0));
        assert!(!IndexBelow::<5>::accepts(5));
        assert_eq!(
            IndexBelow::<5>::refine(5),
            Err(IndexError::OutOfRange { value: 5 }),
        );
    }

    #[test]
    fn checked_add_returns_in_range_sum_and_rejects_bound_or_overflow() {
        let index = Index::try_new(1).expect("1 < 5");
        assert_eq!(index.checked_add(3).map(|sum| *sum.as_inner()), Some(4));

        let last = Index::try_new(4).expect("4 < 5");
        assert_eq!(last.checked_add(1), None);
        assert_eq!(last.checked_add(usize::MAX), None);
    }

    #[test]
    fn checked_sub_returns_in_range_difference_and_rejects_underflow() {
        let index = Index::try_new(4).expect("4 < 5");
        assert_eq!(index.checked_sub(4).map(|diff| *diff.as_inner()), Some(0));

        let zero = Index::try_new(0).expect("0 < 5");
        assert_eq!(zero.checked_sub(1), None);
    }

    #[test]
    fn get_from_and_get_mut_from_access_exact_array_slot() {
        let mut table = [10_u32, 20, 30, 40, 50];
        let idx = Index::try_new(2).expect("2 < 5");
        assert_eq!(*idx.get_from(&table), 30);

        *idx.get_mut_from(&mut table) = 300;
        assert_eq!(table, [10, 20, 300, 40, 50]);
    }

    #[test]
    fn index_error_debug_display_and_traits() {
        fn assert_error_and_model<E: core::error::Error + Model + StableModel>() {}
        assert_error_and_model::<IndexError>();

        let error = IndexError::OutOfRange { value: 7 };
        assert_eq!(format!("{error:?}"), "OutOfRange { value: 7 }");
        assert_eq!(error.to_string(), "index 7 is not below its upper bound");

        let mut writer = FailingWriter;
        let result = fmt::write(
            &mut writer,
            format_args!("{}", IndexError::OutOfRange { value: 7 }),
        );
        assert_eq!(result, Err(fmt::Error));
    }
}
