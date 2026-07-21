//! `usize`-native bounded-index rules.
//!
//! [`IndexBelow<N>`] is the stable-Rust spelling of a finite index:
//! the carried `usize` is known to be strictly less than `N`. It is a
//! separate rule family because the numeric primitives use `i128`
//! const generics, while stable Rust does not permit `{ N as i128 }`
//! in a generic const expression.

use crate::rule::{Refined, Rule};

/// A `usize` index satisfying `value < N`.
///
/// `N` must be non-zero. The rule's `const` validity gate is forced by
/// every construction and generation path, so `IndexBelow<0>` fails to
/// compile when instantiated rather than describing an empty domain.
///
/// For Fin-like indexing, use the SAME `N` for both this rule and the
/// indexed table's type. A proof that `state < STATES` is useful for a
/// `[T; STATES]`; changing either const parameter changes the type and
/// prevents an accidental cross-table index at the API boundary.
///
/// # Examples
///
/// ```
/// use whittle_core::Refined;
/// use whittle_core::primitive::{IndexBelow, IndexError};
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
/// use whittle_core::Refined;
/// use whittle_core::primitive::IndexBelow;
///
/// let _ = Refined::<usize, IndexBelow<0>>::try_new(0);
/// ```
pub struct IndexBelow<const N: usize>;

/// Construction error for [`IndexBelow`].
///
/// The offending value stays in its native `usize` representation;
/// no `i128` widening or narrowing seam is involved.
///
/// # Examples
///
/// ```
/// use whittle_core::Refined;
/// use whittle_core::primitive::{IndexBelow, IndexError};
///
/// let error = Refined::<usize, IndexBelow<8>>::try_new(8).unwrap_err();
/// assert_eq!(error, IndexError::OutOfRange { value: 8 });
/// assert_eq!(error.to_string(), "index 8 is not below its upper bound");
/// ```
#[derive(Debug, PartialEq, Eq)]
pub enum IndexError {
    /// The supplied index is greater than or equal to the rule's
    /// exclusive upper bound.
    OutOfRange {
        /// Offending index in its native representation.
        value: usize,
    },
}

impl core::fmt::Display for IndexError {
    #[inline]
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::OutOfRange { value } => {
                write!(formatter, "index {value} is not below its upper bound")
            }
        }
    }
}

impl core::error::Error for IndexError {}

impl<const N: usize> IndexBelow<N> {
    /// Single source of the rule-family invariant. Every public
    /// construction and generation path forces this assertion.
    const VALID: () = assert!(N > 0, "IndexBelow: N must be greater than zero");

    #[inline]
    const fn validate(raw: usize) -> Result<(), IndexError> {
        const { Self::VALID };
        if raw < N {
            Ok(())
        } else {
            Err(IndexError::OutOfRange { value: raw })
        }
    }

    /// Const-capable construction of an index below `N`.
    ///
    /// This is the literal-friendly counterpart to
    /// `Refined::<usize, IndexBelow<N>>::try_new`. Both routes use the
    /// same predicate; this method additionally works in `const`
    /// initializers.
    ///
    /// # Errors
    ///
    /// Returns [`IndexError::OutOfRange`] when `raw >= N`.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::Refined;
    /// use whittle_core::primitive::IndexBelow;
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
    pub const fn try_new(raw: usize) -> Result<Refined<usize, Self>, IndexError> {
        match Self::validate(raw) {
            Ok(()) => Ok(Refined::from_inner(raw)),
            Err(error) => Err(error),
        }
    }
}

impl<const N: usize> Rule<usize> for IndexBelow<N> {
    type Error = IndexError;

    #[inline]
    fn refine(raw: usize) -> Result<usize, Self::Error> {
        Self::validate(raw).map(|()| raw)
    }
}

// SOUNDNESS: the accepted branch returns the exact input `usize`;
// no canonicalisation occurs.
impl<const N: usize> crate::rule::PureFilter for IndexBelow<N> {}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const N: usize] DeserializeRule<usize> for IndexBelow<N>
}

#[cfg(feature = "proptest")]
impl<const N: usize> crate::rule::ArbitraryRule<usize> for IndexBelow<N> {
    type Strategy = proptest::strategy::BoxedStrategy<usize>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;

        const { Self::VALID };
        proptest::prop_oneof![
            1 => proptest::strategy::Just(0),
            1 => proptest::strategy::Just(N - 1),
            8 => 0..N,
        ]
        .boxed()
    }
}

impl<const N: usize> Refined<usize, IndexBelow<N>> {
    /// Add `rhs` while preserving the `< N` proof.
    ///
    /// The operation returns a typed index only when native addition
    /// does not overflow and the result remains below the SAME `N`.
    /// Otherwise it returns `None` and leaves `self` usable.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::Refined;
    /// use whittle_core::primitive::IndexBelow;
    ///
    /// let index: Refined<usize, IndexBelow<5>> = Refined::try_new(2).unwrap();
    /// assert_eq!(index.checked_add(2).map(|next| *next.as_inner()), Some(4));
    /// assert_eq!(index.checked_add(3), None);
    /// ```
    #[inline]
    #[must_use]
    pub const fn checked_add(self, rhs: usize) -> Option<Self> {
        const { IndexBelow::<N>::VALID };
        let raw = *self.as_inner();
        match raw.checked_add(rhs) {
            Some(sum) if sum < N => {
                // SOUNDNESS: the branch establishes `sum < N`, the
                // complete invariant carried by `IndexBelow<N>`.
                Some(Self::from_inner(sum))
            }
            Some(_) | None => None,
        }
    }

    /// Subtract `rhs` while preserving the `< N` proof.
    ///
    /// Subtraction cannot violate the upper bound because it only
    /// decreases an already-admissible index. Native underflow returns
    /// `None`; every successful result keeps the SAME `N` in its type.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::Refined;
    /// use whittle_core::primitive::IndexBelow;
    ///
    /// let index: Refined<usize, IndexBelow<5>> = Refined::try_new(3).unwrap();
    /// assert_eq!(index.checked_sub(2).map(|next| *next.as_inner()), Some(1));
    /// assert_eq!(index.checked_sub(4), None);
    /// ```
    #[inline]
    #[must_use]
    pub const fn checked_sub(self, rhs: usize) -> Option<Self> {
        const { IndexBelow::<N>::VALID };
        let raw = *self.as_inner();
        match raw.checked_sub(rhs) {
            Some(difference) => {
                // SOUNDNESS: `difference <= raw < N`, so the prior
                // proof strictly dominates the result's obligation.
                Some(Self::from_inner(difference))
            }
            None => None,
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::ToString;

    use super::{IndexBelow, IndexError};
    use crate::rule::{Refined, Rule};

    type Index = Refined<usize, IndexBelow<5>>;

    mod try_new {
        use super::{Index, IndexBelow, IndexError};

        #[test]
        fn admits_zero_and_the_last_index() {
            assert_eq!(*IndexBelow::<5>::try_new(0).unwrap().as_inner(), 0);
            assert_eq!(*IndexBelow::<5>::try_new(4).unwrap().as_inner(), 4);
        }

        #[test]
        fn rejects_the_bound_and_larger_values() {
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
        fn constructs_in_a_const_context() {
            const LAST: Index = match IndexBelow::<5>::try_new(4) {
                Ok(index) => index,
                Err(_) => panic!("valid fixture"),
            };

            assert_eq!(*LAST.as_inner(), 4);
        }
    }

    mod refine {
        use super::{IndexBelow, IndexError, Rule};

        #[test]
        fn is_the_identity_exactly_below_the_bound() {
            assert_eq!(IndexBelow::<5>::refine(4), Ok(4));
            assert_eq!(
                IndexBelow::<5>::refine(5),
                Err(IndexError::OutOfRange { value: 5 }),
            );
        }
    }

    mod checked_add {
        use super::Index;

        #[test]
        fn returns_a_typed_in_range_sum() {
            let index = Index::try_new(1).unwrap();
            assert_eq!(index.checked_add(3).map(|sum| *sum.as_inner()), Some(4));
        }

        #[test]
        fn rejects_the_bound_and_native_overflow() {
            let index = Index::try_new(4).unwrap();
            assert_eq!(index.checked_add(1), None);
            assert_eq!(index.checked_add(usize::MAX), None);
        }
    }

    mod checked_sub {
        use super::Index;

        #[test]
        fn returns_a_typed_in_range_difference() {
            let index = Index::try_new(4).unwrap();
            assert_eq!(index.checked_sub(4).map(|sum| *sum.as_inner()), Some(0));
        }

        #[test]
        fn rejects_native_underflow() {
            let index = Index::try_new(0).unwrap();
            assert_eq!(index.checked_sub(1), None);
        }
    }

    mod error {
        use alloc::format;
        use core::fmt;

        use super::{IndexError, ToString};

        #[test]
        fn debug_and_display_preserve_the_offending_index() {
            let error = IndexError::OutOfRange { value: 7 };
            assert_eq!(format!("{error:?}"), "OutOfRange { value: 7 }");
            assert_eq!(error.to_string(), "index 7 is not below its upper bound");
        }

        #[test]
        fn display_forwards_formatter_failures() {
            struct FailingWriter;

            impl fmt::Write for FailingWriter {
                fn write_str(&mut self, _text: &str) -> fmt::Result {
                    Err(fmt::Error)
                }
            }

            let mut writer = FailingWriter;
            let result = fmt::write(
                &mut writer,
                format_args!("{}", IndexError::OutOfRange { value: 7 }),
            );
            assert_eq!(result, Err(fmt::Error));
        }

        #[test]
        fn implements_core_error() {
            fn assert_error<E: core::error::Error>() {}
            assert_error::<IndexError>();
        }
    }

    #[cfg(feature = "serde")]
    mod serde {
        use alloc::string::ToString;

        use super::{Index, IndexError};
        use crate::rule::DeserializeRule;

        #[test]
        fn hook_admits_and_rejects_through_the_rule() {
            let mut ok = serde_json::Deserializer::from_str("4");
            let index =
                <super::IndexBelow<5> as DeserializeRule<'_, usize>>::deserialize_refined(&mut ok)
                    .unwrap();
            assert_eq!(*index.as_inner(), 4);

            let mut rejected = serde_json::Deserializer::from_str("5");
            let error = <super::IndexBelow<5> as DeserializeRule<'_, usize>>::deserialize_refined(
                &mut rejected,
            )
            .unwrap_err();
            assert_eq!(error.to_string(), "index 5 is not below its upper bound");
        }

        #[test]
        fn refined_deserialize_uses_the_hook() {
            assert_eq!(
                serde_json::from_str::<Index>("4").unwrap(),
                Index::try_new(4).unwrap()
            );
            let _error = serde_json::from_str::<Index>("5").unwrap_err();
        }

        #[test]
        fn typed_error_shape_remains_flat() {
            assert_eq!(Index::try_new(5), Err(IndexError::OutOfRange { value: 5 }),);
        }
    }

    #[cfg(feature = "proptest")]
    mod arbitrary {
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        use super::{IndexBelow, Rule};
        use crate::rule::ArbitraryRule;

        #[test]
        fn strategy_emits_admissible_indices() {
            let strategy = IndexBelow::<5>::arbitrary_strategy();
            let mut runner = TestRunner::deterministic();

            for _ in 0..64 {
                let value = strategy.new_tree(&mut runner).unwrap().current();
                assert!(IndexBelow::<5>::accepts(value));
            }
        }
    }
}
