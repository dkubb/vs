//! Total-map errors and carrier support over closed key sets.

use core::fmt;

use crate::ClosedSet;

/// Construction errors for a total map over a closed key set.
///
/// # Examples
///
/// ```
/// use whittle_core::{TotalMapError, closed_set};
///
/// closed_set! {
///     /// A binary key set.
///     enum Bit {
///         /// Zero.
///         Zero = "zero",
///         /// One.
///         One = "one",
///     }
/// }
///
/// let error: TotalMapError<Bit> = TotalMapError::MissingKey { key: Bit::One };
/// assert_eq!(error, TotalMapError::MissingKey { key: Bit::One });
/// ```
#[derive(Debug, PartialEq, Eq)]
pub enum TotalMapError<K> {
    /// A member of the closed key set had no value.
    MissingKey {
        /// The key whose value was absent.
        key: K,
    },

    /// A member of the closed key set had more than one value.
    DuplicateKey {
        /// The key that appeared more than once.
        key: K,
    },
}

impl<K: ClosedSet> fmt::Display for TotalMapError<K> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::MissingKey { key } => {
                write!(
                    formatter,
                    "missing value for key \"{}\"",
                    crate::closed_set::as_str(key)
                )
            }
            Self::DuplicateKey { key } => {
                write!(
                    formatter,
                    "duplicate value for key \"{}\"",
                    crate::closed_set::as_str(key)
                )
            }
        }
    }
}

impl<K> core::error::Error for TotalMapError<K> where K: ClosedSet + fmt::Debug {}

#[cfg(test)]
mod tests {
    use super::TotalMapError;

    crate::closed_set! {
        /// A test key.
        enum Key {
            /// First key.
            First = "first",
        }
    }
    const _: fn() -> crate::Schema = Key::schema;

    mod error_display {
        use alloc::string::ToString as _;
        use core::fmt;
        use core::fmt::Write as _;

        use super::{Key, TotalMapError};

        struct FailingWriter;

        impl fmt::Write for FailingWriter {
            fn write_str(&mut self, _value: &str) -> fmt::Result {
                Err(fmt::Error)
            }
        }

        #[test]
        fn formats_both_error_variants_with_the_wire_key() {
            let missing = TotalMapError::MissingKey { key: Key::First };
            let duplicate = TotalMapError::DuplicateKey { key: Key::First };

            assert_eq!(missing.to_string(), r#"missing value for key "first""#);
            assert_eq!(duplicate.to_string(), r#"duplicate value for key "first""#);
        }

        #[test]
        fn propagates_formatter_errors_for_both_variants() {
            assert_eq!(
                write!(
                    FailingWriter,
                    "{}",
                    TotalMapError::MissingKey { key: Key::First }
                ),
                Err(fmt::Error),
            );
            assert_eq!(
                write!(
                    FailingWriter,
                    "{}",
                    TotalMapError::DuplicateKey { key: Key::First }
                ),
                Err(fmt::Error),
            );
        }

        #[test]
        fn implements_core_error() {
            fn assert_error<E: core::error::Error>() {}
            assert_error::<TotalMapError<Key>>();
        }
    }
}
