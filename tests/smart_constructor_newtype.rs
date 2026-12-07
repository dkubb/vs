//! Smart-constructor newtype via the `refinement!` macro (`VS-API-02`,
//! `ARC-L3-01`).
//!
//! Defines a nominal type `UserName` that wraps `Refined<String, NonEmpty>`.
//! The macro generates a private tuple struct with a single public
//! construction path (`UserName::try_new`), plus `as_inner`, `into_inner`,
//! `as_refined`, `into_refined`, `from_refined`, `AsRef<str>` (suppressing the
//! default `AsRef<String>` so `.as_ref()` resolves unambiguously), and
//! `TryFrom<String>`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the macro API"
)]

use vs::primitive::{NonEmpty, StringError};
use vs::{Refined, refinement};

refinement! {
    /// User-supplied display name. Always at least one character.
    #[derive(Debug, Clone, Hash, PartialEq, Eq)]
    pub UserName: String, NonEmpty;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
}

#[test]
fn user_name_admits_non_empty_and_supports_clone_and_conversions() {
    let name = UserName::try_new("Ada".to_string()).unwrap();
    assert_eq!(name.as_inner(), "Ada");
    assert_eq!(name.as_ref(), "Ada");
    assert_eq!(name.as_ref().len(), 3);
    assert_eq!(name.to_string(), "Ada");

    let cloned = name.clone();
    assert_eq!(name, cloned);

    let from_str = UserName::try_from("Ada").unwrap();
    assert_eq!(from_str, name);

    let from_owned = UserName::try_from("Ada".to_string()).unwrap();
    assert_eq!(from_owned, name);

    let refined: Refined<String, NonEmpty> = name.into_refined();
    assert_eq!(refined.as_inner(), "Ada");

    let rebuilt = UserName::from_refined(refined);
    assert_eq!(rebuilt.as_refined().as_inner(), "Ada");

    let owned: String = rebuilt.into_inner();
    assert_eq!(owned, "Ada");
}

#[test]
fn user_name_rejects_empty() {
    let err = UserName::try_new(String::new()).unwrap_err();
    assert_eq!(err, StringError::Empty);

    let str_err = UserName::try_from("").unwrap_err();
    assert_eq!(str_err, StringError::Empty);
}
