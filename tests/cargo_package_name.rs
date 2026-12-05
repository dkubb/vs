//! Cargo package-name domain refinement (`VS-PRIM-03`, `VS-CORE-05`,
//! `VS-VERUS-05`, `VS-TEST-01`, `ARC-TEST-01`).
//!
//! Demonstrates:
//! - Pure `CargoPackageName`: `All<(LenChars<1, 64>, FirstChar<AsciiAlphanumeric>,
//!   EachChar<IdentDashChar>)>` with flat `CargoPackageNameError` mapping and
//!   explicit `unreachable` residual variants.
//! - Canonicalising `NormalizedPackageName`: `Trim<AsciiLowercase<...>>`
//!   normalizing untrusted CLI/config input before validation.
//! - `admitted_set!` schema inspection and optional `serde` + `proptest`
//!   verification.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the domain refinement API"
)]

use core::error::Error;
use vs::primitive::{AsciiAlphanumeric, EachChar, FirstChar, IdentDashChar, LenChars, StringError};
use vs::transform::{AsciiLowercase, Trim};
use vs::{All, admitted_set, refinement};

refinement! {
    /// Strict Cargo package name: 1..=64 characters, leading `[A-Za-z0-9]`,
    /// body `[A-Za-z0-9_-]`.
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub CargoPackageName: String,
        All<(LenChars<1, 64>, FirstChar<AsciiAlphanumeric>, EachChar<IdentDashChar>)>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
    verified(Clone, Eq, Ord);

    /// Flat domain error for [`CargoPackageName`].
    #[derive(Clone, Copy)]
    error StringError => pub CargoPackageNameError {
        /// Length in characters is outside `1..=64`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count of the offending string.
            actual: usize,
        }: "cargo package name length {actual} not in 1..=64",
        /// First character is not `[A-Za-z0-9]`.
        StringError::BadFirstChar => BadFirstChar:
            "cargo package name must start with an ASCII alphanumeric character",
        /// A character in the name is outside `[A-Za-z0-9_-]`.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of the offending character.
            offset: usize,
        }: "cargo package name contains a character outside [A-Za-z0-9_-] at byte offset {offset}",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadHexLength { .. },
    }
}

type LowercasePackageRule = AsciiLowercase<
    All<(
        LenChars<1, 64>,
        FirstChar<AsciiAlphanumeric>,
        EachChar<IdentDashChar>,
    )>,
>;

type TrimmedPackageRule = Trim<LowercasePackageRule>;

refinement! {
    /// Canonicalising Cargo package name: folds ASCII uppercase letters to
    /// lowercase before enforcing the Cargo name grammar (supports `Arbitrary`).
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub NormalizedPackageName: String, LowercasePackageRule;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error for [`NormalizedPackageName`].
    #[derive(Clone, Copy)]
    error StringError => pub NormalizedPackageNameError {
        /// Length in characters is outside `1..=64`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count.
            actual: usize,
        }: "normalized package name length {actual} not in 1..=64",
        /// First character is not `[a-z0-9]`.
        StringError::BadFirstChar => BadFirstChar:
            "normalized package name must start with an ASCII alphanumeric character",
        /// A character is outside `[a-z0-9_-]`.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of the offending character.
            offset: usize,
        }: "normalized package name has invalid character at byte offset {offset}",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadHexLength { .. },
    }
}

refinement! {
    /// Trimming + lowercasing Cargo package name for untrusted CLI/config input.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub TrimmedPackageName: String, TrimmedPackageRule;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
    no_proptest;
}

#[test]
fn cargo_package_name_admits_valid_names_and_boundaries() {
    let typical = CargoPackageName::try_from("my-crate_42").unwrap();
    assert_eq!(typical.as_inner(), "my-crate_42");
    assert_eq!(
        <CargoPackageName as AsRef<str>>::as_ref(&typical),
        "my-crate_42"
    );
    assert_eq!(typical.to_string(), "my-crate_42");

    let digit_head = CargoPackageName::try_from("2fa-helper").unwrap();
    assert_eq!(digit_head.as_inner(), "2fa-helper");

    let single_char = CargoPackageName::try_from("x").unwrap();
    assert_eq!(single_char.as_inner(), "x");

    let max_len = CargoPackageName::try_new("a".repeat(64)).unwrap();
    assert_eq!(max_len.as_inner().len(), 64);
}

#[test]
fn cargo_package_name_rejects_each_invalid_shape_in_short_circuit_order() {
    assert_eq!(
        CargoPackageName::try_new(String::new()),
        Err(CargoPackageNameError::Length { actual: 0 }),
    );
    assert_eq!(
        CargoPackageName::try_new("a".repeat(65)),
        Err(CargoPackageNameError::Length { actual: 65 }),
    );
    assert_eq!(
        CargoPackageName::try_from("-leading-dash"),
        Err(CargoPackageNameError::BadFirstChar),
    );
    assert_eq!(
        CargoPackageName::try_from("_leading_underscore"),
        Err(CargoPackageNameError::BadFirstChar),
    );
    assert_eq!(
        CargoPackageName::try_from("my.crate"),
        Err(CargoPackageNameError::BadChar { offset: 2 }),
    );
    // Length check precedes head/body predicates on overlong bad input.
    assert_eq!(
        CargoPackageName::try_new(format!("-{}", "!".repeat(64))),
        Err(CargoPackageNameError::Length { actual: 65 }),
    );
}

#[test]
fn cargo_package_name_error_and_normalized_variant_behave_deterministically() {
    let err = CargoPackageNameError::Length { actual: 0 };
    let _: &dyn Error = &err;
    assert_eq!(err.to_string(), "cargo package name length 0 not in 1..=64");
    assert_eq!(
        CargoPackageNameError::BadFirstChar.to_string(),
        "cargo package name must start with an ASCII alphanumeric character",
    );
    assert_eq!(
        CargoPackageNameError::BadChar { offset: 2 }.to_string(),
        "cargo package name contains a character outside [A-Za-z0-9_-] at byte offset 2",
    );

    let normalized = NormalizedPackageName::try_from("My-Crate_42").unwrap();
    assert_eq!(normalized.as_inner(), "my-crate_42");
    assert_eq!(
        NormalizedPackageName::try_new(normalized.as_inner().clone()).unwrap(),
        normalized,
    );
    assert_eq!(
        NormalizedPackageName::try_from(""),
        Err(NormalizedPackageNameError::Length { actual: 0 }),
    );
    assert_eq!(
        NormalizedPackageName::try_from("_bad"),
        Err(NormalizedPackageNameError::BadFirstChar),
    );
    assert_eq!(
        NormalizedPackageName::try_from("my.crate"),
        Err(NormalizedPackageNameError::BadChar { offset: 2 }),
    );

    let trimmed = TrimmedPackageName::try_from("  My-Crate_42 \n").unwrap();
    assert_eq!(trimmed.as_inner(), "my-crate_42");
    assert_eq!(
        TrimmedPackageName::try_from("   "),
        Err(StringError::CharCountOutOfRange { actual: 0 }),
    );
    assert_eq!(
        TrimmedPackageName::try_from("  _bad  "),
        Err(StringError::BadFirstChar),
    );
    assert_eq!(
        TrimmedPackageName::try_from("  my.crate  "),
        Err(StringError::BadChar { offset: 2 }),
    );
}

#[test]
fn admitted_set_reflects_package_name_schema() {
    let desc = admitted_set!(
        String,
        All<(
            LenChars<1, 64>,
            FirstChar<AsciiAlphanumeric>,
            EachChar<IdentDashChar>
        )>
    );
    assert_eq!(
        desc,
        "string(len 1..=64 chars, chars ['-', '0'-'9', 'A'-'Z', '_', 'a'-'z'], first ['0'-'9', 'A'-'Z', 'a'-'z'])",
    );
}

#[cfg(feature = "serde")]
#[test]
fn cargo_package_name_serde_round_trips_and_gates_invalid_wire_data() {
    let name = CargoPackageName::try_from("vs-core").unwrap();
    let json = serde_json::to_string(&name).unwrap();
    assert_eq!(json, r#""vs-core""#);
    assert_eq!(
        serde_json::from_str::<CargoPackageName>(&json).unwrap(),
        name
    );

    let err = serde_json::from_str::<CargoPackageName>(r#""-bad""#).unwrap_err();
    assert!(
        err.to_string()
            .contains("must start with an ASCII alphanumeric character"),
        "unexpected serde error: {err}",
    );

    let norm: NormalizedPackageName = serde_json::from_str(r#""VS-Core_1""#).unwrap();
    assert_eq!(norm.as_inner(), "vs-core_1");
    assert_eq!(serde_json::to_string(&norm).unwrap(), r#""vs-core_1""#);
    assert_eq!(
        serde_json::from_str::<NormalizedPackageName>(&serde_json::to_string(&norm).unwrap())
            .unwrap(),
        norm,
    );

    let trimmed: TrimmedPackageName = serde_json::from_str(r#""  VS-Core_1  ""#).unwrap();
    assert_eq!(trimmed.as_inner(), "vs-core_1");
    assert_eq!(serde_json::to_string(&trimmed).unwrap(), r#""vs-core_1""#);
}

#[cfg(feature = "proptest")]
proptest::proptest! {
    #[test]
    fn cargo_package_name_arbitrary_and_profiled_strategies_stay_admissible(
        name in proptest::arbitrary::any::<CargoPackageName>(),
        norm in proptest::arbitrary::any::<NormalizedPackageName>(),
        short in vs::profiled_refined::<
            String,
            All<(LenChars<1, 64>, FirstChar<AsciiAlphanumeric>, EachChar<IdentDashChar>)>,
        >(vs::SizeProfile::small_valid(8)),
    ) {
        let len = name.as_inner().chars().count();
        proptest::prop_assert!((1..=64).contains(&len));
        proptest::prop_assert!(name.as_inner().chars().next().unwrap().is_ascii_alphanumeric());
        proptest::prop_assert!(
            name.as_inner()
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        );

        proptest::prop_assert_eq!(norm.as_inner(), norm.as_inner().trim());
        proptest::prop_assert_eq!(norm.as_inner(), &norm.as_inner().to_ascii_lowercase());

        proptest::prop_assert!((1..=8).contains(&short.as_inner().chars().count()));
    }
}
