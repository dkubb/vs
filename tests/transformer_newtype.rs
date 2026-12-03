//! Canonicalised domain newtype with a flat error via `refinement!`
//! (`VS-CORE-05`, `VS-API-02`, `ARC-L3-01`).
//!
//! `AsciiLowercase<HexFixedAny<40>>` folds case before validation so inputs
//! differing only in case canonicalise into the same equivalence class, while
//! the error block projects `StringError` into a flat domain error enum.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on canonicalisation behaviour"
)]

use core::error::Error;

use vs::primitive::{HexFixedAny, StringError};
use vs::refinement;
use vs::transform::AsciiLowercase;

refinement! {
    /// 40-character lowercase hex string (SHA-1 shape).
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub Sha1HashHex: String, AsciiLowercase<HexFixedAny<40>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error for [`Sha1HashHex`].
    error StringError => pub Sha1HashHexError {
        /// Input did not have exactly 40 bytes/characters.
        StringError::BadHexLength { actual } => Length {
            /// Observed UTF-8 byte length of the input.
            actual: usize,
        }: "sha1 hash length {actual} is not 40",
        /// Character at the given UTF-8 byte offset is not a hex digit.
        StringError::BadChar { offset } => NonHex {
            /// UTF-8 byte offset of the first non-hex character.
            offset: usize,
        }: "sha1 hash has a non-hex character at byte offset {offset}",
        unreachable StringError::CharCountOutOfRange { .. }
            | StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadFirstChar,
    }
}

const MIXED: &str = "5BAA61E4C9B93F3F0682250B6CF8331B7EE68FD8";
const LOWER: &str = "5baa61e4c9b93f3f0682250b6cf8331b7ee68fd8";

#[test]
fn sha1_hash_hex_canonicalises_mixed_case_input_to_lowercase() {
    let hash = Sha1HashHex::try_new(MIXED.to_string()).unwrap();
    assert_eq!(<Sha1HashHex as AsRef<str>>::as_ref(&hash), LOWER);
    assert_eq!(hash.to_string(), LOWER);
}

#[test]
fn sha1_hash_hex_stores_already_lowercase_input_unchanged() {
    let hash = Sha1HashHex::try_from(LOWER).unwrap();
    assert_eq!(hash.as_inner(), LOWER);
}

#[test]
fn sha1_hash_hex_inputs_differing_only_in_case_are_equal() {
    let upper = Sha1HashHex::try_new(MIXED.to_ascii_uppercase()).unwrap();
    let lower = Sha1HashHex::try_new(MIXED.to_ascii_lowercase()).unwrap();
    assert_eq!(upper, lower);
}

#[test]
fn sha1_hash_hex_rejects_short_input_with_length_variant() {
    let err = Sha1HashHex::try_new("abc123".to_string()).unwrap_err();
    let _: &dyn Error = &err;
    assert_eq!(err, Sha1HashHexError::Length { actual: 6 });
    assert_eq!(err.to_string(), "sha1 hash length 6 is not 40");
}

#[test]
fn sha1_hash_hex_rejects_non_hex_character_with_offset() {
    let mut bad = String::from(LOWER);
    bad.replace_range(2..3, "g");
    let err = Sha1HashHex::try_new(bad).unwrap_err();
    assert_eq!(err, Sha1HashHexError::NonHex { offset: 2 });
    assert_eq!(
        err.to_string(),
        "sha1 hash has a non-hex character at byte offset 2",
    );
}
