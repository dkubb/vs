//! Flat domain error via the `refinement!` error-block form (`VS-CORE-05`,
//! `VS-VERUS-05`, `ARC-L3-01`).
//!
//! A `FlightCode` is "3 to 8 ASCII alphanumeric characters". The error-block
//! form maps the underlying `StringError` into a flat domain error enum
//! (`FlightCodeError`) with hand-rolled `Display` and `core::error::Error`
//! impls, and lists residual variants explicitly under `unreachable` (no `_`
//! wildcard allowed).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the flat domain error API"
)]

use core::error::Error;

use vs::primitive::{AsciiAlphanumeric, EachChar, LenChars, StringError};
use vs::{And, refinement};

refinement! {
    /// IATA-style flight code: 3 to 8 ASCII alphanumeric characters.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub FlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error for [`FlightCode`].
    error StringError => pub FlightCodeError {
        /// String length (in characters) is outside `3..=8`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count of the offending string.
            actual: usize,
        }: "flight code length {actual} not in 3..=8",
        /// Character at the given UTF-8 byte offset is not ASCII alphanumeric.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of the rejected character.
            offset: usize,
        }: "flight code character at byte offset {offset} is not ASCII alphanumeric",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}

#[test]
fn flight_code_admits_valid_alphanumeric_input() {
    let code = FlightCode::try_new("BA2490".to_string()).unwrap();
    assert_eq!(code.as_inner(), "BA2490");

    let inner: &String = code.as_ref();
    assert_eq!(inner, "BA2490");
    let slice: &str = code.as_ref();
    assert_eq!(slice, "BA2490");
    assert_eq!(code.to_string(), "BA2490");

    let via_str = FlightCode::try_from("BA2490").unwrap();
    assert_eq!(via_str, code);
}

#[test]
fn flight_code_rejects_short_input_with_flat_length_error() {
    let too_short = FlightCode::try_new("AB".to_string()).unwrap_err();
    assert_eq!(too_short, FlightCodeError::Length { actual: 2 });
}

#[test]
fn flight_code_rejects_bad_character_with_flat_offset_error() {
    let bad_char = FlightCode::try_new("BA 490".to_string()).unwrap_err();
    assert_eq!(bad_char, FlightCodeError::BadChar { offset: 2 });
}

#[test]
fn flight_code_error_implements_display_and_error_traits() {
    let bad_char = FlightCode::try_new("BA 490".to_string()).unwrap_err();
    let _: &dyn Error = &bad_char;
    assert_eq!(
        FlightCodeError::Length { actual: 2 }.to_string(),
        "flight code length 2 not in 3..=8",
    );
    assert_eq!(
        bad_char.to_string(),
        "flight code character at byte offset 2 is not ASCII alphanumeric",
    );
}
