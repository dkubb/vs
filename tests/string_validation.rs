//! String validation primitives: length, content, head.
//!
//! Covers `LenChars`, `LenBytes`, `NonEmpty`, `EachChar`, `FirstChar`,
//! `BoundedLine`, and `BoundedText`. The crucial distinction: `LenChars`
//! counts Unicode scalar values, `LenBytes` counts UTF-8 bytes — the same
//! input can pass one and fail the other.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::primitive::{
    AsciiAlphanumeric, BoundedLine, BoundedText, EachChar, FirstChar, IdentStart, LenBytes,
    LenChars, NonEmpty, StringError,
};
use vs::{And, Refined};

#[test]
fn len_chars_counts_scalar_values_not_bytes() {
    let short: Refined<String, LenChars<1, 5>> = Refined::try_new("abc".to_string()).unwrap();
    assert_eq!(short.as_inner(), "abc");

    // "é" is one Unicode scalar value but two UTF-8 bytes.
    let one_char: Refined<String, LenChars<1, 1>> = Refined::try_new("é".to_string()).unwrap();
    assert_eq!(one_char.as_inner(), "é");

    let byte_err = Refined::<String, LenBytes<1, 1>>::try_new("é".to_string()).unwrap_err();
    assert_eq!(byte_err, StringError::ByteLenOutOfRange { actual: 2 });
}

#[test]
fn non_empty_admits_any_non_empty_and_rejects_empty() {
    let ne: Refined<String, NonEmpty> = Refined::try_new("x".to_string()).unwrap();
    assert_eq!(ne.as_inner(), "x");
    let empty_err = Refined::<String, NonEmpty>::try_new(String::new()).unwrap_err();
    assert_eq!(empty_err, StringError::Empty);
}

#[test]
fn each_char_reports_byte_offset_of_first_failing_character() {
    let alnum: Refined<String, EachChar<AsciiAlphanumeric>> =
        Refined::try_new("user42".to_string()).unwrap();
    assert_eq!(alnum.as_inner(), "user42");
    let bad_char =
        Refined::<String, EachChar<AsciiAlphanumeric>>::try_new("user-42".to_string()).unwrap_err();
    assert_eq!(bad_char, StringError::BadChar { offset: 4 });
}

#[test]
fn first_char_checks_only_the_head_and_is_vacuous_on_empty_input() {
    let head: Refined<String, FirstChar<IdentStart>> =
        Refined::try_new("name".to_string()).unwrap();
    assert_eq!(head.as_inner(), "name");
    let bad_head =
        Refined::<String, FirstChar<IdentStart>>::try_new("1abc".to_string()).unwrap_err();
    assert_eq!(bad_head, StringError::BadFirstChar);
}

#[test]
fn first_char_combined_with_len_chars_rejects_empty_and_bad_head() {
    let ident: Refined<String, And<LenChars<1, 16>, FirstChar<IdentStart>>> =
        Refined::try_new("foo".to_string()).unwrap();
    assert_eq!(ident.as_inner(), "foo");

    let empty =
        Refined::<String, And<LenChars<1, 16>, FirstChar<IdentStart>>>::try_new(String::new())
            .unwrap_err();
    assert_eq!(empty, StringError::CharCountOutOfRange { actual: 0 });

    let bad_head =
        Refined::<String, And<LenChars<1, 16>, FirstChar<IdentStart>>>::try_new("1abc".to_string())
            .unwrap_err();
    assert_eq!(bad_head, StringError::BadFirstChar);
}

#[test]
fn bounded_line_and_bounded_text_enforce_unconditional_printable_grammar() {
    let line: Refined<String, BoundedLine<16>> =
        Refined::try_new("Hello, world!".to_string()).unwrap();
    assert_eq!(line.as_inner(), "Hello, world!");

    let line_err =
        Refined::<String, BoundedLine<16>>::try_new("line1\nline2".to_string()).unwrap_err();
    assert_eq!(line_err, StringError::BadChar { offset: 5 });

    let text: Refined<String, BoundedText<32>> =
        Refined::try_new("line1\nline2".to_string()).unwrap();
    assert_eq!(text.as_inner(), "line1\nline2");

    let tab_err = Refined::<String, BoundedText<32>>::try_new("a\tb".to_string()).unwrap_err();
    assert_eq!(tab_err, StringError::BadChar { offset: 1 });
}
