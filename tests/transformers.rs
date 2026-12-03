//! Transformers: rewrite input before the inner rule runs.
//!
//! Covers `AsciiLowercase<R>`, `AsciiUppercase<R>`, `Trim<R>`, stacked
//! transformers, and positive-control whole-pipeline composition
//! `And<Trim<NonEmpty>, LenChars<3, 3>>`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::primitive::{LenChars, NonEmpty};
use vs::transform::{AsciiLowercase, AsciiUppercase, Trim};
use vs::{And, Refined};

#[test]
fn ascii_lowercase_canonicalises_input_before_inner_rule_runs() {
    let lower: Refined<String, AsciiLowercase<NonEmpty>> =
        Refined::try_new("HELLO".to_string()).unwrap();
    assert_eq!(lower.as_inner(), "hello");
}

#[test]
fn ascii_uppercase_canonicalises_input_before_inner_rule_runs() {
    let upper: Refined<String, AsciiUppercase<NonEmpty>> =
        Refined::try_new("hello".to_string()).unwrap();
    assert_eq!(upper.as_inner(), "HELLO");
}

#[test]
fn trim_strips_whitespace_and_rejects_whitespace_only_input() {
    let trimmed: Refined<String, Trim<NonEmpty>> = Refined::try_new("  hi  ".to_string()).unwrap();
    assert_eq!(trimmed.as_inner(), "hi");

    let blank = Refined::<String, Trim<NonEmpty>>::try_new("   ".to_string());
    let _err = blank.unwrap_err();
}

#[test]
fn transformers_compose_and_produce_equal_refined_values_for_equivalent_inputs() {
    let canon: Refined<String, Trim<AsciiLowercase<NonEmpty>>> =
        Refined::try_new(" Hello ".to_string()).unwrap();
    assert_eq!(canon.as_inner(), "hello");

    let other: Refined<String, Trim<AsciiLowercase<NonEmpty>>> =
        Refined::try_new("hello".to_string()).unwrap();
    assert_eq!(canon.as_inner(), other.as_inner());
}

#[test]
fn positive_control_trim_then_len_chars_is_idempotent() {
    type TrimmedThree = And<Trim<NonEmpty>, LenChars<3, 3>>;
    let ok: Refined<String, TrimmedThree> = Refined::try_new("  abc  ".to_string()).unwrap();
    assert_eq!(ok.as_inner(), "abc");

    let again: Refined<String, TrimmedThree> = Refined::try_new(ok.as_inner().clone()).unwrap();
    assert_eq!(again, ok);

    let short = Refined::<String, TrimmedThree>::try_new(" a ".to_string());
    let _err = short.unwrap_err();
}
