//! Hex hashes: strict, permissive, normalized.
//!
//! Covers `HexFixedLower<40>`, `HexFixedAny<40>`, and `HexFixedNormalized<40>`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::Refined;
use vs::primitive::{HexFixedAny, HexFixedLower, HexFixedNormalized};

const MIXED: &str = "DA39A3EE5E6B4B0D3255BFEF95601890AFD80709";

#[test]
fn hex_fixed_lower_rejects_uppercase_and_admits_lowercase_verbatim() {
    let strict_err = Refined::<String, HexFixedLower<40>>::try_new(MIXED.to_string());
    let _err = strict_err.unwrap_err();

    let lower_in = MIXED.to_ascii_lowercase();
    let strict_ok: Refined<String, HexFixedLower<40>> = Refined::try_new(lower_in.clone()).unwrap();
    assert_eq!(strict_ok.as_inner(), &lower_in);
}

#[test]
fn hex_fixed_any_admits_mixed_case_and_stores_input_verbatim() {
    let any_ok: Refined<String, HexFixedAny<40>> = Refined::try_new(MIXED.to_string()).unwrap();
    assert_eq!(any_ok.as_inner(), MIXED);
}

#[test]
fn hex_fixed_normalized_admits_mixed_case_and_canonicalises_to_lowercase() {
    let lower_in = MIXED.to_ascii_lowercase();
    let normalized: Refined<String, HexFixedNormalized<40>> =
        Refined::try_new(MIXED.to_string()).unwrap();
    assert_eq!(normalized.as_inner(), &lower_in);
    assert_ne!(normalized.as_inner(), MIXED);

    let again: Refined<String, HexFixedNormalized<40>> = Refined::try_new(lower_in).unwrap();
    assert_eq!(again.as_inner(), normalized.as_inner());
}
