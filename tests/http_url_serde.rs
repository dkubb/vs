//! Serde ingress and egress for parsed HTTP URLs (`L4-05`, `ARC-L4-02`,
//! `VS-CORE-06`, `VS-CORE-07`, `VS-TCB-02`).
//!
//! Deserialization routes a JSON string through `HttpUrl::parse`, so the
//! stored carrier is `url::Url` and both pre-parse and post-parse canonical
//! length caps run on wire ingress; serialization emits the URL's canonical
//! string form transparently.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use serde::{Deserialize, Serialize};
use url::Url;
use vs::{HTTP_URL_MAX_LEN, HttpUrl, Refined, refinement};

#[derive(Debug, Serialize, Deserialize, PartialEq, Eq)]
struct Callback {
    endpoint: Refined<Url, HttpUrl>,
}

refinement! {
    /// Named domain type verifying `refinement!` serde forwarding for `HttpUrl`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub CallbackUrl: Url, HttpUrl;
}

#[test]
fn http_url_round_trips_through_json_as_a_string() {
    let json = r#"{"endpoint":"https://example.com/callback?token=abc"}"#;
    let parsed: Callback = serde_json::from_str(json).unwrap();

    assert_eq!(parsed.endpoint.as_inner().scheme(), "https");
    assert_eq!(parsed.endpoint.as_inner().host_str(), Some("example.com"));

    let encoded = serde_json::to_string(&parsed).unwrap();
    assert_eq!(encoded, json);
}

#[test]
fn http_url_deserialize_handles_escaped_json_strings() {
    let json = r#"{"endpoint":"https:\/\/example.com\/callback"}"#;
    let parsed: Callback = serde_json::from_str(json).unwrap();
    assert_eq!(
        parsed.endpoint.as_inner().as_str(),
        "https://example.com/callback",
    );
}

#[test]
fn http_url_deserialize_enforces_pre_parse_and_canonical_caps() {
    let empty = serde_json::from_str::<Callback>(r#"{"endpoint":""}"#).unwrap_err();
    assert!(empty.to_string().contains("url is empty"));

    let overlong = format!(
        r#"{{"endpoint":"https://example.com/{}"}}"#,
        "a".repeat(HTTP_URL_MAX_LEN),
    );
    let error = serde_json::from_str::<Callback>(&overlong).unwrap_err();
    assert!(error.to_string().contains("url byte length"));

    // Expansion-over-cap on wire ingress: raw JSON string fits under 2048
    // bytes, but `%3C` percent-encoding expands the canonical URL past 2048.
    let expanding = format!(
        r#"{{"endpoint":"https://example.com/?q={}"}}"#,
        "<".repeat(700),
    );
    let expanded_err = serde_json::from_str::<Callback>(&expanding).unwrap_err();
    assert!(expanded_err.to_string().contains("url byte length"));
    assert!(expanded_err.to_string().contains("exceeds maximum 2048"));
}

#[test]
fn http_url_deserialize_rejects_policy_violations_and_non_strings() {
    let ftp = serde_json::from_str::<Callback>(r#"{"endpoint":"ftp://example.com/"}"#).unwrap_err();
    assert!(ftp.to_string().contains("http or https"));

    let missing_host = serde_json::from_str::<Callback>(r#"{"endpoint":"https:"}"#).unwrap_err();
    assert!(missing_host.to_string().contains("host"));

    let userinfo = serde_json::from_str::<Callback>(r#"{"endpoint":"https://user@example.com/"}"#)
        .unwrap_err();
    assert!(userinfo.to_string().contains("userinfo"));

    let fragment = serde_json::from_str::<Callback>(r#"{"endpoint":"https://example.com/#frag"}"#)
        .unwrap_err();
    assert!(fragment.to_string().contains("fragment"));

    let wrong_type = serde_json::from_str::<Callback>(r#"{"endpoint":42}"#).unwrap_err();
    let msg = wrong_type.to_string();
    assert!(msg.contains("invalid type"), "unexpected error: {msg}");
    assert!(
        msg.contains("HTTP or HTTPS URL"),
        "visitor expecting text missing: {msg}",
    );
}

#[test]
fn refinement_newtype_over_http_url_round_trips_json() {
    let json = r#""https://hooks.example.test/events""#;
    let url: CallbackUrl = serde_json::from_str(json).unwrap();
    assert_eq!(serde_json::to_string(&url).unwrap(), json);
}
