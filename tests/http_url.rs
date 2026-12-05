//! Parsed HTTP URL boundary (`L4-05`, `ARC-L4-02`, `VS-PRIM-05`, `VS-CORE-07`).
//!
//! `HttpUrl` carries `url::Url`, not a raw string. Use `HttpUrl::parse` at
//! string boundaries so the Layer 1 pre-parse `HttpUrlLenGuard`, URL parser,
//! and HTTP policy (including the post-parse canonical byte cap) all run once
//! before downstream code receives the parsed carrier.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use url::{ParseError, Url};
use vs::{HTTP_URL_MAX_LEN, HttpUrl, HttpUrlError, Refined, admitted_set, refinement};

refinement! {
    /// Named webhook URL domain type wrapping `HttpUrl`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub WebhookUrl: Url, HttpUrl;
}

#[test]
fn http_url_parse_carries_the_parsed_url() {
    let url: Refined<Url, HttpUrl> = HttpUrl::parse("https://example.com/search?q=rust").unwrap();

    assert_eq!(url.as_inner().scheme(), "https");
    assert_eq!(url.as_inner().host_str(), Some("example.com"));
    assert_eq!(url.as_inner().path(), "/search");
    assert_eq!(url.as_inner().query(), Some("q=rust"));
    assert_eq!(url.as_inner().as_str(), "https://example.com/search?q=rust");
}

#[test]
fn http_url_rejects_empty_and_overlong_inputs_before_parse() {
    let empty = HttpUrl::parse("").unwrap_err();
    assert_eq!(empty, HttpUrlError::Empty);

    let overlong = format!("https://example.com/{}", "a".repeat(HTTP_URL_MAX_LEN));
    let error = HttpUrl::parse(&overlong).unwrap_err();
    assert_eq!(
        error,
        HttpUrlError::TooLong {
            actual: overlong.len(),
            max: HTTP_URL_MAX_LEN,
        },
    );
}

#[test]
fn http_url_enforces_canonical_cap_on_expansion_and_try_new() {
    // Percent-encoding expands `<` (1 byte) to `%3C` (3 bytes).
    let raw = format!("https://example.com/?q={}", "<".repeat(700));
    assert!(raw.len() <= HTTP_URL_MAX_LEN);
    let canonical_len = Url::parse(&raw).unwrap().as_str().len();
    assert!(canonical_len > HTTP_URL_MAX_LEN);

    assert_eq!(
        HttpUrl::parse(&raw).unwrap_err(),
        HttpUrlError::TooLong {
            actual: canonical_len,
            max: HTTP_URL_MAX_LEN,
        },
    );

    let parsed = Url::parse(&raw).unwrap();
    assert_eq!(
        Refined::<Url, HttpUrl>::try_new(parsed).unwrap_err(),
        HttpUrlError::TooLong {
            actual: canonical_len,
            max: HTTP_URL_MAX_LEN,
        },
    );
}

#[test]
fn http_url_rejects_relative_and_malformed_inputs_at_parse() {
    let relative = HttpUrl::parse("/relative/path").unwrap_err();
    assert_eq!(
        relative,
        HttpUrlError::Parse(ParseError::RelativeUrlWithoutBase),
    );

    let malformed = HttpUrl::parse("http://exa mple.com").unwrap_err();
    assert!(matches!(malformed, HttpUrlError::Parse(_)));
}

#[test]
fn http_url_rejects_non_http_missing_host_userinfo_and_fragments() {
    let ftp = HttpUrl::parse("ftp://example.com/file").unwrap_err();
    assert_eq!(ftp, HttpUrlError::UnsupportedScheme);

    let missing_host = HttpUrl::parse("https:").unwrap_err();
    assert_eq!(missing_host, HttpUrlError::MissingHost);

    let missing_host = Url::parse("file:///tmp/socket").unwrap();
    let missing_host = Refined::<Url, HttpUrl>::try_new(missing_host).unwrap_err();
    assert_eq!(missing_host, HttpUrlError::MissingHost);

    let userinfo = HttpUrl::parse("https://user:pass@example.com/").unwrap_err();
    assert_eq!(userinfo, HttpUrlError::HasUserinfo);

    let user_only = HttpUrl::parse("https://user@example.com/").unwrap_err();
    assert_eq!(user_only, HttpUrlError::HasUserinfo);

    let pass_only = HttpUrl::parse("https://:pass@example.com/").unwrap_err();
    assert_eq!(pass_only, HttpUrlError::HasUserinfo);

    let fragment = HttpUrl::parse("https://example.com/path#section").unwrap_err();
    assert_eq!(fragment, HttpUrlError::HasFragment);
}

#[test]
fn http_url_is_deliberately_opaque_to_admitted_set_and_works_in_refinement_macro() {
    assert_eq!(admitted_set!(Url, HttpUrl), "opaque (hand-written refine)");

    let parsed = Url::parse("https://hooks.example.test/v1").unwrap();
    let hook = WebhookUrl::try_new(parsed).unwrap();
    assert_eq!(hook.as_inner().host_str(), Some("hooks.example.test"));
    assert_eq!(hook.clone(), hook);

    let bad = Url::parse("ftp://hooks.example.test/v1").unwrap();
    assert_eq!(
        WebhookUrl::try_new(bad).unwrap_err(),
        HttpUrlError::UnsupportedScheme,
    );
}
