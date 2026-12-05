//! Constructive proptest strategy for parsed HTTP URLs (`L4-05`, `ARC-L4-02`,
//! `VS-SCH-02`).
//!
//! The `HttpUrl` strategy builds admissible URLs directly: `http` or `https`,
//! host present, no userinfo, no fragment, and within `HTTP_URL_MAX_LEN`. It
//! converges on `Refined::try_new` without downstream rejection sampling.

use proptest::proptest;
use url::Url;
use vs::{ArbitraryRule, HTTP_URL_MAX_LEN, HttpUrl, Refined, SizeProfile, profiled_refined};

const fn assert_rule<T: vs::StableModel + core::fmt::Debug + 'static, R>()
where
    R: ArbitraryRule<T>,
{
}

#[test]
fn http_url_has_an_arbitrary_rule_impl() {
    assert_rule::<Url, HttpUrl>();
}

#[test]
fn arbitrary_http_url_values_are_admissible_by_construction() {
    proptest!(|(url in proptest::arbitrary::any::<Refined<Url, HttpUrl>>())| {
        let inner = url.as_inner();
        assert!(matches!(inner.scheme(), "http" | "https"));
        assert!(inner.host().is_some());
        assert_eq!(inner.username(), "");
        assert!(inner.password().is_none());
        assert!(inner.fragment().is_none());
        assert!(inner.as_str().len() <= HTTP_URL_MAX_LEN);
        assert_eq!(
            HttpUrl::parse(inner.as_str()).map(Refined::into_inner),
            Ok(inner.clone()),
        );
    });
}

#[test]
fn profiled_http_url_values_are_admissible_by_construction() {
    proptest!(|(url in profiled_refined::<Url, HttpUrl>(SizeProfile::small_valid(64)))| {
        let inner = url.as_inner();
        assert!(matches!(inner.scheme(), "http" | "https"));
        assert!(inner.host().is_some());
        assert!(inner.as_str().len() <= HTTP_URL_MAX_LEN);
    });
}
