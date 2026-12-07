//! Layer 4 quarantined HTTP URL boundary rule (`ARC-L4-02`, `VS-CORE-06`,
//! `VS-CORE-07`, `VS-PRIM-05`, `VS-SCH-02`, `VS-TCB-01`, `VS-TCB-02`).
//!
//! [`HttpUrl`] is a pure-filter rule over the parsed [`url::Url`] carrier.
//! Rather than validating raw strings downstream, the boundary parses once,
//! enforces Layer 1's verified [`HttpUrlLenGuard`] byte-length cap (`1..=2048`)
//! on **both** raw ingress and the post-parse canonical carried form, and
//! carries the parsed `Url` downstream.
//!
//! ## Trust boundary (`VS-TCB-01`)
//!
//! - **Verified outside TCB:** raw-ingress length guarding in [`HttpUrl::parse`],
//!   canonical carried length guarding in [`HttpUrl::refine`] (delegating to
//!   Layer 1 [`HttpUrlLenGuard`]), policy check precedence, and [`PureFilter`]
//!   identity preservation (`out == raw`).
//! - **Quarantined Layer 4 TCB:** `url::Url::parse`, `url::Url` component
//!   projections (`as_str`, `host`, `scheme`, `username`, `password`,
//!   `fragment`, `clone`), `ParseError` mapping, `serde` wire bridging, and
//!   `proptest` strategy construction.
//! - **Opaque schema policy (`VS-SCH-01`):** [`HttpUrl`] deliberately omits
//!   [`crate::SchemaRule`]; [`crate::admitted_set!`] falls back cleanly to
//!   `"opaque (hand-written refine)"`.
//! - **Single audited construction point:** zero `Refined::from_proven` calls
//!   exist in this module; [`HttpUrl::parse`], `DeserializeRule`, and
//!   `ArbitraryRule` all converge on [`Refined::try_new`].

use crate::kernel::carrier::Refined;
use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedClone};
use crate::primitive::pure_engines::{HttpUrlLenError, HttpUrlLenGuard};
use ::url::{ParseError, Url};
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

/// Verus external type specification for `url::Url` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUrl(Url);

/// Verus external type specification for `url::ParseError` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExParseError(ParseError);

/// Uninterpreted UTF-8 canonical serialization bytes of a parsed `url::Url`
/// (Layer 4 TCB projection of `Url::as_str().as_bytes()`).
pub uninterp spec fn spec_url_canonical_bytes(url: Url) -> Seq<u8>;

/// Uninterpreted host-presence projection of a parsed `url::Url`
/// (Layer 4 TCB projection of `Url::host().is_some()`).
pub uninterp spec fn spec_url_has_host(url: Url) -> bool;

/// Uninterpreted HTTP(S) scheme projection of a parsed `url::Url`
/// (Layer 4 TCB projection of `matches!(Url::scheme(), "http" | "https")`).
pub uninterp spec fn spec_url_is_http_scheme(url: Url) -> bool;

/// Uninterpreted userinfo-presence projection of a parsed `url::Url`
/// (Layer 4 TCB projection of `!Url::username().is_empty() || Url::password().is_some()`).
pub uninterp spec fn spec_url_has_userinfo(url: Url) -> bool;

/// Uninterpreted fragment-presence projection of a parsed `url::Url`
/// (Layer 4 TCB projection of `Url::fragment().is_some()`).
pub uninterp spec fn spec_url_has_fragment(url: Url) -> bool;

impl Model for Url {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for Url {

}

impl VerifiedClone for Url {
    #[verifier::external_body]
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        url_clone_impl(self)
    }
}

/// Maximum accepted HTTP URL byte length (`2048`), backed directly by Layer 1
/// [`HttpUrlLenGuard::MAX_LEN`].
///
/// Enforced twice: on the raw ingress string before parsing (denial-of-service
/// guard) and on the parsed URL's canonical form inside [`HttpUrl::refine`]
/// (carrier invariant). Because WHATWG URL parsing can expand inputs via
/// percent-encoding or IDN punycode, checking the canonical carried form
/// guarantees every carried value stays within `HTTP_URL_MAX_LEN` and satisfies
/// the serde round-trip law (`VS-CORE-06`, `VS-CORE-07`).
pub const HTTP_URL_MAX_LEN: usize = HttpUrlLenGuard::MAX_LEN;

/// Errors produced by [`HttpUrl`] (`VS-CORE-05`, `ARC-L4-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum HttpUrlError {
    /// Empty input at the string boundary.
    Empty,
    /// Input exceeded [`HTTP_URL_MAX_LEN`] bytes — either the raw ingress
    /// string before parsing or the parsed URL's canonical form in `refine`.
    TooLong {
        /// Observed UTF-8 byte length (raw or canonical, per the failing check).
        actual: usize,
        /// Maximum accepted UTF-8 byte length ([`HTTP_URL_MAX_LEN`]).
        max: usize,
    },
    /// The `url` parser rejected the input.
    Parse(ParseError),
    /// Scheme is neither `http` nor `https`.
    UnsupportedScheme,
    /// Parsed URL (or raw ingress via `ParseError::EmptyHost`) has no host.
    MissingHost,
    /// Parsed URL includes a non-empty username or a password.
    HasUserinfo,
    /// Parsed URL includes a `#fragment`.
    HasFragment,
}

impl Model for HttpUrlError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for HttpUrlError {

}

/// Specification mapping from Layer 1 [`HttpUrlLenError`] to [`HttpUrlError`].
pub open spec fn spec_map_len_error(err: HttpUrlLenError) -> HttpUrlError {
    match err {
        HttpUrlLenError::Empty => HttpUrlError::Empty,
        HttpUrlLenError::TooLong { actual } => HttpUrlError::TooLong {
            actual,
            max: HTTP_URL_MAX_LEN,
        },
    }
}

/// Convert a Layer 1 [`HttpUrlLenError`] into [`HttpUrlError`].
#[inline]
const fn map_len_error(err: HttpUrlLenError) -> (out: HttpUrlError)
    ensures
        out == spec_map_len_error(err),
{
    match err {
        HttpUrlLenError::Empty => HttpUrlError::Empty,
        HttpUrlLenError::TooLong { actual } => HttpUrlError::TooLong {
            actual,
            max: HTTP_URL_MAX_LEN,
        },
    }
}

/// Layer 4 TCB projection borrowing `url.as_str()`.
#[verifier::external_body]
#[inline]
fn url_as_str(url: &Url) -> (out: &str)
    ensures
        out.spec_bytes() == spec_url_canonical_bytes(*url),
{
    url_as_str_impl(url)
}

/// Layer 4 TCB projection checking `url.host().is_some()`.
#[verifier::external_body]
#[inline]
fn url_has_host(url: &Url) -> (ok: bool)
    ensures
        ok == spec_url_has_host(*url),
{
    url_has_host_impl(url)
}

/// Layer 4 TCB projection checking `matches!(url.scheme(), "http" | "https")`.
#[verifier::external_body]
#[inline]
fn url_is_http_scheme(url: &Url) -> (ok: bool)
    ensures
        ok == spec_url_is_http_scheme(*url),
{
    url_is_http_scheme_impl(url)
}

/// Layer 4 TCB projection checking whether `url` carries userinfo.
#[verifier::external_body]
#[inline]
fn url_has_userinfo(url: &Url) -> (has: bool)
    ensures
        has == spec_url_has_userinfo(*url),
{
    url_has_userinfo_impl(url)
}

/// Layer 4 TCB projection checking `url.fragment().is_some()`.
#[verifier::external_body]
#[inline]
fn url_has_fragment(url: &Url) -> (has: bool)
    ensures
        has == spec_url_has_fragment(*url),
{
    url_has_fragment_impl(url)
}

/// Layer 4 TCB bridge calling `url::Url::parse` with `EmptyHost -> MissingHost`
/// mapping.
#[verifier::external_body]
#[inline]
fn parse_raw_url(raw: &str) -> Result<Url, HttpUrlError> {
    parse_raw_url_impl(raw)
}

/// Exact admissibility specification for [`HttpUrl`] over a parsed `url::Url`.
pub open spec fn spec_http_url_admits(raw: Url) -> bool {
    HttpUrlLenGuard::spec_admits_len(spec_url_canonical_bytes(raw).len() as int)
        && spec_url_has_host(raw) && spec_url_is_http_scheme(raw) && !spec_url_has_userinfo(raw)
        && !spec_url_has_fragment(raw)
}

/// Exact deterministic rejection error specification for [`HttpUrl`].
pub open spec fn spec_http_url_error(raw: Url) -> HttpUrlError {
    if !HttpUrlLenGuard::spec_admits_len(spec_url_canonical_bytes(raw).len() as int) {
        spec_map_len_error(
            HttpUrlLenGuard::spec_error_len(spec_url_canonical_bytes(raw).len() as int),
        )
    } else if !spec_url_has_host(raw) {
        HttpUrlError::MissingHost
    } else if !spec_url_is_http_scheme(raw) {
        HttpUrlError::UnsupportedScheme
    } else if spec_url_has_userinfo(raw) {
        HttpUrlError::HasUserinfo
    } else {
        HttpUrlError::HasFragment
    }
}

/// Parsed HTTP or HTTPS request URL with a host, no userinfo, no fragment, and
/// a canonical serialized form of `1..=2048` UTF-8 bytes (`ARC-L4-02`,
/// `VS-PRIM-05`, `VS-CORE-07`).
///
/// Use [`HttpUrl::parse`] at string boundaries so the Layer 1 pre-parse
/// [`HttpUrlLenGuard`] and [`Url::parse`] both execute before narrowing; use
/// [`Refined::try_new`] when the input is already a parsed [`Url`]. Both paths
/// enforce the exact same carried policy, including the post-parse canonical
/// byte cap.
///
/// # Examples
///
/// ```
/// use url::Url;
/// use vs_core::{HttpUrl, HttpUrlError, Refined};
///
/// // Admit: parse from string, carry the parsed URL.
/// let ok: Refined<Url, HttpUrl> =
///     HttpUrl::parse("https://example.com/search?q=rust").expect("valid https url");
/// assert_eq!(ok.as_inner().scheme(), "https");
/// assert_eq!(ok.as_inner().host_str(), Some("example.com"));
/// assert_eq!(ok.as_inner().as_str(), "https://example.com/search?q=rust");
///
/// // Reject: only HTTP and HTTPS schemes are admissible.
/// let err = HttpUrl::parse("ftp://example.com/file").expect_err("ftp must fail");
/// assert_eq!(err, HttpUrlError::UnsupportedScheme);
/// ```
pub struct HttpUrl;

impl HttpUrl {
    /// Parse and refine an HTTP(S) request URL from a string boundary.
    ///
    /// Pipeline:
    /// 1. Enforce Layer 1 [`HttpUrlLenGuard::check_str`] on `raw` (rejecting
    ///    empty input and inputs longer than [`HTTP_URL_MAX_LEN`] bytes before
    ///    invoking the parser).
    /// 2. Parse with [`Url::parse`], mapping `ParseError::EmptyHost` to
    ///    [`HttpUrlError::MissingHost`] and all other parser failures to
    ///    [`HttpUrlError::Parse`].
    /// 3. Narrow via [`Refined::try_new`], which re-checks
    ///    [`HttpUrlLenGuard::check_str`] on the canonical serialized form
    ///    (catching percent-encoding / punycode expansion over the cap) and
    ///    enforces host, scheme, userinfo, and fragment policy.
    ///
    /// # Errors
    ///
    /// Returns [`HttpUrlError`] when the raw string violates the pre-parse cap,
    /// fails URL parsing, or violates the HTTP request-URL policy.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::{HttpUrl, HttpUrlError};
    ///
    /// let url = HttpUrl::parse("http://example.test/path").expect("valid http url");
    /// assert_eq!(url.as_inner().host_str(), Some("example.test"));
    /// assert_eq!(url.as_inner().path(), "/path");
    ///
    /// assert_eq!(
    ///     HttpUrl::parse("https://example.test/path#frag"),
    ///     Err(HttpUrlError::HasFragment),
    /// );
    /// ```
    #[expect(
        clippy::question_mark,
        reason = "Verus does not support `?` inside `verus!` blocks"
    )]
    #[inline]
    pub fn parse(raw: &str) -> (res: Result<Refined<Url, Self>, HttpUrlError>)
        ensures
            !HttpUrlLenGuard::spec_admits_len(raw.spec_bytes().len() as int) ==> res == Err::<
                Refined<Url, Self>,
                HttpUrlError,
            >(spec_map_len_error(HttpUrlLenGuard::spec_error_len(raw.spec_bytes().len() as int))),
            match res {
                Ok(v) => HttpUrlLenGuard::spec_admits_len(raw.spec_bytes().len() as int)
                    && Self::spec_carried(v.model()),
                Err(_) => true,
            },
    {
        match HttpUrlLenGuard::check_str(raw) {
            Ok(()) => {},
            Err(err) => return Err(map_len_error(err)),
        }
        let parsed = match parse_raw_url(raw) {
            Ok(url) => url,
            Err(err) => return Err(err),
        };
        Refined::<Url, Self>::try_new(parsed)
    }
}

impl SpecRule<Url> for HttpUrl {
    type Error = HttpUrlError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Url) -> bool {
        spec_http_url_admits(raw)
    }

    open spec fn spec_canon(raw: Url) -> Url {
        raw
    }

    open spec fn spec_carried(val: Url) -> bool {
        spec_http_url_admits(val)
    }

    open spec fn spec_error(raw: Url) -> HttpUrlError {
        spec_http_url_error(raw)
    }

    proof fn lemma_canon_carried(_raw: Url) {
    }

    proof fn lemma_carried_admits(_val: Url) {
    }

    proof fn lemma_carried_idempotent(_val: Url) {
    }
}

impl Rule<Url> for HttpUrl {
    #[inline]
    fn refine(url: Url) -> (res: Result<Url, HttpUrlError>) {
        // Re-check Layer 1 `HttpUrlLenGuard` against the canonical carried form
        // so both `try_new` (already-parsed `Url`) and `parse` (expansion via
        // percent-encoding or IDN punycode) obey the same `<= 2048` invariant.
        match HttpUrlLenGuard::check_str(url_as_str(&url)) {
            Ok(()) => {},
            Err(err) => return Err(map_len_error(err)),
        }
        if !url_has_host(&url) {
            return Err(HttpUrlError::MissingHost);
        }
        if !url_is_http_scheme(&url) {
            return Err(HttpUrlError::UnsupportedScheme);
        }
        if url_has_userinfo(&url) {
            return Err(HttpUrlError::HasUserinfo);
        }
        if url_has_fragment(&url) {
            return Err(HttpUrlError::HasFragment);
        }
        Ok(url)
    }
}

impl PureSealed<Url> for HttpUrl {

}

impl PureFilter<Url> for HttpUrl {
    proof fn lemma_pure_filter(_x: Url) {
    }
}

} // verus!
// ─── Outside-Verus Layer 4 TCB helpers, formatting, codecs, and proptest ────
impl Display for HttpUrlError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("url is empty"),
            Self::TooLong { actual, max } => {
                write!(f, "url byte length {actual} exceeds maximum {max}")
            }
            Self::Parse(error) => write!(f, "url parse error: {error}"),
            Self::UnsupportedScheme => f.write_str("url scheme must be http or https"),
            Self::MissingHost => f.write_str("url must include a host"),
            Self::HasUserinfo => f.write_str("url must not include userinfo"),
            Self::HasFragment => f.write_str("url must not include a fragment"),
        }
    }
}

impl Error for HttpUrlError {}

#[inline]
fn url_as_str_impl(url: &Url) -> &str {
    url.as_str()
}

#[inline]
fn url_has_host_impl(url: &Url) -> bool {
    url.host().is_some()
}

#[inline]
fn url_is_http_scheme_impl(url: &Url) -> bool {
    matches!(url.scheme(), "http" | "https")
}

#[inline]
fn url_has_userinfo_impl(url: &Url) -> bool {
    !url.username().is_empty() || url.password().is_some()
}

#[inline]
fn url_has_fragment_impl(url: &Url) -> bool {
    url.fragment().is_some()
}

#[inline]
fn url_clone_impl(url: &Url) -> Url {
    url.clone()
}

#[inline]
fn parse_raw_url_impl(raw: &str) -> Result<Url, HttpUrlError> {
    Url::parse(raw).map_err(parse_error)
}

#[inline]
const fn parse_error(parsed_error: ParseError) -> HttpUrlError {
    if matches!(parsed_error, ParseError::EmptyHost) {
        HttpUrlError::MissingHost
    } else {
        HttpUrlError::Parse(parsed_error)
    }
}

#[cfg(feature = "url-serde")]
struct HttpUrlVisitor<F>(F);

#[cfg(feature = "url-serde")]
impl<Out, F> serde::de::Visitor<'_> for HttpUrlVisitor<F>
where
    Out: Display,
    F: FnMut(HttpUrlError) -> Out,
{
    type Value = Refined<Url, HttpUrl>;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("an HTTP or HTTPS URL string")
    }

    #[inline]
    fn visit_str<E>(mut self, value: &str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        HttpUrl::parse(value).map_err(|err| E::custom((self.0)(err)))
    }
}

#[cfg(feature = "url-serde")]
struct HttpUrlCappedRawVisitor<F>(F);

#[cfg(feature = "url-serde")]
impl<Out, F> serde::de::Visitor<'_> for HttpUrlCappedRawVisitor<F>
where
    Out: Display,
    F: FnMut(HttpUrlError) -> Out,
{
    type Value = Url;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a URL string")
    }

    #[inline]
    fn visit_str<E>(mut self, value: &str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        match HttpUrlLenGuard::check_str(value) {
            Ok(()) | Err(HttpUrlLenError::Empty) => Url::parse(value).map_err(E::custom),
            Err(HttpUrlLenError::TooLong { actual }) => {
                let err = HttpUrlError::TooLong {
                    actual,
                    max: HTTP_URL_MAX_LEN,
                };
                Err(E::custom((self.0)(err)))
            }
        }
    }
}

#[cfg(feature = "url-serde")]
impl<'de> crate::boundary::serde::DeserializeRule<'de, Url> for HttpUrl {
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<crate::boundary::serde::StreamingCap> = Some(
        crate::boundary::serde::StreamingCap::StrBytes(HTTP_URL_MAX_LEN),
    );
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Url, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<Url, Self>, D::Error>
    where
        Url: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        deserializer.deserialize_str(HttpUrlVisitor(map_err))
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, map_err: F) -> Result<Url, D::Error>
    where
        Url: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        deserializer.deserialize_str(HttpUrlCappedRawVisitor(map_err))
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        _on_overflow: F,
    ) -> Result<Url, D::Error>
    where
        Url: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(Url) -> Result<Url, E>,
    {
        Self::deserialize_capped_raw(deserializer, core::convert::identity)
    }
}

#[cfg(feature = "proptest")]
impl crate::boundary::proptest::ArbitraryRule<Url> for HttpUrl {
    type Strategy = proptest::strategy::BoxedStrategy<Url>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use alloc::borrow::Cow;
        use alloc::format;
        use alloc::string::String;
        use proptest::collection::vec;
        use proptest::prop_oneof;
        use proptest::strategy::{Just, Strategy as _};

        let scheme = prop_oneof![Just("http"), Just("https")];
        let label_first = proptest::char::range('a', 'z');
        let label_tail = proptest::char::ranges(Cow::Borrowed(&['a'..='z', '0'..='9']));
        let label = (label_first, vec(label_tail, 0_usize..=8_usize))
            .prop_map(|(first, tail)| core::iter::once(first).chain(tail).collect::<String>());
        let host = (label.clone(), label).prop_map(|(left, right)| format!("{left}.{right}.test"));
        let path_char = proptest::char::ranges(Cow::Borrowed(&[
            'a'..='z',
            'A'..='Z',
            '0'..='9',
            '-'..='-',
            '_'..='_',
            '.'..='.',
        ]));
        let segment = vec(path_char, 0_usize..=8_usize)
            .prop_map(|chars| chars.into_iter().collect::<String>());
        let path = vec(segment, 0_usize..=3_usize).prop_map(|segments| segments.join("/"));

        (scheme, host, path)
            .prop_map(|(scheme, host, path)| {
                let raw = format!("{scheme}://{host}/{path}");
                Url::parse(&raw).expect("constructed HTTP URL must parse")
            })
            .boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "unit tests unwrap known-valid fixtures"
)]
mod tests {
    use super::{HTTP_URL_MAX_LEN, HttpUrl, HttpUrlError, parse_error};
    use crate::admitted_set;
    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Check, Filter, Model, Rule, StableModel};
    use crate::primitive::pure_engines::HttpUrlLenGuard;
    use ::url::{ParseError, Url};
    use alloc::string::ToString as _;

    #[test]
    fn max_len_constant_matches_layer1_guard() {
        assert_eq!(HTTP_URL_MAX_LEN, HttpUrlLenGuard::MAX_LEN);
        assert_eq!(HTTP_URL_MAX_LEN, 2_048);
    }

    #[test]
    fn parse_admits_http_and_https_urls() {
        let http = HttpUrl::parse("http://example.com/path").unwrap();
        assert_eq!(http.as_inner().scheme(), "http");
        assert_eq!(http.as_inner().host_str(), Some("example.com"));
        assert_eq!(http.as_inner().path(), "/path");

        let https = HttpUrl::parse("https://example.com/path?x=1").unwrap();
        assert_eq!(https.as_inner().scheme(), "https");
        assert_eq!(https.as_inner().query(), Some("x=1"));
    }

    #[test]
    fn parse_rejects_empty_before_parser() {
        let error = HttpUrl::parse("").unwrap_err();
        assert_eq!(error, HttpUrlError::Empty);
    }

    #[test]
    fn parse_rejects_overlong_before_parser_even_if_malformed() {
        let raw = alloc::format!("not-a-url-{}", "x".repeat(HTTP_URL_MAX_LEN));
        let error = HttpUrl::parse(&raw).unwrap_err();
        assert_eq!(
            error,
            HttpUrlError::TooLong {
                actual: raw.len(),
                max: HTTP_URL_MAX_LEN,
            },
        );
    }

    #[test]
    fn parse_rejects_at_exact_cap_plus_one() {
        let prefix = "https://example.com/";
        let raw = alloc::format!(
            "{prefix}{}",
            "a".repeat(HTTP_URL_MAX_LEN - prefix.len() + 1)
        );
        assert_eq!(raw.len(), HTTP_URL_MAX_LEN + 1);
        assert_eq!(
            HttpUrl::parse(&raw).unwrap_err(),
            HttpUrlError::TooLong {
                actual: HTTP_URL_MAX_LEN + 1,
                max: HTTP_URL_MAX_LEN,
            },
        );
    }

    #[test]
    fn parse_rejects_parser_errors() {
        let error = HttpUrl::parse("://not-a-url").unwrap_err();
        assert_eq!(
            error,
            HttpUrlError::Parse(ParseError::RelativeUrlWithoutBase)
        );
    }

    #[test]
    fn parse_maps_empty_host_to_missing_host() {
        assert_eq!(
            HttpUrl::parse("https:").unwrap_err(),
            HttpUrlError::MissingHost
        );
        assert_eq!(
            HttpUrl::parse("http://").unwrap_err(),
            HttpUrlError::MissingHost
        );
    }

    #[test]
    fn parse_error_maps_empty_host_and_preserves_parser_variants() {
        assert_eq!(
            parse_error(ParseError::EmptyHost),
            HttpUrlError::MissingHost
        );

        for error in [
            ParseError::IdnaError,
            ParseError::InvalidPort,
            ParseError::InvalidIpv4Address,
            ParseError::InvalidIpv6Address,
            ParseError::InvalidDomainCharacter,
            ParseError::RelativeUrlWithoutBase,
            ParseError::RelativeUrlWithCannotBeABaseBase,
            ParseError::SetHostOnCannotBeABaseUrl,
            ParseError::Overflow,
        ] {
            assert_eq!(parse_error(error), HttpUrlError::Parse(error));
        }
    }

    #[test]
    fn refine_rejects_canonical_form_over_cap_via_try_new() {
        let prefix = "https://example.com/";
        let raw = alloc::format!(
            "{prefix}{}",
            "a".repeat(HTTP_URL_MAX_LEN - prefix.len() + 1)
        );
        let parsed = Url::parse(&raw).unwrap();
        let actual = parsed.as_str().len();
        assert_eq!(actual, HTTP_URL_MAX_LEN + 1);

        let error = Refined::<Url, HttpUrl>::try_new(parsed).unwrap_err();
        assert_eq!(
            error,
            HttpUrlError::TooLong {
                actual,
                max: HTTP_URL_MAX_LEN,
            },
        );
    }

    #[test]
    fn parse_rejects_input_whose_canonical_form_expands_over_cap() {
        // 700 `<` characters percent-encode to `%3C` (3 bytes each), so an
        // ingress string well under the pre-parse cap carries a canonical form
        // exceeding `HTTP_URL_MAX_LEN`.
        let raw = alloc::format!("https://example.com/?q={}", "<".repeat(700));
        assert!(raw.len() <= HTTP_URL_MAX_LEN);
        let canonical_len = Url::parse(&raw).unwrap().as_str().len();
        assert!(canonical_len > HTTP_URL_MAX_LEN);

        let error = HttpUrl::parse(&raw).unwrap_err();
        assert_eq!(
            error,
            HttpUrlError::TooLong {
                actual: canonical_len,
                max: HTTP_URL_MAX_LEN,
            },
        );
    }

    #[test]
    fn parse_enforces_exact_canonical_cap_boundary_under_expansion() {
        // `https://example.com/?q=` is 23 bytes. Each `<` expands to 3 bytes (`%3C`).
        // 675 `<` chars => 23 + 2025 = 2048 bytes (exact cap: admitted).
        let at_cap = alloc::format!("https://example.com/?q={}", "<".repeat(675));
        assert!(at_cap.len() < HTTP_URL_MAX_LEN);
        let admitted = HttpUrl::parse(&at_cap).unwrap();
        assert_eq!(admitted.as_inner().as_str().len(), HTTP_URL_MAX_LEN);

        // Adding one ASCII byte pushes canonical length to 2049 (rejected).
        let over_cap = alloc::format!("{at_cap}x");
        assert!(over_cap.len() < HTTP_URL_MAX_LEN);
        assert_eq!(
            HttpUrl::parse(&over_cap).unwrap_err(),
            HttpUrlError::TooLong {
                actual: HTTP_URL_MAX_LEN + 1,
                max: HTTP_URL_MAX_LEN,
            },
        );
    }

    #[test]
    fn admitted_canonical_form_is_re_admissible() {
        let prefix = "https://example.com/";
        let raw = alloc::format!("{prefix}{}", "a".repeat(HTTP_URL_MAX_LEN - prefix.len()));
        let admitted = HttpUrl::parse(&raw).unwrap();
        assert_eq!(admitted.as_inner().as_str().len(), HTTP_URL_MAX_LEN);

        let round_tripped = HttpUrl::parse(admitted.as_inner().as_str()).unwrap();
        assert_eq!(round_tripped.as_inner(), admitted.as_inner());
    }

    #[test]
    fn refine_rejects_unsupported_scheme() {
        let parsed = Url::parse("ftp://example.com/file").unwrap();
        let error = Refined::<Url, HttpUrl>::try_new(parsed).unwrap_err();
        assert_eq!(error, HttpUrlError::UnsupportedScheme);
    }

    #[test]
    fn refine_rejects_missing_host_before_unsupported_scheme() {
        let parsed = Url::parse("file:///tmp/socket").unwrap();
        let error = Refined::<Url, HttpUrl>::try_new(parsed).unwrap_err();
        assert_eq!(error, HttpUrlError::MissingHost);
    }

    #[test]
    fn refine_rejects_userinfo_combinations() {
        let both = Url::parse("https://user:pass@example.com/").unwrap();
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(both).unwrap_err(),
            HttpUrlError::HasUserinfo,
        );

        let user_only = Url::parse("https://user@example.com/").unwrap();
        assert_eq!(user_only.password(), None);
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(user_only).unwrap_err(),
            HttpUrlError::HasUserinfo,
        );

        let pass_only = Url::parse("https://:pass@example.com/").unwrap();
        assert_eq!(pass_only.username(), "");
        assert_eq!(pass_only.password(), Some("pass"));
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(pass_only).unwrap_err(),
            HttpUrlError::HasUserinfo,
        );
    }

    #[test]
    fn refine_accepts_empty_userinfo_dropped_by_parser() {
        let parsed = Url::parse("https://@example.com/path").unwrap();
        let url = Refined::<Url, HttpUrl>::try_new(parsed).unwrap();
        assert_eq!(url.as_inner().as_str(), "https://example.com/path");
        assert_eq!(url.as_inner().username(), "");
        assert_eq!(url.as_inner().password(), None);
    }

    #[test]
    fn refine_rejects_fragment() {
        let parsed = Url::parse("https://example.com/path#section").unwrap();
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(parsed).unwrap_err(),
            HttpUrlError::HasFragment,
        );

        let empty_frag = Url::parse("https://example.com/path#").unwrap();
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(empty_frag).unwrap_err(),
            HttpUrlError::HasFragment,
        );
    }

    #[test]
    fn refine_error_precedence_is_deterministic() {
        // Cap > MissingHost > UnsupportedScheme > HasUserinfo > HasFragment
        let over_and_bad = Url::parse(&alloc::format!(
            "ftp://user:pass@example.com/{}#frag",
            "a".repeat(HTTP_URL_MAX_LEN),
        ))
        .unwrap();
        let expected_len = over_and_bad.as_str().len();
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(over_and_bad).unwrap_err(),
            HttpUrlError::TooLong {
                actual: expected_len,
                max: HTTP_URL_MAX_LEN,
            },
        );

        let scheme_and_userinfo_and_frag =
            Url::parse("ftp://user:pass@example.com/path#frag").unwrap();
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(scheme_and_userinfo_and_frag).unwrap_err(),
            HttpUrlError::UnsupportedScheme,
        );

        let userinfo_and_frag = Url::parse("https://user@example.com/path#frag").unwrap();
        assert_eq!(
            Refined::<Url, HttpUrl>::try_new(userinfo_and_frag).unwrap_err(),
            HttpUrlError::HasUserinfo,
        );
    }

    #[test]
    fn accepts_and_clone_and_admitted_set_work() {
        let ok = Url::parse("https://example.com/path").unwrap();
        let bad = Url::parse("https://example.com/path#fragment").unwrap();
        assert!(HttpUrl::accepts(ok.clone()));
        assert!(!HttpUrl::accepts(bad));

        let refined = Refined::<Url, HttpUrl>::try_new(ok).unwrap();
        let cloned = refined.clone();
        assert_eq!(refined, cloned);
        assert_eq!(refined.to_string(), "https://example.com/path");

        // Deliberately no SchemaRule: `admitted_set!` falls back cleanly.
        assert_eq!(admitted_set!(Url, HttpUrl), "opaque (hand-written refine)");
    }

    #[test]
    fn pure_filter_composes_in_and_pipeline() {
        struct HttpsOnly;
        impl Check<Url> for HttpsOnly {
            type Error = HttpUrlError;

            fn check(v: &Url) -> Result<(), HttpUrlError> {
                if v.scheme() == "https" {
                    Ok(())
                } else {
                    Err(HttpUrlError::UnsupportedScheme)
                }
            }
        }

        type SecureUrl = And<HttpUrl, Filter<HttpsOnly>>;

        let https = Url::parse("https://example.com/ok").unwrap();
        let refined = Refined::<Url, SecureUrl>::try_new(https).unwrap();
        assert_eq!(refined.as_inner().scheme(), "https");

        let http = Url::parse("http://example.com/insecure").unwrap();
        assert_eq!(
            Refined::<Url, SecureUrl>::try_new(http).unwrap_err(),
            HttpUrlError::UnsupportedScheme,
        );
    }

    #[test]
    fn display_messages_are_stable() {
        assert_eq!(HttpUrlError::Empty.to_string(), "url is empty");
        assert_eq!(
            HttpUrlError::TooLong { actual: 10, max: 8 }.to_string(),
            "url byte length 10 exceeds maximum 8",
        );
        assert_eq!(
            HttpUrlError::Parse(ParseError::RelativeUrlWithoutBase).to_string(),
            "url parse error: relative URL without a base",
        );
        assert_eq!(
            HttpUrlError::UnsupportedScheme.to_string(),
            "url scheme must be http or https",
        );
        assert_eq!(
            HttpUrlError::MissingHost.to_string(),
            "url must include a host",
        );
        assert_eq!(
            HttpUrlError::HasUserinfo.to_string(),
            "url must not include userinfo",
        );
        assert_eq!(
            HttpUrlError::HasFragment.to_string(),
            "url must not include a fragment",
        );
    }

    #[cfg(feature = "url-serde")]
    #[test]
    fn serde_round_trips_and_enforces_caps_and_expecting() {
        let json = r#""https://example.com/hook?ok=1""#;
        let url: Refined<Url, HttpUrl> = serde_json::from_str(json).unwrap();
        assert_eq!(serde_json::to_string(&url).unwrap(), json);

        let expanding = alloc::format!(r#""https://example.com/?q={}""#, "<".repeat(700));
        let expanded_err = serde_json::from_str::<Refined<Url, HttpUrl>>(&expanding).unwrap_err();
        assert!(expanded_err.to_string().contains("exceeds maximum 2048"));

        let wrong_type = serde_json::from_str::<Refined<Url, HttpUrl>>("42").unwrap_err();
        let msg = wrong_type.to_string();
        assert!(msg.contains("invalid type"), "unexpected error: {msg}");
        assert!(
            msg.contains("HTTP or HTTPS URL"),
            "visitor expecting text missing: {msg}",
        );

        // `deserialize_refined_with_err` enforces the pre-parse 2048-byte cap
        // and maps `HttpUrlError` through the caller's mapper.
        let map_err = |err| alloc::format!("mapped:{err}");
        let oversized = alloc::format!(r#""https://example.com/{}""#, "a".repeat(2_048));
        let mut de = serde_json::Deserializer::from_str(&oversized);
        let mapped_err =
            <HttpUrl as crate::boundary::serde::DeserializeRule<'_, Url>>::deserialize_refined_with_err(
                &mut de,
                map_err,
            )
            .unwrap_err();
        assert!(
            mapped_err
                .to_string()
                .contains("mapped:url byte length 2068 exceeds maximum 2048"),
            "unexpected mapped error: {mapped_err}",
        );

        let mut ok_de = serde_json::Deserializer::from_str(json);
        let ok_mapped =
            <HttpUrl as crate::boundary::serde::DeserializeRule<'_, Url>>::deserialize_refined_with_err(
                &mut ok_de,
                map_err,
            )
            .unwrap();
        assert_eq!(
            ok_mapped.as_inner().as_str(),
            "https://example.com/hook?ok=1"
        );
    }

    #[cfg(feature = "url-serde")]
    mod combinator_cap_helpers {
        use super::{Check, HttpUrl, HttpUrlError, Model, Url};
        use crate::kernel::laws::{Rejected, VerifiedErrorMapper};
        use core::fmt::{self, Display, Formatter};

        pub(super) struct HttpsOnly;
        impl Check<Url> for HttpsOnly {
            type Error = HttpUrlError;

            fn check(v: &Url) -> Result<(), HttpUrlError> {
                if v.scheme() == "https" {
                    Ok(())
                } else {
                    Err(HttpUrlError::UnsupportedScheme)
                }
            }
        }

        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(super) struct DomainUrlErr;
        impl Model for DomainUrlErr {
            type M = Self;
        }
        impl Display for DomainUrlErr {
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                f.write_str("domain url rejected")
            }
        }

        pub(super) struct DomainUrlMapper;
        impl VerifiedErrorMapper<Url, HttpUrl> for DomainUrlMapper {
            type Error = DomainUrlErr;

            fn map_error(rejected: Rejected<Url, HttpUrl>) -> DomainUrlErr {
                let _err = rejected.into_err();
                DomainUrlErr
            }
        }
    }

    #[cfg(feature = "url-serde")]
    #[test]
    fn repro_av2_m1_http_url_combinators_enforce_pre_parse_byte_cap() {
        use crate::boundary::serde::{DeserializeRule, StreamingCap};
        use crate::composition::{All, AllLift, AndLift, Any, IdLift, LiftErr, MapErr, Or};
        use combinator_cap_helpers::{DomainUrlMapper, HttpsOnly};

        type MappedUrl = Refined<Url, MapErr<HttpUrl, DomainUrlMapper>>;
        type LiftedUrl = Refined<Url, LiftErr<HttpUrl, IdLift, HttpUrlError>>;
        type LeadingAndUrl = Refined<Url, And<HttpUrl, Filter<HttpsOnly>>>;
        type TrailingAndUrl = Refined<Url, And<Filter<HttpsOnly>, HttpUrl>>;
        type TrailingAndLiftUrl =
            Refined<Url, AndLift<Filter<HttpsOnly>, IdLift, HttpUrl, IdLift, HttpUrlError>>;
        type TrailingAllUrl = Refined<Url, All<(Filter<HttpsOnly>, HttpUrl)>>;
        type TrailingAllLiftUrl =
            Refined<Url, AllLift<((Filter<HttpsOnly>, IdLift), (HttpUrl, IdLift)), HttpUrlError>>;
        type OrUrl = Refined<Url, Or<HttpUrl, HttpUrl>>;
        type AnyUrl = Refined<Url, Any<(HttpUrl, HttpUrl)>>;

        const {
            assert!(<HttpUrl as DeserializeRule<'_, Url>>::HAS_STREAMING_CAP);
            assert!(<HttpUrl as DeserializeRule<'_, Url>>::PRESERVES_STREAMING_BOUND);
            assert!(matches!(
                <HttpUrl as DeserializeRule<'_, Url>>::STREAMING_CAP,
                Some(StreamingCap::StrBytes(HTTP_URL_MAX_LEN))
            ));
            assert!(
                <MapErr<HttpUrl, DomainUrlMapper> as DeserializeRule<'_, Url>>::HAS_STREAMING_CAP
            );
            assert!(
                <And<Filter<HttpsOnly>, HttpUrl> as DeserializeRule<'_, Url>>::HAS_STREAMING_CAP
            );
            assert!(<Or<HttpUrl, HttpUrl> as DeserializeRule<'_, Url>>::HAS_STREAMING_CAP);
        }

        // Malformed >2048-byte string: `Url::deserialize` would fail with
        // `relative URL without a base`, whereas `HttpUrlLenGuard` aborts
        // pre-parse with `exceeds maximum 2048`.
        let huge_malformed = alloc::format!(r#""not-a-url-{}""#, "a".repeat(100_000));
        let expected_needle = "url byte length 100010 exceeds maximum 2048";

        for (name, msg) in [
            (
                "MapErr",
                serde_json::from_str::<MappedUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "LiftErr",
                serde_json::from_str::<LiftedUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "LeadingAnd",
                serde_json::from_str::<LeadingAndUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "TrailingAnd",
                serde_json::from_str::<TrailingAndUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "TrailingAndLift",
                serde_json::from_str::<TrailingAndLiftUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "TrailingAll",
                serde_json::from_str::<TrailingAllUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "TrailingAllLift",
                serde_json::from_str::<TrailingAllLiftUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "Or",
                serde_json::from_str::<OrUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
            (
                "Any",
                serde_json::from_str::<AnyUrl>(&huge_malformed)
                    .unwrap_err()
                    .to_string(),
            ),
        ] {
            assert!(
                msg.contains(expected_needle),
                "{name}: expected pre-parse cap error {expected_needle:?}, got {msg:?}",
            );
        }
    }

    #[cfg(feature = "url-serde")]
    #[test]
    fn http_url_combinators_preserve_valid_and_mapped_short_paths() {
        use crate::composition::{MapErr, Or};
        use combinator_cap_helpers::{DomainUrlMapper, HttpsOnly};

        type MappedUrl = Refined<Url, MapErr<HttpUrl, DomainUrlMapper>>;
        type TrailingAndUrl = Refined<Url, And<Filter<HttpsOnly>, HttpUrl>>;
        type OrUrl = Refined<Url, Or<HttpUrl, HttpUrl>>;

        // Exact 2048-byte URL succeeds through combinators; 2049-byte malformed aborts pre-parse.
        let prefix = "https://example.com/";
        let exact_cap = alloc::format!(
            r#""{prefix}{}""#,
            "a".repeat(HTTP_URL_MAX_LEN - prefix.len())
        );
        let ok_mapped: MappedUrl = serde_json::from_str(&exact_cap).unwrap();
        assert_eq!(ok_mapped.as_inner().as_str().len(), HTTP_URL_MAX_LEN);
        let ok_trailing: TrailingAndUrl = serde_json::from_str(&exact_cap).unwrap();
        assert_eq!(ok_trailing.as_inner().as_str().len(), HTTP_URL_MAX_LEN);

        let over_by_one = alloc::format!(r#""not-a-url-{}""#, "a".repeat(HTTP_URL_MAX_LEN - 9));
        let over_one_err = serde_json::from_str::<MappedUrl>(&over_by_one).unwrap_err();
        assert!(
            over_one_err
                .to_string()
                .contains("url byte length 2049 exceeds maximum 2048"),
            "unexpected error: {over_one_err}",
        );

        // `MapErr<HttpUrl, DomainUrlMapper>` preserves domain error mapping on `<= 2048`-byte
        // invalid URLs (policy violation and canonical expansion over cap).
        for short_invalid in [
            r#""ftp://example.com/file""#.to_string(),
            r#""https://user@example.com/""#.to_string(),
            alloc::format!(r#""https://example.com/?q={}""#, "<".repeat(700)),
        ] {
            let err = serde_json::from_str::<MappedUrl>(&short_invalid).unwrap_err();
            assert!(
                err.to_string().contains("domain url rejected"),
                "expected mapped domain error for {short_invalid}, got {err}",
            );
        }

        // Short empty / malformed strings and wrong JSON types hit `HttpUrlCappedRawVisitor`
        // expecting/parse paths cleanly without panicking.
        let empty_err = serde_json::from_str::<MappedUrl>(r#""""#).unwrap_err();
        assert!(
            empty_err
                .to_string()
                .contains("relative URL without a base"),
            "unexpected empty err: {empty_err}",
        );
        let short_bad = serde_json::from_str::<TrailingAndUrl>(r#""not a url""#).unwrap_err();
        assert!(
            short_bad
                .to_string()
                .contains("relative URL without a base"),
            "unexpected short bad err: {short_bad}",
        );
        let wrong_type = serde_json::from_str::<MappedUrl>("42").unwrap_err();
        assert!(
            wrong_type.to_string().contains("a URL string"),
            "unexpected wrong type err: {wrong_type}",
        );

        // Direct `deserialize_capped_raw` forwards `map_err` on pre-parse overflow.
        let mut de = serde_json::Deserializer::from_str(&over_by_one);
        let capped_err =
            <HttpUrl as crate::boundary::serde::DeserializeRule<'_, Url>>::deserialize_capped_raw(
                &mut de,
                |err| alloc::format!("capped:{err}"),
            )
            .unwrap_err();
        assert!(
            capped_err
                .to_string()
                .contains("capped:url byte length 2049 exceeds maximum 2048"),
            "unexpected capped err: {capped_err}",
        );

        // Trailing `And<Filter<HttpsOnly>, HttpUrl>` preserves declared pipeline order on `<= 2048` bytes.
        let http_err =
            serde_json::from_str::<TrailingAndUrl>(r#""http://example.com/ok""#).unwrap_err();
        assert!(
            http_err
                .to_string()
                .contains("url scheme must be http or https"),
            "unexpected http err: {http_err}",
        );

        // Disjunction `Or` over `HttpUrl` branches still accepts valid URLs and rejects invalid ones.
        let or_ok: OrUrl = serde_json::from_str(r#""http://example.com/ok""#).unwrap();
        assert_eq!(or_ok.as_inner().as_str(), "http://example.com/ok");
        let or_bad = serde_json::from_str::<OrUrl>(r#""ftp://example.com/""#).unwrap_err();
        assert!(
            or_bad.to_string().contains("none of the branches accepted"),
            "unexpected or bad err: {or_bad}",
        );
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn arbitrary_strategy_covers_both_schemes_hosts_and_paths() {
        use crate::boundary::proptest::ArbitraryRule as _;
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        let strat = HttpUrl::arbitrary_strategy();
        let mut runner = TestRunner::default();
        let mut saw_http = false;
        let mut saw_https = false;
        let mut saw_non_root_path = false;
        for _ in 0..64 {
            let tree = strat.new_tree(&mut runner).unwrap();
            let url = tree.current();
            let refined = Refined::<Url, HttpUrl>::try_new(url).unwrap();
            let inner = refined.as_inner();
            saw_http |= inner.scheme() == "http";
            saw_https |= inner.scheme() == "https";
            assert!(
                inner
                    .host_str()
                    .is_some_and(|h| h.rsplit('.').next() == Some("test")),
                "generated host must end with .test: {inner}",
            );
            if inner.path().len() > 1 {
                saw_non_root_path = true;
            }
        }
        assert!(saw_http, "strategy must generate http URLs");
        assert!(saw_https, "strategy must generate https URLs");
        assert!(saw_non_root_path, "strategy must generate non-root paths");
    }

    // Exercise Model/StableModel bounds on Url and HttpUrlError explicitly.
    const fn assert_models<T: Model + StableModel>() {}
    #[test]
    fn url_and_error_implement_stable_model() {
        assert_models::<Url>();
        assert_models::<HttpUrlError>();
    }
}
