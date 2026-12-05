//! End-to-end integration tests for `vs::define_pattern!` and `Pattern<P>`
//! through the `vs` facade crate (`L4-06`, `ARC-L3-03`, `ARC-L4-02`,
//! `ARC-MIG-01`).
//!
//! These tests run from the `vs` facade crate so `define_pattern!`'s
//! `proc-macro-crate` path resolution picks `::vs` (`::vs::RegexPattern` and
//! `::vs::Pattern`). Requires the `regex` feature.

#![cfg(feature = "regex")]
#![expect(
    clippy::needless_raw_strings,
    reason = "regex patterns stay raw strings so adding a backslash escape never silently changes meaning"
)]

use std::borrow::Cow;

use vs::transform::{AsciiLowercase, AsciiUppercase};
use vs::{
    And, Or, Pattern, PatternError, Refined, RegexPattern, Rule as _, SchemaRule, SchemaView, Trim,
    admitted_set, define_pattern, refinement,
};

define_pattern!(
    /// Uppercase initial followed by optional dash-separated alphabetic runs.
    pub Name = r"^(?:[A-Z])(?:-?[A-Za-z]+)*$"
);
define_pattern!(Digits = r"[0-9]+";);
define_pattern!(pub(crate) Scheme = r"http|https");
define_pattern!(Multiline = r"(?m)^abc$");
define_pattern!(ExtendedCommentOk = "(?x)x #tail\n");
define_pattern!(
    /// Lowercase ASCII slug pattern.
    pub LowerSlug = r"[a-z0-9-]+"
);
define_pattern!(UpperCode = r"[A-Z0-9]+");
define_pattern!(
    /// Lowercase ASCII word anchored explicitly with `\A...\z`.
    pub Exact = r"\A[a-z]+\z"
);
define_pattern!(EscapedDollar = r"[0-9]+\$");
define_pattern!(EscapedZ = r"foo\\z");
define_pattern!(EscapedBackslashZAnchor = r"foo\\\z");
define_pattern!(
    #[cfg(any())]
    DisabledPattern = r"[a-z]+"
);
define_pattern!(
    #[cfg(test)]
    TestOnlyPattern = r"\A[a-z]+\z"
);
define_pattern!(
    /// Disabled cfg variant proving marker and impl share `#[cfg(...)]`.
    #[cfg(any())]
    pub PlatformCode = r"[0-9]+"
);
define_pattern!(
    /// Active cfg variant proving marker and impl share `#[cfg(...)]`.
    #[cfg(all())]
    pub PlatformCode = r"\A[a-z]+\z"
);
define_pattern!(UninhabitedWordBoundary = r"\b\B");
define_pattern!(UninhabitedEmptyClass = r"[^\s\S]");

refinement! {
    /// Named domain type backed by a `define_pattern!` rule.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub DomainSlug: String, LowerSlug;
    impl Display;
}

struct MalformedUnclosed;
impl RegexPattern for MalformedUnclosed {
    const PATTERN: &'static str = r"[unclosed";
}

struct MalformedGroupBreakout;
impl RegexPattern for MalformedGroupBreakout {
    const PATTERN: &'static str = r"a)(?:b";
}

struct MalformedTrailingComment;
impl RegexPattern for MalformedTrailingComment {
    const PATTERN: &'static str = r"(?x)x #tail";
}

struct MalformedSizeOverflow;
impl RegexPattern for MalformedSizeOverflow {
    const PATTERN: &'static str = r"a{1000}{1000}{1000}";
}

#[test]
fn define_pattern_admits_and_rejects_across_all_str_carriers() {
    let owned: Refined<String, Name> =
        Refined::try_new(String::from("A-Bc-De")).expect("owned match");
    assert_eq!(owned.as_inner(), "A-Bc-De");

    let borrowed: Refined<&str, Name> = Refined::try_new("A-Bc-De").expect("borrowed match");
    assert_eq!(*borrowed.as_inner(), "A-Bc-De");

    let boxed: Refined<Box<str>, Name> =
        Refined::try_new(Box::<str>::from("A-Bc-De")).expect("boxed match");
    assert_eq!(boxed.as_inner().as_ref(), "A-Bc-De");

    let cow: Refined<Cow<'_, str>, Name> =
        Refined::try_new(Cow::Borrowed("A-Bc-De")).expect("cow match");
    assert_eq!(cow.as_inner().as_ref(), "A-Bc-De");

    assert_eq!(
        Refined::<String, Name>::try_new(String::from("abc")),
        Err(PatternError::NoMatch),
    );
}

#[test]
fn whole_string_anchoring_alternation_multiline_and_extended_positive_control() {
    assert!(Digits::accepts("12345"));
    assert_eq!(
        Refined::<&str, Digits>::try_new("12x"),
        Err(PatternError::NoMatch),
    );
    assert_eq!(
        Refined::<&str, Digits>::try_new("x12"),
        Err(PatternError::NoMatch),
    );

    // Alternation order independence (`a|ab` admits both `"a"` and `"ab"`).
    assert!(Scheme::accepts("http"));
    assert!(Scheme::accepts("https"));
    assert!(!Scheme::accepts("http!"));
    assert!(!Scheme::accepts("!https"));

    // `(?m)` cannot smuggle trailing lines past `\A...\z`.
    assert!(Multiline::accepts("abc"));
    assert_eq!(
        Refined::<&str, Multiline>::try_new("abc\nevil"),
        Err(PatternError::NoMatch),
    );

    // Positive control for newline-terminated `(?x)x #tail\n`.
    assert!(ExtendedCommentOk::accepts("x"));
    assert_eq!(
        Refined::<&str, ExtendedCommentOk>::try_new("xx"),
        Err(PatternError::NoMatch),
    );

    // Explicit `\A...\z` anchoring, escaped `\\z` vs `\\\z`, and forwarded `#[cfg(...)]`.
    assert!(Exact::accepts("abc"));
    assert!(!Exact::accepts("ABC"));
    assert!(EscapedZ::accepts(r"foo\z"));
    assert!(!EscapedZ::accepts(r"foo\"));
    assert!(EscapedBackslashZAnchor::accepts(r"foo\"));
    assert!(!EscapedBackslashZAnchor::accepts(r"foo\z"));
    assert!(TestOnlyPattern::accepts("hello"));
    assert!(!TestOnlyPattern::accepts("123"));
    assert!(PlatformCode::accepts("alpha"));
    assert!(!PlatformCode::accepts("123"));
}

#[test]
fn malformed_handwritten_regex_pattern_returns_invalid_pattern_without_panicking() {
    for _ in 0..2 {
        assert_eq!(
            Refined::<&str, Pattern<MalformedUnclosed>>::try_new("abc"),
            Err(PatternError::InvalidPattern),
        );
        assert_eq!(
            Refined::<&str, Pattern<MalformedGroupBreakout>>::try_new("ab"),
            Err(PatternError::InvalidPattern),
        );
        assert_eq!(
            Refined::<&str, Pattern<MalformedTrailingComment>>::try_new("x"),
            Err(PatternError::InvalidPattern),
        );
        assert_eq!(
            Refined::<&str, Pattern<MalformedSizeOverflow>>::try_new("a"),
            Err(PatternError::InvalidPattern),
        );
    }
}

#[test]
fn schema_composition_transformers_and_refinement_integration() {
    assert_eq!(
        <Name as SchemaRule<String>>::schema().view(),
        SchemaView::Regex(r"^(?:[A-Z])(?:-?[A-Za-z]+)*$"),
    );
    assert_eq!(
        admitted_set!(String, Digits),
        "whole string matches /[0-9]+/",
    );

    let trimmed = Refined::<String, Trim<Digits>>::try_new(String::from("  99 "))
        .expect("trim before pattern");
    assert_eq!(trimmed.as_inner(), "99");

    let lowered = Refined::<String, AsciiLowercase<LowerSlug>>::try_new(String::from("My-Slug"))
        .expect("lowercase before pattern");
    assert_eq!(lowered.as_inner(), "my-slug");

    let uppered = Refined::<String, AsciiUppercase<UpperCode>>::try_new(String::from("ab12"))
        .expect("uppercase before pattern");
    assert_eq!(uppered.as_inner(), "AB12");

    let conj = Refined::<&str, And<LowerSlug, Scheme>>::try_new("https").expect("conjunction");
    assert_eq!(*conj.as_inner(), "https");

    let disj = Refined::<&str, Or<Digits, Scheme>>::try_new("42").expect("disjunction");
    assert_eq!(*disj.as_inner(), "42");

    let slug = DomainSlug::try_new(String::from("vs-core-1")).expect("refinement! domain slug");
    assert_eq!(slug.to_string(), "vs-core-1");
    assert_eq!(
        DomainSlug::try_new(String::from("BAD")),
        Err(PatternError::NoMatch),
    );
}

#[cfg(feature = "serde")]
#[test]
fn serde_round_trips_gates_and_handles_malformed_handwritten_patterns() {
    let ok: Refined<String, Name> =
        serde_json::from_str(r#""A-Bc-De""#).expect("valid pattern deserializes");
    assert_eq!(
        serde_json::to_string(&ok).expect("serialize"),
        r#""A-Bc-De""#
    );

    let borrowed: Refined<&str, Digits> =
        serde_json::from_str(r#""12345""#).expect("borrowed zero-copy deserialize");
    assert_eq!(*borrowed.as_inner(), "12345");

    let slug: DomainSlug = serde_json::from_str(r#""ok-slug""#).expect("domain slug deserialize");
    assert_eq!(
        serde_json::to_string(&slug).expect("serialize"),
        r#""ok-slug""#
    );

    let reject =
        serde_json::from_str::<Refined<String, Name>>(r#""abc""#).expect_err("reject non-match");
    assert!(
        reject
            .to_string()
            .contains("input does not match the required pattern"),
    );

    let invalid =
        serde_json::from_str::<Refined<String, Pattern<MalformedTrailingComment>>>(r#""x""#)
            .expect_err("reject malformed handwritten pattern without panic");
    assert!(
        invalid
            .to_string()
            .contains("pattern is not a valid anchored regular expression"),
    );
}

#[cfg(feature = "proptest")]
#[test]
#[should_panic(expected = "pattern must be inhabited and generatable")]
fn proptest_uninhabited_word_boundary_fails_loudly() {
    let _strat = <UninhabitedWordBoundary as vs::ArbitraryRule<String>>::arbitrary_strategy();
}

#[cfg(feature = "proptest")]
#[test]
#[should_panic(expected = "options.is_empty")]
fn proptest_uninhabited_empty_class_fails_loudly() {
    let _strat = <UninhabitedEmptyClass as vs::ArbitraryRule<String>>::arbitrary_strategy();
}

#[cfg(feature = "proptest")]
#[test]
#[should_panic(expected = "Pattern::arbitrary_strategy requires a valid anchored regex")]
fn proptest_malformed_handwritten_pattern_fails_loudly() {
    let _strat =
        <Pattern<MalformedTrailingComment> as vs::ArbitraryRule<String>>::arbitrary_strategy();
}

#[cfg(feature = "proptest")]
proptest::proptest! {
    #[test]
    fn proptest_generates_admissible_values_through_facade(
        name in proptest::arbitrary::any::<Refined<String, Name>>(),
        slug in proptest::arbitrary::any::<DomainSlug>(),
        dollar in proptest::arbitrary::any::<Refined<String, EscapedDollar>>(),
        exact in <Exact as vs::ArbitraryRule<String>>::arbitrary_strategy(),
        escaped_z in proptest::arbitrary::any::<Refined<String, EscapedZ>>(),
        escaped_bs_z in proptest::arbitrary::any::<Refined<String, EscapedBackslashZAnchor>>(),
        test_only in proptest::arbitrary::any::<Refined<String, TestOnlyPattern>>(),
        conj in proptest::arbitrary::any::<Refined<String, And<Scheme, LowerSlug>>>(),
    ) {
        proptest::prop_assert!(Name::accepts(name.as_inner().as_str()));
        proptest::prop_assert!(LowerSlug::accepts(slug.as_inner().as_str()));
        proptest::prop_assert!(dollar.as_inner().ends_with('$'));
        proptest::prop_assert!(EscapedDollar::accepts(dollar.as_inner().as_str()));
        proptest::prop_assert!(Exact::accepts(exact.as_str()));
        proptest::prop_assert_eq!(escaped_z.as_inner(), r"foo\z");
        proptest::prop_assert_eq!(escaped_bs_z.as_inner(), r"foo\");
        proptest::prop_assert!(TestOnlyPattern::accepts(test_only.as_inner().as_str()));
        proptest::prop_assert!(
            conj.as_inner() == "http" || conj.as_inner() == "https",
        );
    }
}
