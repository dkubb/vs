//! Regular-expression pattern primitive rule.
//!
//! `Pattern<RE>` carries its regular expression in the type as a
//! `&'static str` const generic. It is the escape hatch for positional
//! grammars that the composable character-class rules (`EachChar`,
//! `FirstChar`, `CharEither`, ...) cannot express ergonomically — for
//! example "an uppercase initial followed by dash-separated alphabetic
//! runs".
//!
//! `Pattern` is **always a whole-string match**: a candidate is
//! admissible only when the regex matches the entire input, even if the
//! pattern was written without `^`/`$` anchors. The rule compiles
//! `\A(?:RE)\z` — the pattern wrapped in a non-capturing group between
//! absolute anchors — so admissibility is membership in the anchored
//! language itself. `\A`/`\z` are unaffected by an embedded `(?m)`
//! flag, and the group makes the anchors bind an entire alternation
//! (`a|ab` admits `"ab"`; a leftmost-first search plus span check would
//! commit to the `a` branch and wrongly reject it).
//!
//! This rule needs `std` (for the regex crate and the keyed compile
//! cache) and the nightly `adt_const_params` / `unsized_const_params`
//! features that let a `&'static str` be a const generic. It is gated
//! behind the `regex` cargo feature; the default kernel stays
//! `#![no_std]` and pulls in neither `std` nor the regex dependency.
//!
//! ## Malformed patterns
//!
//! A bare `Pattern<RE>` with a malformed `RE` **panics on first
//! construction** (when its regex is first compiled). The
//! [`pattern!`](crate::pattern) macro turns that runtime panic into a
//! compile error: prefer `pattern!(r"...")` over writing
//! `Pattern<"...">` by hand.

use std::boxed::Box;
use std::collections::HashMap;
use std::string::String;
use std::sync::{Mutex, OnceLock};

use regex::Regex;

#[cfg(feature = "proptest")]
use crate::rule::ArbitraryRule;
use crate::rule::Rule;
use crate::schema::{Schema, SchemaRule};

/// A whole-string regular-expression rule whose pattern is carried in
/// the type as a `&'static str` const generic.
///
/// `Pattern<RE>` admits a `String` only when the regex `RE` matches the
/// **entire** input. See the [module docs](self) for the whole-string
/// semantics and the malformed-pattern panic behaviour.
///
/// # Examples
///
/// ```
/// use whittle_core::Refined;
/// use whittle_core::primitive::{Pattern, PatternError};
///
/// // An uppercase initial followed by dash-separated alphabetic runs.
/// type Name = Pattern<r"^(?:[A-Z])(?:-?[A-Za-z]+)*$">;
///
/// // Admit: matches the whole string.
/// let ok: Refined<String, Name> = Refined::try_new("A-Bc-De".to_string()).unwrap();
/// assert_eq!(ok.as_inner(), "A-Bc-De");
///
/// // Reject: does not match.
/// let err = Refined::<String, Name>::try_new("abc".to_string()).unwrap_err();
/// assert_eq!(err, PatternError::NoMatch);
/// ```
pub struct Pattern<const RE: &'static str>;

/// Error produced when a `String` does not match its `Pattern<RE>`.
///
/// The error is deliberately opaque: it carries neither the pattern nor
/// the offending input, because the pattern is already encoded in the
/// rule type and reproducing arbitrary user input in an error payload
/// is a footgun. This is one cost of reaching for `Pattern` over the
/// structured character-class rules, whose errors pinpoint the failing
/// character.
#[derive(Debug, PartialEq, Eq)]
pub enum PatternError {
    /// The input did not match the pattern over its whole span.
    NoMatch,
}

impl core::fmt::Display for PatternError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::NoMatch => f.write_str("input does not match the required pattern"),
        }
    }
}

impl core::error::Error for PatternError {}

/// Per-process cache of compiled regexes, keyed by the pattern string.
///
/// Each distinct `RE` const generic is its own monomorphization of
/// `Pattern<RE>`, but Rust offers no per-monomorphization `static`, so a
/// single keyed global serves every instantiation. The key is the
/// `&'static str` pattern itself; the value is the **anchored** compiled
/// form `\A(?:RE)\z` as a `&'static Regex` leaked from a `Box` so the
/// borrow outlives the lock guard.
type Cache = OnceLock<Mutex<HashMap<&'static str, &'static Regex>>>;
static CACHE: Cache = OnceLock::new();

/// Return the compiled whole-string `Regex` for `re` — the anchored
/// form `\A(?:re)\z` — compiling and caching it on first use.
///
/// Wrapping a valid pattern in `\A(?:...)\z` always yields a valid
/// pattern, so the [`pattern!`](crate::pattern) macro's compile-time
/// validation of the raw `RE` covers the anchored form too.
///
/// # Panics
///
/// Panics if `re` is not a valid regular expression. A bare
/// `Pattern<RE>` therefore panics the first time it is constructed with
/// a malformed `RE`; the [`pattern!`](crate::pattern) macro validates
/// the pattern at compile time so this path is unreachable through the
/// macro front door.
fn compiled(re: &'static str) -> &'static Regex {
    let mut map = CACHE
        .get_or_init(|| Mutex::new(HashMap::new()))
        .lock()
        .expect("pattern cache mutex poisoned by an earlier panic");
    if let Some(found) = map.get(re) {
        return found;
    }
    let anchored = std::format!(r"\A(?:{re})\z");
    let compiled: &'static Regex = Box::leak(Box::new(
        Regex::new(&anchored)
            .expect("malformed regex in `Pattern<RE>`; use `pattern!` to validate it"),
    ));
    map.insert(re, compiled);
    compiled
}

impl<const RE: &'static str> Rule<String> for Pattern<RE> {
    type Error = PatternError;

    #[inline]
    fn refine(raw: String) -> Result<String, Self::Error> {
        // Whole-string semantics: the cached regex is the anchored form
        // `\A(?:RE)\z`, so a match IS a full-span match. Anchoring the
        // compiled pattern (rather than span-checking a leftmost-first
        // `find`) keeps admissibility equal to membership in the
        // anchored language: `a|ab` admits `"ab"` even though the
        // leftmost-first match would commit to the `a` branch.
        if compiled(RE).is_match(&raw) {
            Ok(raw)
        } else {
            Err(PatternError::NoMatch)
        }
    }
}

// ─── `PureFilter` impl. ───────────────────────────────────────────
//
// SOUNDNESS: `refine` is a whole-string match test returning the
// input itself on acceptance — no canonicalisation.

impl<const RE: &'static str> crate::rule::PureFilter for Pattern<RE> {}

// ─── `SchemaRule` impl. ───────────────────────────────────────────

impl<const RE: &'static str> SchemaRule<String> for Pattern<RE> {
    /// The pattern IS the fragment: the schema carries `RE` itself
    /// ([`SchemaView::Regex`](crate::schema::SchemaView::Regex)), and
    /// the node's whole-string denotation
    /// is exactly `refine`'s anchored language `\A(?:RE)\z` — no
    /// anchoring is lost in the schema. Membership of a `Regex` node is
    /// undecidable inside the kernel (deciding it needs the regex
    /// engine), so the string boundary fold yields no candidates for
    /// it — `refine` stays the only decision procedure, and the
    /// schema's value is the constructive fragment for shipped
    /// descriptions and future `string_regex`-style generation.
    #[inline]
    fn schema() -> Schema {
        Schema::regex(RE)
    }
}

// ─── Serde `DeserializeRule` impl: default parse-then-refine. ─────

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const RE: &'static str] DeserializeRule<String> for Pattern<RE>
}

// ─── `ArbitraryRule` impl. ────────────────────────────────────────

/// Strip the outermost `^`/`$` anchors from `re`, if present.
///
/// A leading `^` is always a real anchor (an escaped literal caret
/// starts with `\`, so `strip_prefix` never fires on it). A trailing
/// `$` is a real anchor only when preceded by an even run of
/// backslashes; `[0-9]+\$` ends in the escaped *literal* dollar, and
/// stripping it would leave the dangling-backslash pattern `[0-9]+\`,
/// which is not a regex at all.
#[cfg(feature = "proptest")]
fn strip_outer_anchors(re: &str) -> &str {
    let re = re.strip_prefix('^').unwrap_or(re);
    match re.strip_suffix('$') {
        Some(stripped)
            if stripped
                .chars()
                .rev()
                .take_while(|&c| c == '\\')
                .count()
                .is_multiple_of(2) =>
        {
            stripped
        }
        _ => re,
    }
}

#[cfg(feature = "proptest")]
impl<const RE: &'static str> ArbitraryRule<String> for Pattern<RE> {
    type Strategy = proptest::strategy::BoxedStrategy<String>;

    /// # Panics
    ///
    /// Panics when `RE` still contains anchors *inside* the pattern
    /// after the outer pair is stripped (for example `^a$|^b$`):
    /// proptest's `string_regex` cannot generate from zero-width
    /// anchors. Rewrite the pattern with a single outer anchor pair
    /// over an alternation group (`^(?:a|b)$`) — the admitted language
    /// is identical and the strategy exists.
    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        // proptest's `string_regex` rejects zero-width anchors
        // (`^`/`$`) with "anchors/boundaries not supported for string
        // generation". Strip the outermost anchor pair before handing
        // the pattern to the generator: `refine` decides the anchored
        // language `\A(?:RE)\z`, so the generated language is exactly
        // the admitted one and the generated values still satisfy
        // `Pattern::<RE>::refine`. (The blanket `Arbitrary` impl's
        // `expect` would panic if any generated value drifted out of
        // the admissible set.)
        proptest::string::string_regex(strip_outer_anchors(RE))
            .expect(
                "pattern must be generatable once its outer anchors are stripped; \
                 rewrite interior anchors as one outer pair over a group, e.g. `^(?:a|b)$`",
            )
            .boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
#[expect(
    clippy::needless_raw_strings,
    reason = "regex patterns stay raw strings so a later edit adding a backslash escape \
              does not silently change their meaning"
)]
mod tests {
    use std::string::{String, ToString as _};

    use super::{Pattern, PatternError};
    use crate::rule::Refined;

    /// The user's worked example: an uppercase initial followed by
    /// dash-separated alphabetic runs. Anchored, so it doubles as the
    /// anchor-stripping exercise for `arbitrary_strategy`.
    type Name = Pattern<r"^(?:[A-Z])(?:-?[A-Za-z]+)*$">;

    /// A second, distinct, *unanchored* pattern. Two distinct `RE`
    /// const generics give the generic `refine` body two
    /// monomorphizations (covering its regions), and the unanchored
    /// shape drives the whole-string span check.
    type Digits = Pattern<r"[0-9]+">;

    #[test]
    fn admits_whole_string_match() {
        let r: Refined<String, Name> = Refined::try_new("A-Bc-De".to_string()).unwrap();
        assert_eq!(r.as_inner(), "A-Bc-De");
    }

    #[test]
    fn rejects_non_match() {
        let result: Result<Refined<String, Name>, _> = Refined::try_new("abc".to_string());
        assert_eq!(result.unwrap_err(), PatternError::NoMatch);
    }

    #[test]
    fn rejects_prefix_only_match() {
        // `[0-9]+` matches the `12` prefix of `12x`, but not the whole
        // string: `\A(?:[0-9]+)\z` has no match, so the input is
        // rejected.
        let result: Result<Refined<String, Digits>, _> = Refined::try_new("12x".to_string());
        assert_eq!(result.unwrap_err(), PatternError::NoMatch);
    }

    #[test]
    fn rejects_suffix_only_match() {
        // `[0-9]+` matches the `12` *suffix* of `x12`; the anchored
        // form requires the match to begin at the start of the input,
        // so the input is rejected.
        let result: Result<Refined<String, Digits>, _> = Refined::try_new("x12".to_string());
        assert_eq!(result.unwrap_err(), PatternError::NoMatch);
    }

    #[test]
    fn admits_every_alternation_branch_regardless_of_order() {
        // Regression: with leftmost-first `find` + span check, the
        // `a|ab`-shaped alternation committed to the shorter branch
        // and wrongly rejected `"ab"` — admissibility depended on
        // alternation order. The anchored form `\A(?:a|ab)\z` admits
        // the whole language.
        type Scheme = Pattern<r"http|https">;
        let http: Refined<String, Scheme> = Refined::try_new("http".to_string()).unwrap();
        assert_eq!(http.as_inner(), "http");
        let https: Refined<String, Scheme> = Refined::try_new("https".to_string()).unwrap();
        assert_eq!(https.as_inner(), "https");
    }

    #[test]
    fn rejects_multiline_flag_escape() {
        // `(?m)` makes `^`/`$` match at line boundaries, but the
        // anchored form's `\A`/`\z` are unaffected by the flag, so a
        // payload smuggling content after a newline is still rejected.
        type Line = Pattern<r"(?m)^abc$">;
        let result: Result<Refined<String, Line>, _> = Refined::try_new("abc\nevil".to_string());
        assert_eq!(result.unwrap_err(), PatternError::NoMatch);
    }

    #[test]
    fn admits_unanchored_whole_string_match() {
        // Same unanchored pattern, but the input is all digits, so the
        // match spans the whole string and is admitted.
        let r: Refined<String, Digits> = Refined::try_new("12345".to_string()).unwrap();
        assert_eq!(r.as_inner(), "12345");
    }

    #[test]
    fn cache_hit_on_repeated_pattern() {
        // First construction compiles and caches `Name`'s regex (miss);
        // the second hits the cache. Both must succeed, exercising both
        // branches of `compiled` for a single `RE`.
        let first: Refined<String, Name> = Refined::try_new("Aa".to_string()).unwrap();
        let second: Refined<String, Name> = Refined::try_new("Bb".to_string()).unwrap();
        assert_eq!(first.as_inner(), "Aa");
        assert_eq!(second.as_inner(), "Bb");
    }

    #[test]
    fn schema_is_the_pattern_fragment() {
        use crate::schema::{SchemaRule, SchemaView};
        assert_eq!(
            <Name as SchemaRule<String>>::schema().view(),
            SchemaView::Regex(r"^(?:[A-Z])(?:-?[A-Za-z]+)*$"),
        );
        assert_eq!(
            <Digits as SchemaRule<String>>::schema().view(),
            SchemaView::Regex(r"[0-9]+"),
        );
        // A Regex schema is constructively opaque to the kernel's
        // membership and boundary folds: refine stays the only
        // decision procedure.
        assert_eq!(
            <Digits as SchemaRule<String>>::schema().string_membership("12"),
            None,
        );
        assert_eq!(
            <Digits as SchemaRule<String>>::schema().string_boundaries(),
            [],
        );
    }

    #[test]
    fn display_and_error_impl() {
        assert_eq!(
            PatternError::NoMatch.to_string(),
            "input does not match the required pattern",
        );
        let dyn_err: &dyn core::error::Error = &PatternError::NoMatch;
        assert!(dyn_err.source().is_none());
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn strip_outer_anchors_handles_real_and_escaped_anchors() {
        use super::strip_outer_anchors;
        // A plain outer pair is stripped.
        assert_eq!(strip_outer_anchors(r"^abc$"), "abc");
        // An escaped trailing dollar is a literal, not an anchor:
        // stripping it would leave the dangling backslash `[0-9]+\`.
        assert_eq!(strip_outer_anchors(r"[0-9]+\$"), r"[0-9]+\$");
        // An escaped backslash before the dollar (`\\$`) leaves the
        // dollar a real anchor again: even run of backslashes.
        assert_eq!(strip_outer_anchors(r"a\\$"), r"a\\");
        // An escaped leading caret is a literal and is preserved.
        assert_eq!(strip_outer_anchors(r"\^a"), r"\^a");
    }

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        /// Every value generated for `Refined<String, Name>` satisfies
        /// the anchored pattern over its whole span. Covers
        /// `arbitrary_strategy` (including the anchor-stripping path)
        /// and the blanket `Arbitrary` -> `try_new` round-trip.
        #[test]
        fn arbitrary_name_is_admissible(
            r in proptest::arbitrary::any::<Refined<String, Name>>()
        ) {
            // Re-running the rule on the inner value must accept it.
            let inner = r.as_inner().clone();
            let again: Refined<String, Name> = Refined::try_new(inner).unwrap();
            proptest::prop_assert_eq!(again.as_inner(), r.as_inner());
        }

        /// Regression: a pattern ending in the escaped literal `\$`
        /// used to panic strategy construction (naive `strip_suffix`
        /// corrupted it into a dangling-backslash pattern). The
        /// strategy must construct and emit only admissible values.
        #[test]
        fn arbitrary_escaped_dollar_is_admissible(
            r in proptest::arbitrary::any::<Refined<String, Pattern<r"[0-9]+\$">>>()
        ) {
            proptest::prop_assert!(r.as_inner().ends_with('$'));
            let inner = r.as_inner().clone();
            let again: Refined<String, Pattern<r"[0-9]+\$">> =
                Refined::try_new(inner).unwrap();
            proptest::prop_assert_eq!(again.as_inner(), r.as_inner());
        }
    }
}
