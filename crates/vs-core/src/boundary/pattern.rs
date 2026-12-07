//! Layer 4 quarantined regular-expression `Pattern<P>` rule (`ARC-L4-02`,
//! `ARC-L3-03`, `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-05`, `VS-SCH-01`,
//! `VS-SCH-02`, `VS-TCB-01`, `VS-TCB-02`).
//!
//! [`Pattern<P>`] is the stable-Rust escape hatch for positional string
//! grammars that composable character-class rules cannot express ergonomically.
//! Prefer declaring pattern rules with [`crate::define_pattern!`], which
//! validates both the standalone pattern `RE` and the exact anchored runtime
//! expression `\A(?:RE)\z` at compile time on stable Rust `1.99.1` (zero
//! nightly features).
//!
//! ## Whole-String Semantics and Fallible Compilation
//!
//! [`Pattern<P>`] always decides membership in the anchored language
//! `\A(?:RE)\z`:
//!
//! - `\A` and `\z` are unaffected by embedded `(?m)` multiline flags, so
//!   multiline payloads such as `"abc\nevil"` cannot smuggle trailing lines
//!   past `(?m)^abc$`.
//! - Wrapping in `(?:...)` binds alternations as a unit, so `http|https`
//!   admits both `"http"` and `"https"` regardless of branch order.
//! - Compiled [`regex::Regex`] handles (which are `Arc`-backed) are memoized
//!   in a process-global keyed [`std::sync::OnceLock`] cache without leaking
//!   memory or panicking.
//! - Because handwritten [`RegexPattern`] implementations can bypass
//!   [`crate::define_pattern!`], runtime compilation validates both standalone
//!   `RE` and `\A(?:RE)\z` fallibly and returns
//!   `Err(PatternError::InvalidPattern)` on malformed inputs — never panicking.
//!
//! ## Trusted Computing Base (TCB) Boundary
//!
//! Regular-expression compilation, matching, and [`crate::SchemaView::Regex`]
//! denotation (`spec_regex_denotes`) belong strictly to the Layer 4 TCB
//! enumerated in `docs/verification.md` §3 and are never claimed as SMT-proved
//! exactness.
//!
//! # Examples
//!
//! End-to-end compile-time validation with [`crate::define_pattern!`] on the
//! direct `vs_core` path:
//!
//! ```
//! use vs_core::{PatternError, Refined, define_pattern};
//!
//! define_pattern!(pub Name = r"^(?:[A-Z])(?:-?[A-Za-z]+)*$");
//! // Positive control: a newline closes the extended-mode `#tail` comment
//! // before `\A(?:...)\z`'s closing `)\z`.
//! define_pattern!(pub ExtendedCommentOk = "(?x)x #tail\n");
//!
//! let ok = Refined::<String, Name>::try_new(String::from("A-Bc-De")).unwrap();
//! assert_eq!(ok.as_inner(), "A-Bc-De");
//!
//! let err = Refined::<String, Name>::try_new(String::from("abc")).unwrap_err();
//! assert_eq!(err, PatternError::NoMatch);
//!
//! let comment_ok = Refined::<&str, ExtendedCommentOk>::try_new("x").unwrap();
//! assert_eq!(*comment_ok.as_inner(), "x");
//! ```
//!
//! An unterminated `(?x)` trailing comment fails at compile time because
//! `#tail` comments out `\A(?:...)\z`'s closing `)\z`:
//!
//! ```compile_fail
//! use vs_core::define_pattern;
//!
//! define_pattern!(pub CommentHazard = r"(?x)x #tail");
//! ```
//!
//! Handwritten [`RegexPattern`] implementations with malformed patterns fail
//! fallibly at runtime with [`PatternError::InvalidPattern`] instead of
//! panicking:
//!
//! ```
//! use vs_core::{Pattern, PatternError, Refined, RegexPattern};
//!
//! struct Malformed;
//! impl RegexPattern for Malformed {
//!     const PATTERN: &'static str = r"[unclosed";
//! }
//!
//! assert_eq!(
//!     Refined::<&str, Pattern<Malformed>>::try_new("anything"),
//!     Err(PatternError::InvalidPattern),
//! );
//! ```
use crate::algebra::schema::{Schema, SchemaRule};
#[cfg(verus_only)]
use crate::algebra::schema::{SpecSchema, spec_regex_denotes};
use crate::algebra::schema_rules::StrSchemaValue;
#[cfg(feature = "serde")]
use crate::kernel::carrier::Refined;
use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq};
use crate::primitive::string::StrCarrier;
use crate::transform::{PreservesAsciiLowercase, PreservesAsciiUppercase, PreservesTrimmed};
use crate::trusted_std::RuleMarker;
use alloc::format;
#[cfg(feature = "proptest")]
use alloc::string::String;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use regex::{Regex, RegexBuilder};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock, PoisonError};
use vstd::prelude::*;

verus! {

/// Compile-time regular-expression pattern marker (`ARC-L3-03`, `ARC-L4-02`).
///
/// Prefer [`crate::define_pattern!`] to generate implementations: it validates
/// both standalone [`Self::PATTERN`] and its whole-string anchored form
/// `\A(?:PATTERN)\z` at compile time. Handwritten implementations remain
/// sound: malformed patterns cause [`Pattern::refine`] to return
/// `Err(PatternError::InvalidPattern)` rather than panicking.
pub trait RegexPattern {
    /// Raw regular-expression source matched whole-string as `\A(?:PATTERN)\z`.
    const PATTERN: &'static str;
}

/// Whole-string regular-expression rule parameterized by a [`RegexPattern`]
/// marker (`ARC-L4-02`, `VS-PRIM-05`).
///
/// Admits any [`StrCarrier`] (`String`, `&str`, `Box<str>`, `Cow<'_, str>`)
/// whose entire span matches `\A(?:P::PATTERN)\z`.
#[verifier::reject_recursive_types(P)]
pub struct Pattern<P>(RuleMarker<P>);

/// Error returned when a string fails a [`Pattern<P>`] rule (`VS-CORE-05`,
/// `ARC-L3-03`, `ARC-L4-02`).
///
/// Deliberately omits the offending input so arbitrary untrusted bytes are
/// never echoed into error payloads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum PatternError {
    /// The input did not match the whole-string pattern `\A(?:RE)\z`.
    NoMatch,
    /// A handwritten [`RegexPattern`] supplied a malformed pattern (invalid
    /// standalone syntax, invalid anchored form `\A(?:RE)\z` such as an
    /// unterminated `(?x)` trailing comment, or compiled size limit exceeded).
    InvalidPattern,
}

impl Model for PatternError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for PatternError {

}

impl VerifiedClone for PatternError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for PatternError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(
            (*self, *other),
            (Self::NoMatch, Self::NoMatch) | (Self::InvalidPattern, Self::InvalidPattern)
        )
    }
}

/// Uninterpreted Layer 4 TCB predicate stating that both `pattern` and its
/// anchored form `\A(?:pattern)\z` compile under `regex::RegexBuilder`
/// defaults (`VS-TCB-01`, `ARC-L4-02`).
pub uninterp spec fn spec_regex_valid(pattern: Seq<char>) -> bool;

/// Layer 4 TCB bridge invoking the external `regex` engine (`VS-TCB-01`).
#[verifier::external_body]
fn check_anchored(pattern: &'static str, input: &str) -> (res: Result<(), PatternError>)
    ensures
        res.is_ok() <==> spec_regex_denotes(pattern@, input@),
        res.is_ok() ==> spec_regex_valid(pattern@),
        match res {
            Ok(()) => true,
            Err(PatternError::NoMatch) => spec_regex_valid(pattern@),
            Err(PatternError::InvalidPattern) => !spec_regex_valid(pattern@),
        },
{
    check_anchored_runtime(pattern, input)
}

impl<S: StrCarrier, P: RegexPattern> SpecRule<S> for Pattern<P> {
    type Error = PatternError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_regex_valid(P::PATTERN@) && spec_regex_denotes(P::PATTERN@, raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_regex_valid(P::PATTERN@) && spec_regex_denotes(P::PATTERN@, val)
    }

    open spec fn spec_error(_raw: Seq<char>) -> PatternError {
        if spec_regex_valid(P::PATTERN@) {
            PatternError::NoMatch
        } else {
            PatternError::InvalidPattern
        }
    }

    proof fn lemma_canon_carried(_raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(_val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(_val: Seq<char>) {
    }
}

impl<S: StrCarrier, P: RegexPattern> Rule<S> for Pattern<P> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, PatternError>) {
        match check_anchored(P::PATTERN, raw.as_str()) {
            Ok(()) => Ok(raw),
            Err(err) => Err(err),
        }
    }
}

impl<S: StrCarrier, P: RegexPattern> PureSealed<S> for Pattern<P> {

}

impl<S: StrCarrier, P: RegexPattern> PureFilter<S> for Pattern<P> {
    proof fn lemma_pure_filter(_x: Seq<char>) {
    }
}

impl<S: StrCarrier, P: RegexPattern> PreservesTrimmed<S> for Pattern<P> {
    proof fn lemma_preserves_trimmed(_s: Seq<char>) {
    }
}

impl<S: StrCarrier, P: RegexPattern> PreservesAsciiLowercase<S> for Pattern<P> {
    proof fn lemma_preserves_ascii_lowercase(_s: Seq<char>) {
    }
}

impl<S: StrCarrier, P: RegexPattern> PreservesAsciiUppercase<S> for Pattern<P> {
    proof fn lemma_preserves_ascii_uppercase(_s: Seq<char>) {
    }
}

#[expect(
    clippy::option_if_let_else,
    reason = "Verus model proof uses explicit Result match rather than closure combinator"
)]
fn pattern_schema(pattern: &'static str) -> (s: Schema)
    ensures
        s.model() == if spec_regex_valid(pattern@) {
            SpecSchema::Regex(pattern@)
        } else {
            SpecSchema::Empty
        },
{
    match Schema::try_regex(pattern) {
        Ok(s) => s,
        Err(_) => Schema::empty(),
    }
}

impl<S: StrCarrier + StrSchemaValue, P: RegexPattern> SchemaRule<S> for Pattern<P> {
    open spec fn spec_schema() -> SpecSchema {
        if spec_regex_valid(P::PATTERN@) {
            SpecSchema::Regex(P::PATTERN@)
        } else {
            SpecSchema::Empty
        }
    }

    #[inline]
    fn schema() -> (s: Schema) {
        pattern_schema(P::PATTERN)
    }

    proof fn lemma_schema_exact(v: Seq<char>) {
        S::lemma_str_schema_val(v);
    }
}

#[expect(
    clippy::multiple_inherent_impl,
    reason = "Layer 4 regex constructor lives in boundary/pattern.rs so Layer 2 algebra/schema.rs stays regex-free"
)]
impl Schema {
    /// Fallibly construct a whole-string regex [`Schema`] (`\A(?:RE)\z`),
    /// validating both standalone `pattern` and its anchored form
    /// `\A(?:pattern)\z` under `regex::RegexBuilder` defaults (identical to
    /// [`crate::define_pattern!`] and [`Pattern`]).
    ///
    /// Guarantees syntactic and anchoring validity (rejecting malformed
    /// patterns such as `"("`, group-breakout delimiter injections such as
    /// `"a)(?:b"`, unterminated extended-mode comments such as
    /// `"(?x)a # comment"`, and compiled size-limit overflows). Full
    /// regular-language emptiness or equivalence (such as `r"\b\B"`) remains
    /// outside Layer 2's decidable schema fragment.
    ///
    /// # Errors
    ///
    /// Returns [`PatternError::InvalidPattern`] if either standalone `pattern`
    /// or anchored `\A(?:pattern)\z` fails to compile.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::{PatternError, Schema, SchemaView};
    ///
    /// let s = Schema::try_regex(r"[0-9]+").expect("valid regex");
    /// assert_eq!(s.view(), SchemaView::Regex(r"[0-9]+"));
    ///
    /// assert_eq!(Schema::try_regex("("), Err(PatternError::InvalidPattern));
    /// assert_eq!(Schema::try_regex("a)(?:b"), Err(PatternError::InvalidPattern));
    /// assert_eq!(Schema::try_regex("(?x)a # comment"), Err(PatternError::InvalidPattern));
    /// ```
    ///
    /// Raw unvalidated `Schema::regex` is crate-private and cannot be called by
    /// downstream crates:
    ///
    /// ```compile_fail
    /// use vs_core::Schema;
    ///
    /// let _ = Schema::regex("(");
    /// ```
    #[inline]
    pub fn try_regex(pattern: &'static str) -> (res: Result<Self, PatternError>)
        ensures
            res.is_ok() <==> spec_regex_valid(pattern@),
            match res {
                Ok(s) => s.model() == SpecSchema::Regex(pattern@),
                Err(e) => e == PatternError::InvalidPattern,
            },
    {
        match check_anchored(pattern, "") {
            Ok(()) | Err(PatternError::NoMatch) => Ok(Self::regex(pattern)),
            Err(PatternError::InvalidPattern) => Err(PatternError::InvalidPattern),
        }
    }
}

/// Number of consecutive trailing backslash bytes (`0x5C`) in `bytes[start..end]`.
pub open spec fn spec_trailing_backslashes(bytes: Seq<u8>, start: int, end: int) -> nat
    decreases
            if end > start {
                (end - start) as nat
            } else {
                0nat
            },
{
    if end <= start || end > bytes.len() || bytes[end - 1] != 0x5Cu8 {
        0
    } else {
        1 + spec_trailing_backslashes(bytes, start, end - 1)
    }
}

/// Exact leading start offset after stripping at most one leading `^` (`0x5E`)
/// or `\A` (`0x5C, 0x41`).
pub open spec fn spec_strip_leading_anchor(bytes: Seq<u8>) -> int {
    if bytes.len() >= 1 && bytes[0] == 0x5Eu8 {
        1
    } else if bytes.len() >= 2 && bytes[0] == 0x5Cu8 && bytes[1] == 0x41u8 {
        2
    } else {
        0
    }
}

/// Exact `(start, end)` byte-slice bounds after stripping outermost `^`/`\A`
/// and unescaped trailing `$`/`\z` anchors (unescaped iff preceded within
/// `bytes[start..]` by an even run of `\` bytes).
pub open spec fn spec_outer_anchor_strip_bounds(bytes: Seq<u8>) -> (int, int) {
    let start = spec_strip_leading_anchor(bytes);
    let len = bytes.len() as int;
    let end = if len - start >= 1 && bytes[len - 1] == 0x24u8 {
        if spec_trailing_backslashes(bytes, start, len - 1) % 2 == 0 {
            len - 1
        } else {
            len
        }
    } else if len - start >= 2 && bytes[len - 2] == 0x5Cu8 && bytes[len - 1] == 0x7Au8 {
        if spec_trailing_backslashes(bytes, start, len - 2) % 2 == 0 {
            len - 2
        } else {
            len
        }
    } else {
        len
    };
    (start, end)
}

/// Compute verified `(start, end)` byte bounds for stripping outermost `^`/`\A`
/// and unescaped trailing `$`/`\z` anchors from UTF-8 pattern bytes.
#[cfg(any(feature = "proptest", verus_only))]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::integer_division_remainder_used,
    clippy::manual_is_multiple_of,
    clippy::missing_asserts_for_indexing,
    reason = "Verus proves all slice indices, decrements, and parity checks overflow-free and in bounds"
)]
const fn outer_anchor_strip_bounds(bytes: &[u8]) -> (bounds: (usize, usize))
    ensures
        0 <= bounds.0 <= bounds.1 <= bytes@.len(),
        (bounds.0 as int, bounds.1 as int) == spec_outer_anchor_strip_bounds(bytes@),
        forall|k: int| 0 <= k < bounds.0 ==> (#[trigger] bytes@[k]) < 0x80u8,
        bounds.1 < bytes@.len() ==> bytes@[bounds.1 as int] < 0x80u8,
{
    let len = bytes.len();
    let start = if len >= 1 && bytes[0] == b'^' {
        1
    } else if len >= 2 && bytes[0] == b'\\' && bytes[1] == b'A' {
        2
    } else {
        0
    };
    let rem_len = len - start;
    let cand_end = if rem_len >= 1 && bytes[len - 1] == b'$' {
        len - 1
    } else if rem_len >= 2 && bytes[len - 2] == b'\\' && bytes[len - 1] == b'z' {
        len - 2
    } else {
        return (start, len);
    };
    let mut cursor = cand_end;
    let mut backslashes: usize = 0;
    while cursor > start && bytes[cursor - 1] == b'\\'
        invariant
            start <= cursor <= cand_end <= len,
            len == bytes@.len(),
            backslashes as nat == (cand_end - cursor) as nat,
            spec_trailing_backslashes(bytes@, start as int, cand_end as int) == (backslashes as nat)
                + spec_trailing_backslashes(bytes@, start as int, cursor as int),
        decreases cursor - start,
    {
        cursor -= 1;
        backslashes += 1;
    }
    let end = if (backslashes % 2) == 0 {
        cand_end
    } else {
        len
    };
    (start, end)
}

/// Proof witness: `spec_outer_anchor_strip_bounds` preserves escaped `\$` and
/// `\\z` while stripping even-backslash `\\$` and `\\\z`.
#[cfg(verus_only)]
proof fn witness_outer_anchor_strip_bounds() {
    reveal_with_fuel(spec_trailing_backslashes, 5);
    // `\$` -> preserved: (0, 2)
    let esc_dollar = seq![0x5Cu8, 0x24u8];
    assert(spec_outer_anchor_strip_bounds(esc_dollar) == (0int, 2int));
    // `\\$` -> stripped: (0, 2)
    let even_dollar = seq![0x5Cu8, 0x5Cu8, 0x24u8];
    assert(spec_outer_anchor_strip_bounds(even_dollar) == (0int, 2int));
    // `\\z` -> preserved: (0, 3)
    let esc_z = seq![0x5Cu8, 0x5Cu8, 0x7Au8];
    assert(spec_outer_anchor_strip_bounds(esc_z) == (0int, 3int));
    // `\\\z` -> stripped: (0, 2)
    let even_z = seq![0x5Cu8, 0x5Cu8, 0x5Cu8, 0x7Au8];
    assert(spec_outer_anchor_strip_bounds(even_z) == (0int, 2int));
}

} // verus!
impl Display for PatternError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NoMatch => f.write_str("input does not match the required pattern"),
            Self::InvalidPattern => {
                f.write_str("pattern is not a valid anchored regular expression")
            }
        }
    }
}

impl Error for PatternError {}

// ─── Keyed `OnceLock` Regex Cache (Zero Leaking, Zero Panicking) ─────────────

type Cache = OnceLock<Mutex<HashMap<&'static str, Option<Regex>>>>;

static CACHE: Cache = OnceLock::new();

fn cache() -> &'static Mutex<HashMap<&'static str, Option<Regex>>> {
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn compile_anchored(re: &'static str) -> Option<Regex> {
    // Validate standalone `RE` first so unbalanced group-breakout patterns
    // such as `a)(?:b` cannot accidentally balance `\A(?:...)\z` and bypass
    // the exact validation enforced by `define_pattern!`.
    RegexBuilder::new(re).build().ok()?;
    let anchored = format!(r"\A(?:{re})\z");
    RegexBuilder::new(&anchored).build().ok()
}

fn cached_regex(re: &'static str) -> Option<Regex> {
    let hit = cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get(re)
        .cloned();
    if let Some(cached) = hit {
        return cached;
    }
    let compiled = compile_anchored(re);
    let mut guard = cache().lock().unwrap_or_else(PoisonError::into_inner);
    guard.entry(re).or_insert(compiled).clone()
}

fn check_anchored_runtime(pattern: &'static str, input: &str) -> Result<(), PatternError> {
    let Some(re) = cached_regex(pattern) else {
        return Err(PatternError::InvalidPattern);
    };
    if re.is_match(input) {
        Ok(())
    } else {
        Err(PatternError::NoMatch)
    }
}

/// Layer 4 crate-internal anchored regex matcher reusing the exact standalone
/// + `\A(?:RE)\z` validation and cache as [`Pattern::refine`].
#[cfg(feature = "proptest")]
pub(crate) fn matches_anchored_pattern(pattern: &'static str, input: &str) -> bool {
    check_anchored_runtime(pattern, input).is_ok()
}

/// Deterministically sample one matching string witness for `pattern` when it
/// is both valid under `\A(?:RE)\z` and generatable by `proptest` once outer
/// anchors are stripped.
#[cfg(feature = "proptest")]
pub(crate) fn sample_regex_probe(pattern: &'static str) -> Option<String> {
    use proptest::strategy::{Strategy as _, ValueTree as _};
    use proptest::test_runner::TestRunner;

    let _compiled = cached_regex(pattern)?;
    let strat = proptest::string::string_regex(strip_outer_anchors(pattern)).ok()?;
    let mut runner = TestRunner::deterministic();
    Some(
        strat
            .new_tree(&mut runner)
            .expect("valid string_regex strategy always produces a value tree")
            .current(),
    )
}

// ─── Serde `DeserializeRule` (Layer 4 TCB, `VS-CORE-06`) ─────────────────────

#[cfg(feature = "serde")]
impl<'de, S, P> crate::boundary::serde::DeserializeRule<'de, S> for Pattern<P>
where
    S: StrCarrier + serde::Deserialize<'de>,
    P: RegexPattern,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        crate::boundary::serde::parse_then_refine(deserializer)
    }
}

// ─── Proptest `ArbitraryRule` (Layer 4 TCB, `VS-SCH-02`) ─────────────────────

/// Strip the outermost `^`/`\A` and real unescaped `$`/`\z` anchors from `re`.
///
/// A leading `^` or `\A` is always a start anchor (escaped literals `\^` and
/// `\\A` begin with `\^` / `\\`). A trailing `$` or `\z` is an end anchor only
/// when the prefix immediately before that anchor token ends with an even run
/// of backslashes: `[0-9]+\$` and `foo\\z` end with escaped literals (`$` and
/// `\z`'s backslash, respectively) and stay intact, whereas `a\\$` and
/// `foo\\\z` end with an escaped backslash followed by a real end anchor and
/// strip to `a\\` and `foo\\`.
///
/// Only literal boundary anchors are stripped; inline flag-prefixed anchors
/// such as `(?m)^abc$` remain interior and are rejected loudly by
/// `proptest::string::string_regex`.
#[cfg(feature = "proptest")]
#[expect(
    clippy::string_slice,
    reason = "Verus proves outer_anchor_strip_bounds returns ASCII-aligned in-bounds indices"
)]
fn strip_outer_anchors(re: &str) -> &str {
    let (start, end) = outer_anchor_strip_bounds(re.as_bytes());
    &re[start..end]
}

#[cfg(feature = "proptest")]
impl<S, P> crate::boundary::proptest::ArbitraryRule<S> for Pattern<P>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
    P: RegexPattern,
{
    type Strategy = proptest::strategy::BoxedStrategy<S>;

    /// Construct a strategy emitting strings in `Pattern<P>`'s anchored
    /// language (`VS-SCH-02`).
    ///
    /// # Panics
    ///
    /// Panics loudly when:
    /// - a handwritten [`RegexPattern`] supplies a malformed regex;
    /// - the pattern is uninhabited (such as `\b\B` or `[^\s\S]`); or
    /// - the pattern retains interior zero-width anchors (such as `^a$|^b$` or
    ///   inline flag-prefixed anchors like `(?m)^abc$`, which are not stripped
    ///   because `(?m)` precedes `^`) that `proptest::string::string_regex`
    ///   cannot generate (rewrite as one outer anchor pair over a group, e.g.
    ///   `^(?:a|b)$`, or omit redundant anchors since [`Pattern`] always matches
    ///   whole-string as `\A(?:RE)\z`).
    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;

        // Reject malformed handwritten `RegexPattern` sources immediately at
        // strategy construction time (including `(?x)x #tail` and `a)(?:b`).
        let _compiled = cached_regex(P::PATTERN).expect(
            "Pattern::arbitrary_strategy requires a valid anchored regex; \
             define patterns with `define_pattern!`",
        );
        proptest::string::string_regex(strip_outer_anchors(P::PATTERN))
            .expect(
                "pattern must be inhabited and generatable once outer anchors are stripped \
                 (uninhabited patterns such as `\\b\\B` and interior anchors such as \
                 `^a$|^b$` cannot be generated; rewrite interior anchors as `^(?:a|b)$`)",
            )
            .prop_map(S::from)
            .boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::needless_raw_strings,
    reason = "regex patterns stay raw strings so adding a backslash escape never silently changes meaning"
)]
mod tests {
    use super::{Pattern, PatternError, RegexPattern};
    use crate::admitted_set;
    use crate::algebra::schema::{SchemaRule, SchemaView};
    use crate::composition::{And, Or};
    use crate::define_pattern;
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule as _, VerifiedClone as _, VerifiedEq as _};
    use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
    use alloc::borrow::Cow;
    use alloc::boxed::Box;
    use alloc::string::{String, ToString as _};

    // Direct `vs_core` path end-to-end `define_pattern!` declarations.
    define_pattern!(
        /// Uppercase initial followed by optional dash-separated ASCII letter runs.
        pub Name = r"^(?:[A-Z])(?:-?[A-Za-z]+)*$"
    );
    define_pattern!(Digits = r"[0-9]+";);
    define_pattern!(pub(crate) Scheme = r"http|https");
    define_pattern!(Multiline = r"(?m)^abc$");
    define_pattern!(ExtendedCommentOk = "(?x)x #tail\n");
    define_pattern!(
        #[expect(non_camel_case_types, reason = "exercises raw-identifier keyword stripping")]
        pub r#type = r"[a-z]+"
    );
    define_pattern!(EmptyOnly = "");
    define_pattern!(LowerLetters = r"[a-z]+");
    define_pattern!(UpperLetters = r"[A-Z]+");
    define_pattern!(pub Exact = r"\A[a-z]+\z");
    define_pattern!(EscapedDollar = r"[0-9]+\$");
    define_pattern!(EscapedZ = r"foo\\z");
    define_pattern!(EscapedBackslashZAnchor = r"foo\\\z");
    define_pattern!(UninhabitedWordBoundary = r"\b\B");
    define_pattern!(UninhabitedEmptyClass = r"[^\s\S]");
    define_pattern!(InteriorAnchors = r"^a$|^b$");

    struct HandwrittenUnclosed;
    impl RegexPattern for HandwrittenUnclosed {
        const PATTERN: &'static str = r"[unclosed";
    }

    struct HandwrittenGroupBreakout;
    impl RegexPattern for HandwrittenGroupBreakout {
        const PATTERN: &'static str = r"a)(?:b";
    }

    struct HandwrittenTrailingComment;
    impl RegexPattern for HandwrittenTrailingComment {
        const PATTERN: &'static str = r"(?x)x #tail";
    }

    struct HandwrittenSizeOverflow;
    impl RegexPattern for HandwrittenSizeOverflow {
        const PATTERN: &'static str = r"a{1000}{1000}{1000}";
    }

    #[test]
    fn admits_whole_string_across_all_str_carriers() {
        let owned: Refined<String, Name> =
            Refined::try_new(String::from("A-Bc-De")).expect("owned match");
        assert_eq!(owned.as_inner(), "A-Bc-De");

        let borrowed: Refined<&str, Name> = Refined::try_new("A-Bc-De").expect("borrowed match");
        assert_eq!(*borrowed.as_inner(), "A-Bc-De");

        let boxed: Refined<Box<str>, Name> =
            Refined::try_new(Box::<str>::from("A-Bc-De")).expect("boxed match");
        assert_eq!(boxed.as_inner().as_ref(), "A-Bc-De");

        let cow_b: Refined<Cow<'_, str>, Name> =
            Refined::try_new(Cow::Borrowed("A-Bc-De")).expect("cow borrowed match");
        assert_eq!(cow_b.as_inner().as_ref(), "A-Bc-De");

        let cow_o: Refined<Cow<'_, str>, Name> =
            Refined::try_new(Cow::Owned(String::from("A-Bc-De"))).expect("cow owned match");
        assert_eq!(cow_o.as_inner().as_ref(), "A-Bc-De");

        let raw_ident: Refined<&str, r#type> = Refined::try_new("abc").expect("raw ident pattern");
        assert_eq!(*raw_ident.as_inner(), "abc");

        let empty: Refined<&str, EmptyOnly> = Refined::try_new("").expect("empty matches empty");
        assert_eq!(*empty.as_inner(), "");
        assert_eq!(
            Refined::<&str, EmptyOnly>::try_new("a"),
            Err(PatternError::NoMatch),
        );
    }

    #[test]
    fn enforces_whole_string_alternation_and_multiline_anchoring() {
        assert_eq!(
            Refined::<&str, Name>::try_new("abc"),
            Err(PatternError::NoMatch),
        );
        assert_eq!(
            Refined::<&str, Digits>::try_new("12x"),
            Err(PatternError::NoMatch),
        );
        assert_eq!(
            Refined::<&str, Digits>::try_new("x12"),
            Err(PatternError::NoMatch),
        );
        assert_eq!(
            Refined::<&str, Digits>::try_new("12345")
                .expect("all digits")
                .as_inner(),
            &"12345",
        );

        // Alternation order independence and non-capturing group binding.
        assert!(Scheme::accepts("http"));
        assert!(Scheme::accepts("https"));
        assert!(!Scheme::accepts("http!"));
        assert!(!Scheme::accepts("!https"));

        // `(?m)` does not defeat `\A`/`\z` whole-string anchors.
        assert!(Multiline::accepts("abc"));
        assert_eq!(
            Refined::<&str, Multiline>::try_new("abc\nevil"),
            Err(PatternError::NoMatch),
        );

        // Positive control for newline-terminated `(?x)` trailing comment.
        assert!(ExtendedCommentOk::accepts("x"));
        assert_eq!(
            Refined::<&str, ExtendedCommentOk>::try_new("y"),
            Err(PatternError::NoMatch),
        );

        // Explicit `\A...\z` and escaped trailing `\\z` vs `\\\z` patterns.
        assert!(Exact::accepts("abc"));
        assert!(!Exact::accepts("ABC"));
        assert!(EscapedZ::accepts(r"foo\z"));
        assert!(!EscapedZ::accepts(r"foo\"));
        assert!(EscapedBackslashZAnchor::accepts(r"foo\"));
        assert!(!EscapedBackslashZAnchor::accepts(r"foo\z"));

        // Uninhabited regexes compile cleanly and reject every input with NoMatch.
        assert_eq!(
            Refined::<&str, UninhabitedWordBoundary>::try_new(""),
            Err(PatternError::NoMatch),
        );
        assert_eq!(
            Refined::<&str, UninhabitedWordBoundary>::try_new("a"),
            Err(PatternError::NoMatch),
        );
        assert_eq!(
            Refined::<&str, UninhabitedEmptyClass>::try_new("a"),
            Err(PatternError::NoMatch),
        );
    }

    #[test]
    fn cache_hits_for_repeated_valid_and_invalid_patterns() {
        // Valid: first call compiles + caches (miss), second call hits cache.
        assert!(Name::accepts("Aa"));
        assert!(Name::accepts("Bb"));

        // Invalid: standalone unclosed class, group-breakout delimiter injection,
        // anchored trailing-comment hazard, and compiled size overflow all return
        // `Err(PatternError::InvalidPattern)` without panicking, including on
        // repeated cached lookups.
        for _ in 0..2 {
            assert_eq!(
                Refined::<&str, Pattern<HandwrittenUnclosed>>::try_new("anything"),
                Err(PatternError::InvalidPattern),
            );
            assert_eq!(
                Refined::<&str, Pattern<HandwrittenGroupBreakout>>::try_new("ab"),
                Err(PatternError::InvalidPattern),
            );
            assert_eq!(
                Refined::<&str, Pattern<HandwrittenTrailingComment>>::try_new("x"),
                Err(PatternError::InvalidPattern),
            );
            assert_eq!(
                Refined::<&str, Pattern<HandwrittenSizeOverflow>>::try_new("a"),
                Err(PatternError::InvalidPattern),
            );
        }
    }

    #[test]
    fn schema_and_admitted_set_expose_uninterpreted_regex_node() {
        assert_eq!(
            <Name as SchemaRule<String>>::schema().view(),
            SchemaView::Regex(r"^(?:[A-Z])(?:-?[A-Za-z]+)*$"),
        );
        assert_eq!(
            <Digits as SchemaRule<&'static str>>::schema().view(),
            SchemaView::Regex(r"[0-9]+"),
        );
        assert_eq!(
            <Digits as SchemaRule<Box<str>>>::schema().view(),
            SchemaView::Regex(r"[0-9]+"),
        );
        assert_eq!(
            <Digits as SchemaRule<Cow<'static, str>>>::schema().view(),
            SchemaView::Regex(r"[0-9]+"),
        );
        assert_eq!(
            admitted_set!(String, Digits),
            "whole string matches /[0-9]+/",
        );
    }

    #[test]
    fn schema_try_regex_validates_standalone_and_anchored_patterns() {
        use crate::algebra::schema::Schema;

        // Valid patterns matching "" (Ok(())) and non-matching "" (NoMatch).
        let empty = Schema::try_regex("").expect("empty regex is valid");
        assert_eq!(empty.view(), SchemaView::Regex(""));

        let digits = Schema::try_regex(r"[0-9]+").expect("digits regex is valid");
        assert_eq!(digits.view(), SchemaView::Regex(r"[0-9]+"));

        let comment_ok =
            Schema::try_regex("(?x)a # comment\n").expect("newline-terminated comment is valid");
        assert_eq!(comment_ok.view(), SchemaView::Regex("(?x)a # comment\n"));

        // Syntactically valid uninhabited pattern is accepted by try_regex.
        let uninhabited = Schema::try_regex(r"\b\B").expect("syntactically valid uninhabited");
        assert_eq!(uninhabited.view(), SchemaView::Regex(r"\b\B"));

        // Malformed standalone, group-breakout, unterminated (?x) comment, and size overflow.
        assert_eq!(Schema::try_regex("("), Err(PatternError::InvalidPattern));
        assert_eq!(
            Schema::try_regex("a)(?:b"),
            Err(PatternError::InvalidPattern),
        );
        assert_eq!(
            Schema::try_regex("(?x)a # comment"),
            Err(PatternError::InvalidPattern),
        );
        assert_eq!(
            Schema::try_regex("a{1000}{1000}{1000}"),
            Err(PatternError::InvalidPattern),
        );

        // Malformed handwritten `RegexPattern` cannot forge an unvalidated
        // `SchemaView::Regex` via `SchemaRule::schema()`.
        assert_eq!(
            <Pattern<HandwrittenUnclosed> as SchemaRule<String>>::schema(),
            Schema::empty(),
        );
        assert_eq!(
            <Pattern<HandwrittenGroupBreakout> as SchemaRule<String>>::schema(),
            Schema::empty(),
        );
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn sample_regex_probe_returns_matching_witness_or_none() {
        use super::{matches_anchored_pattern, sample_regex_probe};

        let sample = sample_regex_probe(r"^[A-Z]+$").expect("valid generatable regex");
        assert!(matches_anchored_pattern(r"^[A-Z]+$", &sample));
        assert_eq!(sample_regex_probe(r"\b\B"), None);
        assert_eq!(sample_regex_probe("("), None);
    }

    #[test]
    fn pure_filter_and_transformer_compositions_work() {
        let trimmed: Refined<String, Trim<Digits>> =
            Refined::try_new(String::from("  42 \t")).expect("trim then match");
        assert_eq!(trimmed.as_inner(), "42");

        let lowered: Refined<String, AsciiLowercase<LowerLetters>> =
            Refined::try_new(String::from("Hello")).expect("lowercase then match");
        assert_eq!(lowered.as_inner(), "hello");

        let uppered: Refined<String, AsciiUppercase<UpperLetters>> =
            Refined::try_new(String::from("Hello")).expect("uppercase then match");
        assert_eq!(uppered.as_inner(), "HELLO");

        let both: Refined<&str, And<LowerLetters, Scheme>> =
            Refined::try_new("https").expect("conjunction");
        assert_eq!(*both.as_inner(), "https");

        let either: Refined<&str, Or<Digits, Scheme>> =
            Refined::try_new("http").expect("disjunction");
        assert_eq!(*either.as_inner(), "http");
    }

    #[test]
    fn pattern_error_display_source_verified_clone_and_eq() {
        assert_eq!(
            PatternError::NoMatch.to_string(),
            "input does not match the required pattern",
        );
        assert_eq!(
            PatternError::InvalidPattern.to_string(),
            "pattern is not a valid anchored regular expression",
        );
        let dyn_no_match: &dyn core::error::Error = &PatternError::NoMatch;
        let dyn_invalid: &dyn core::error::Error = &PatternError::InvalidPattern;
        assert!(dyn_no_match.source().is_none());
        assert!(dyn_invalid.source().is_none());

        assert_eq!(
            PatternError::NoMatch.verified_clone(),
            PatternError::NoMatch
        );
        assert_eq!(
            PatternError::InvalidPattern.verified_clone(),
            PatternError::InvalidPattern,
        );
        assert!(PatternError::NoMatch.verified_eq(&PatternError::NoMatch));
        assert!(PatternError::InvalidPattern.verified_eq(&PatternError::InvalidPattern));
        assert!(!PatternError::NoMatch.verified_eq(&PatternError::InvalidPattern));
        assert!(!PatternError::InvalidPattern.verified_eq(&PatternError::NoMatch));
    }

    #[cfg(feature = "serde")]
    #[test]
    fn serde_round_trips_and_gates_valid_invalid_and_borrowed_carriers() {
        const {
            assert!(
                <Name as crate::boundary::serde::DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
            );
            assert!(
                !<Name as crate::boundary::serde::DeserializeRule<'_, String>>::HAS_STREAMING_CAP
            );
        }

        let ok: Refined<String, Name> =
            serde_json::from_str(r#""A-Bc-De""#).expect("valid pattern deserializes");
        assert_eq!(ok.as_inner(), "A-Bc-De");
        assert_eq!(
            serde_json::to_string(&ok).expect("serialize"),
            r#""A-Bc-De""#
        );

        let borrowed: Refined<&str, Digits> =
            serde_json::from_str(r#""9876""#).expect("zero-copy borrowed deserialize");
        assert_eq!(*borrowed.as_inner(), "9876");

        let err = serde_json::from_str::<Refined<String, Name>>(r#""abc""#)
            .expect_err("non-matching rejected");
        assert!(
            err.to_string()
                .contains("input does not match the required pattern"),
        );

        let invalid_err =
            serde_json::from_str::<Refined<String, Pattern<HandwrittenUnclosed>>>(r#""abc""#)
                .expect_err("malformed handwritten pattern rejected without panic");
        assert!(
            invalid_err
                .to_string()
                .contains("pattern is not a valid anchored regular expression"),
        );
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn strip_outer_anchors_handles_real_and_escaped_anchors() {
        use super::strip_outer_anchors;

        let cases = [
            (r"^abc$", "abc"),
            (r"\A[a-z]+\z", "[a-z]+"),
            (r"\Aabc", "abc"),
            (r"abc\z", "abc"),
            (r"\A\z", ""),
            (r"\\Aabc", r"\\Aabc"),
            (r"[0-9]+\$", r"[0-9]+\$"),
            (r"a\\$", r"a\\"),
            (r"a\\\$", r"a\\\$"),
            (r"foo\\z", r"foo\\z"),
            (r"foo\\\z", r"foo\\"),
            (r"foo\\\\z", r"foo\\\\z"),
            (r"\^a", r"\^a"),
            (r"(?m)^abc$", "(?m)^abc"),
            (r"abc", "abc"),
            ("", ""),
            ("a", "a"),
            (r"\", r"\"),
            ("^", ""),
            (r"\A", ""),
            ("z", "z"),
            (r"a\x", r"a\x"),
            ("$", ""),
            ("^$", ""),
            (r"\$", r"\$"),
            (r"\\$", r"\\"),
            (r"\z", ""),
            (r"\\z", r"\\z"),
            (r"\\\z", r"\\"),
        ];
        for (input, expected) in cases {
            assert_eq!(strip_outer_anchors(input), expected, "input={input:?}");
        }
    }

    #[cfg(feature = "proptest")]
    #[test]
    #[should_panic(expected = "pattern must be inhabited and generatable")]
    fn arbitrary_inline_flag_prefixed_anchor_fails_loudly() {
        let _strat =
            <Multiline as crate::boundary::proptest::ArbitraryRule<String>>::arbitrary_strategy();
    }

    #[cfg(feature = "proptest")]
    #[test]
    #[should_panic(expected = "pattern must be inhabited and generatable")]
    fn arbitrary_uninhabited_word_boundary_fails_loudly() {
        let _strat = <UninhabitedWordBoundary as crate::boundary::proptest::ArbitraryRule<
            String,
        >>::arbitrary_strategy();
    }

    #[cfg(feature = "proptest")]
    #[test]
    #[should_panic(expected = "options.is_empty")]
    fn arbitrary_uninhabited_empty_class_fails_loudly() {
        let _strat = <UninhabitedEmptyClass as crate::boundary::proptest::ArbitraryRule<
            String,
        >>::arbitrary_strategy();
    }

    #[cfg(feature = "proptest")]
    #[test]
    #[should_panic(expected = "pattern must be inhabited and generatable")]
    fn arbitrary_interior_anchors_fail_loudly() {
        let _strat = <InteriorAnchors as crate::boundary::proptest::ArbitraryRule<
            String,
        >>::arbitrary_strategy();
    }

    #[cfg(feature = "proptest")]
    #[test]
    #[should_panic(expected = "Pattern::arbitrary_strategy requires a valid anchored regex")]
    fn arbitrary_malformed_handwritten_pattern_fails_loudly_at_construction() {
        // `(?x)x #tail` parses standalone under `string_regex` if unchecked, so
        // this proves `cached_regex` rejects malformed anchored patterns up front.
        let _strat =
            <Pattern<HandwrittenTrailingComment> as crate::boundary::proptest::ArbitraryRule<
                String,
            >>::arbitrary_strategy();
    }

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        #[test]
        fn arbitrary_name_and_owned_carriers_are_admissible(
            owned in proptest::arbitrary::any::<Refined<String, Name>>(),
            boxed in proptest::arbitrary::any::<Refined<Box<str>, Digits>>(),
            cow in proptest::arbitrary::any::<Refined<Cow<'static, str>, EscapedDollar>>(),
            exact in <Exact as crate::boundary::proptest::ArbitraryRule<String>>::arbitrary_strategy(),
            escaped_z in proptest::arbitrary::any::<Refined<String, EscapedZ>>(),
            escaped_bs_z in proptest::arbitrary::any::<Refined<String, EscapedBackslashZAnchor>>(),
        ) {
            let again_owned = Refined::<String, Name>::try_new(owned.as_inner().clone())
                .expect("generated Name must round-trip");
            proptest::prop_assert_eq!(again_owned.as_inner(), owned.as_inner());

            let again_boxed = Refined::<Box<str>, Digits>::try_new(boxed.as_inner().clone())
                .expect("generated Digits must round-trip");
            proptest::prop_assert_eq!(again_boxed.as_inner(), boxed.as_inner());

            proptest::prop_assert!(cow.as_inner().ends_with('$'));
            let again_cow =
                Refined::<Cow<'static, str>, EscapedDollar>::try_new(cow.as_inner().clone())
                    .expect("generated EscapedDollar must round-trip");
            proptest::prop_assert_eq!(again_cow.as_inner(), cow.as_inner());

            let refined_exact = Refined::<String, Exact>::try_new(exact.clone())
                .expect("generated Exact must satisfy \\A[a-z]+\\z");
            proptest::prop_assert_eq!(refined_exact.as_inner(), &exact);

            proptest::prop_assert_eq!(escaped_z.as_inner(), r"foo\z");
            proptest::prop_assert_eq!(escaped_bs_z.as_inner(), r"foo\");
        }
    }
}
