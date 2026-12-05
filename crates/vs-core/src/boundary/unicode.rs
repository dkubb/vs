//! Layer 4 quarantined Unicode general-category boundary (`ARC-L4-02`,
//! `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-03`, `VS-SCH-01`, `VS-SCH-02`,
//! `VS-TCB-01`).
//!
//! Provides [`PrintableChar`] backed by `unicode-general-category` (Unicode
//! 16.0.0) and re-exports Layer 1's dependency-free [`PrintableLine`] and
//! [`PrintableMultiline`] predicates (`ARC-L1-02`, `ARC-MIG-01`).
//!
//! ## Trust boundary (`VS-TCB-01`)
//!
//! - **Verified outside the TCB:** 7-bit ASCII classification (`c <= '\u{7F}'`,
//!   admitting `' '..='~'` and rejecting C0 controls `U+0000..=U+001F` and DEL
//!   `U+007F`), axiom-free proofs of [`CharStableUnderAsciiLowercase`] and
//!   [`CharStableUnderAsciiUppercase`], and all [`crate::primitive::EachChar`] /
//!   [`crate::primitive::FirstChar`] / transformer laws above
//!   [`CharPredicate`].
//! - **Quarantined Layer 4 TCB:** non-ASCII Unicode General Category lookup
//!   (`spec_non_ascii_unicode_printable` / `is_non_ascii_printable` delegating
//!   to `unicode_general_category::get_general_category`) and `proptest`
//!   [`crate::boundary::proptest::ArbitraryChar`] generation.
//! - **Opaque schema policy (`VS-SCH-01`):** [`PrintableChar`] deliberately
//!   omits [`crate::SchemaChar`] because Unicode General Category tables are
//!   versioned external data rather than a static Layer 2 [`crate::CharSet`].
//!   [`crate::admitted_set!`] falls back cleanly to
//!   `"opaque (hand-written refine)"` for `EachChar<PrintableChar>` and
//!   `FirstChar<PrintableChar>`.
//! - **Whitespace policy:** [`PrintableChar`] admits `SpaceSeparator` (`Zs`,
//!   including `' '`, `U+00A0`, and `U+3000`) and therefore deliberately omits
//!   [`crate::primitive::RejectsTrimWhitespace`].
//! - **Single audited construction point:** zero `Refined::from_proven` calls
//!   exist in this module; every `serde` and `proptest` path converges on
//!   [`crate::Refined::try_new`].

use crate::primitive::string::{
    CharPredicate, CharStableUnderAsciiLowercase, CharStableUnderAsciiUppercase,
};
use unicode_general_category::{GeneralCategory, get_general_category};
use vstd::prelude::*;

pub use crate::primitive::string::{PrintableLine, PrintableMultiline};

verus! {

/// Uninterpreted Layer 4 TCB predicate for non-ASCII Unicode scalars
/// (`c > '\u{7F}'`), backed by `unicode_general_category::get_general_category`
/// (`VS-TCB-01`, `ARC-L4-02`).
pub uninterp spec fn spec_non_ascii_unicode_printable(c: char) -> bool;

/// Exact Layer 4 specification for [`PrintableChar`] (`ARC-L4-02`, `VS-TCB-01`).
///
/// - For 7-bit ASCII (`c <= '\u{7F}'`), printable holds iff
///   `' ' <= c && c <= '~'` (exact Unicode `Cc` exclusion on ASCII), verified
///   directly in Z3 with zero axioms.
/// - For non-ASCII scalars (`c > '\u{7F}'`), delegates to the uninterpreted
///   Layer 4 TCB predicate [`spec_non_ascii_unicode_printable`].
pub open spec fn spec_unicode_printable(c: char) -> bool {
    if c <= '\u{7F}' {
        ' ' <= c && c <= '~'
    } else {
        spec_non_ascii_unicode_printable(c)
    }
}

/// Layer 4 TCB bridge querying `unicode-general-category` for non-ASCII
/// scalars (`VS-TCB-01`).
#[verifier::external_body]
#[inline]
fn is_non_ascii_printable(c: char) -> (ok: bool)
    requires
        c > '\u{7F}',
    ensures
        ok == spec_non_ascii_unicode_printable(c),
{
    is_non_ascii_printable_runtime(c)
}

/// Predicate: Unicode General Category printable character (`ARC-L4-02`,
/// `VS-PRIM-03`, `VS-TCB-01`).
///
/// Admits every Unicode scalar except the seven non-printable general
/// categories:
///
/// - **Control** (`Cc`) — C0 (`U+0000..=U+001F`), DEL (`U+007F`), and C1
///   (`U+0080..=U+009F`);
/// - **Format** (`Cf`) — invisible formatting controls such as soft hyphen
///   (`U+00AD`), zero-width joiner (`U+200D`), directional marks (`U+200E`,
///   `U+200F`), word joiner (`U+2060`), and BOM (`U+FEFF`);
/// - **Surrogate** (`Cs`) — already unrepresentable by Rust `char`, rejected
///   defensively in category classification;
/// - **Private Use** (`Co`) — `U+E000..=U+F8FF`, `U+F0000..=U+FFFFD`, and
///   `U+100000..=U+10FFFD`;
/// - **Unassigned** (`Cn`) — reserved / unassigned code points;
/// - **Line Separator** (`Zl`) — `U+2028`;
/// - **Paragraph Separator** (`Zp`) — `U+2029`.
///
/// All remaining 23 categories — letters (`L*`), combining/spacing marks
/// (`M*`), numbers (`N*`), punctuation (`P*`), symbols (`S*`), and space
/// separators (`Zs`, including ASCII `' '`, `U+00A0`, and `U+3000`) — are
/// admitted.
///
/// Compare against the dependency-free Layer 1 predicates:
///
/// - [`crate::primitive::NonControl`] rejects only `Cc`.
/// - [`PrintableLine`] rejects `Cc` plus six hardcoded format characters
///   (`U+00AD`, `U+200B`, `U+200C`, `U+200D`, `U+2060`, `U+FEFF`) and provides
///   a verified [`crate::SchemaChar`], but admits other `Cf`/`Co`/`Cn`/`Zl`/
///   `Zp` scalars (such as `U+200E` or `U+2028`).
/// - [`PrintableMultiline`] admits `'\n'` in addition to [`PrintableLine`].
/// - `PrintableChar` enforces full Unicode General Category classification
///   behind the `unicode` feature and deliberately omits [`crate::SchemaChar`].
///
/// # Examples
///
/// ```
/// use vs_core::primitive::{EachChar, StringError};
/// use vs_core::{PrintableChar, Refined};
///
/// // Admit: letters, punctuation, spaces, accented Latin, CJK, and emoji.
/// let ok: Refined<String, EachChar<PrintableChar>> =
///     Refined::try_new(String::from("Café résumé 漢字 🦀")).unwrap();
/// assert_eq!(ok.as_inner(), "Café résumé 漢字 🦀");
///
/// // Reject: U+200E (LEFT-TO-RIGHT MARK) is in Format (Cf).
/// let err = Refined::<String, EachChar<PrintableChar>>::try_new(String::from("a\u{200E}b"))
///     .unwrap_err();
/// assert_eq!(err, StringError::BadChar { offset: 1 });
/// ```
pub struct PrintableChar;

impl CharPredicate for PrintableChar {
    open spec fn spec_matches(c: char) -> bool {
        spec_unicode_printable(c)
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        if c <= '\u{7F}' {
            ' ' <= c && c <= '~'
        } else {
            is_non_ascii_printable(c)
        }
    }
}

impl CharStableUnderAsciiLowercase for PrintableChar {
    proof fn lemma_char_stable_under_ascii_lowercase(_c: char) {
    }
}

impl CharStableUnderAsciiUppercase for PrintableChar {
    proof fn lemma_char_stable_under_ascii_uppercase(_c: char) {
    }
}

} // verus!
// ─── Outside-Verus Layer 4 TCB Classification & Proptest Generator ──────────
/// Fail-closed Unicode General Category allowlist for [`PrintableChar`].
///
/// `unicode_general_category::GeneralCategory` is `#[non_exhaustive]`; using
/// an explicit 23-variant printable allowlist (all letters `L*`, marks `M*`,
/// numbers `N*`, punctuation `P*`, symbols `S*`, and `SpaceSeparator` `Zs`)
/// rejects all 7 excluded categories (`Cc`, `Cf`, `Cs`, `Co`, `Cn`, `Zl`, `Zp`)
/// and fails closed on any future unknown variant without introducing an
/// unreachable wildcard branch.
#[inline]
const fn is_printable_category(category: GeneralCategory) -> bool {
    matches!(
        category,
        GeneralCategory::ClosePunctuation
            | GeneralCategory::ConnectorPunctuation
            | GeneralCategory::CurrencySymbol
            | GeneralCategory::DashPunctuation
            | GeneralCategory::DecimalNumber
            | GeneralCategory::EnclosingMark
            | GeneralCategory::FinalPunctuation
            | GeneralCategory::InitialPunctuation
            | GeneralCategory::LetterNumber
            | GeneralCategory::LowercaseLetter
            | GeneralCategory::MathSymbol
            | GeneralCategory::ModifierLetter
            | GeneralCategory::ModifierSymbol
            | GeneralCategory::NonspacingMark
            | GeneralCategory::OpenPunctuation
            | GeneralCategory::OtherLetter
            | GeneralCategory::OtherNumber
            | GeneralCategory::OtherPunctuation
            | GeneralCategory::OtherSymbol
            | GeneralCategory::SpaceSeparator
            | GeneralCategory::SpacingMark
            | GeneralCategory::TitlecaseLetter
            | GeneralCategory::UppercaseLetter
    )
}

#[inline]
fn is_non_ascii_printable_runtime(ch: char) -> bool {
    is_printable_category(get_general_category(ch))
}

#[cfg(feature = "proptest")]
#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "matches the `Fn(&Self::Value) -> bool` signature `prop_filter` expects"
)]
fn char_is_printable(ch: &char) -> bool {
    <PrintableChar as CharPredicate>::test(*ch)
}

#[cfg(feature = "proptest")]
const CURATED_PRINTABLE_CHARS: &[char] = &[
    ' ',         // Zs (ASCII space)
    '!',         // Po (first ASCII graphic)
    '0',         // Nd
    'A',         // Lu
    'Z',         // Lu
    'a',         // Ll
    'z',         // Ll
    '~',         // Sm (last ASCII graphic)
    '\u{00A0}',  // Zs (NO-BREAK SPACE)
    '\u{00E9}',  // Ll ('é', Latin-1)
    '\u{03A9}',  // Lu ('Ω', Greek)
    '\u{20AC}',  // Sc ('€', Currency)
    '\u{2728}',  // So ('✨', BMP symbol/emoji)
    '\u{3000}',  // Zs (IDEOGRAPHIC SPACE)
    '\u{3042}',  // Lo ('あ', Hiragana)
    '\u{4E00}',  // Lo ('一', CJK Unified Ideographs)
    '\u{6F22}',  // Lo ('漢', CJK)
    '\u{D55C}',  // Lo ('한', Hangul)
    '\u{1F600}', // So ('😀', SMP emoji)
    '\u{1F980}', // So ('🦀', SMP emoji)
];

#[cfg(feature = "proptest")]
impl crate::boundary::proptest::ArbitraryChar for PrintableChar {
    #[inline]
    fn try_char_strategy() -> Option<proptest::strategy::BoxedStrategy<char>> {
        use proptest::prop_oneof;
        use proptest::strategy::Strategy as _;

        let curated = proptest::sample::select(CURATED_PRINTABLE_CHARS);
        let ascii = proptest::char::range(' ', '~');
        let general =
            proptest::char::any().prop_filter("printable Unicode scalar", char_is_printable);

        Some(
            prop_oneof![
                2 => curated,
                2 => ascii,
                4 => general,
            ]
            .boxed(),
        )
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "unit tests unwrap known-valid fixtures"
)]
mod tests {
    use super::{
        PrintableChar, PrintableLine, PrintableMultiline, is_non_ascii_printable_runtime,
        is_printable_category,
    };
    use crate::admitted_set;
    use crate::algebra::schema::SchemaChar;
    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::Rule as _;
    use crate::primitive::string::{
        CharPredicate, EachChar, FirstChar, LenChars, NonEmpty, StringError,
    };
    use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
    use alloc::borrow::Cow;
    use alloc::boxed::Box;
    use alloc::string::String;
    use core::any::TypeId;
    use unicode_general_category::{GeneralCategory, get_general_category};

    #[test]
    fn verified_ascii_fast_path_agrees_with_unicode_general_category_exhaustively() {
        for byte in 0_u8..=0x7F {
            let ch = char::from(byte);
            let via_rule = PrintableChar::test(ch);
            let via_table = is_printable_category(get_general_category(ch));
            let via_range = (' '..='~').contains(&ch);
            assert_eq!(via_rule, via_table, "ASCII mismatch at U+{byte:04X}");
            assert_eq!(via_rule, via_range, "ASCII range mismatch at U+{byte:04X}");
        }
    }

    #[test]
    fn category_policy_covers_all_thirty_unicode_general_categories() {
        let rejected = [
            GeneralCategory::Control,
            GeneralCategory::Format,
            GeneralCategory::LineSeparator,
            GeneralCategory::ParagraphSeparator,
            GeneralCategory::PrivateUse,
            GeneralCategory::Surrogate,
            GeneralCategory::Unassigned,
        ];
        for cat in rejected {
            assert!(
                !is_printable_category(cat),
                "category {cat:?} must be rejected"
            );
        }

        let admitted = [
            GeneralCategory::ClosePunctuation,
            GeneralCategory::ConnectorPunctuation,
            GeneralCategory::CurrencySymbol,
            GeneralCategory::DashPunctuation,
            GeneralCategory::DecimalNumber,
            GeneralCategory::EnclosingMark,
            GeneralCategory::FinalPunctuation,
            GeneralCategory::InitialPunctuation,
            GeneralCategory::LetterNumber,
            GeneralCategory::LowercaseLetter,
            GeneralCategory::MathSymbol,
            GeneralCategory::ModifierLetter,
            GeneralCategory::ModifierSymbol,
            GeneralCategory::NonspacingMark,
            GeneralCategory::OpenPunctuation,
            GeneralCategory::OtherLetter,
            GeneralCategory::OtherNumber,
            GeneralCategory::OtherPunctuation,
            GeneralCategory::OtherSymbol,
            GeneralCategory::SpaceSeparator,
            GeneralCategory::SpacingMark,
            GeneralCategory::TitlecaseLetter,
            GeneralCategory::UppercaseLetter,
        ];
        assert_eq!(rejected.len() + admitted.len(), 30);
        for cat in admitted {
            assert!(
                is_printable_category(cat),
                "category {cat:?} must be admitted"
            );
        }
    }

    #[test]
    fn printable_char_accepts_every_printable_category_and_rejects_every_reachable_excluded_category()
     {
        let admitted_samples: &[(char, GeneralCategory)] = &[
            ('A', GeneralCategory::UppercaseLetter),
            ('a', GeneralCategory::LowercaseLetter),
            ('é', GeneralCategory::LowercaseLetter),
            ('\u{01C5}', GeneralCategory::TitlecaseLetter), // ǅ
            ('\u{02B0}', GeneralCategory::ModifierLetter),  // ʰ
            ('漢', GeneralCategory::OtherLetter),
            ('\u{0301}', GeneralCategory::NonspacingMark), // combining acute
            ('\u{0903}', GeneralCategory::SpacingMark),    // Devanagari visarga
            ('\u{20DD}', GeneralCategory::EnclosingMark),  // combining enclosing circle
            ('0', GeneralCategory::DecimalNumber),
            ('\u{2160}', GeneralCategory::LetterNumber), // Ⅰ
            ('\u{00B2}', GeneralCategory::OtherNumber),  // ²
            ('_', GeneralCategory::ConnectorPunctuation),
            ('-', GeneralCategory::DashPunctuation),
            ('(', GeneralCategory::OpenPunctuation),
            (')', GeneralCategory::ClosePunctuation),
            ('\u{00AB}', GeneralCategory::InitialPunctuation), // «
            ('\u{00BB}', GeneralCategory::FinalPunctuation),   // »
            ('.', GeneralCategory::OtherPunctuation),
            ('+', GeneralCategory::MathSymbol),
            ('€', GeneralCategory::CurrencySymbol),
            ('^', GeneralCategory::ModifierSymbol),
            ('🦀', GeneralCategory::OtherSymbol),
            (' ', GeneralCategory::SpaceSeparator),
            ('\u{00A0}', GeneralCategory::SpaceSeparator),
            ('\u{3000}', GeneralCategory::SpaceSeparator),
        ];
        for &(ch, expected_cat) in admitted_samples {
            assert_eq!(get_general_category(ch), expected_cat, "fixture {ch:?}");
            assert!(
                PrintableChar::test(ch),
                "expected {ch:?} ({expected_cat:?}) to be printable"
            );
        }

        let rejected_samples: &[(char, GeneralCategory)] = &[
            ('\0', GeneralCategory::Control),
            ('\t', GeneralCategory::Control),
            ('\n', GeneralCategory::Control),
            ('\r', GeneralCategory::Control),
            ('\u{007F}', GeneralCategory::Control),
            ('\u{0080}', GeneralCategory::Control),
            ('\u{009F}', GeneralCategory::Control),
            ('\u{00AD}', GeneralCategory::Format),
            ('\u{200B}', GeneralCategory::Format),
            ('\u{200D}', GeneralCategory::Format),
            ('\u{200E}', GeneralCategory::Format),
            ('\u{2060}', GeneralCategory::Format),
            ('\u{FEFF}', GeneralCategory::Format),
            ('\u{E000}', GeneralCategory::PrivateUse),
            ('\u{F8FF}', GeneralCategory::PrivateUse),
            ('\u{100000}', GeneralCategory::PrivateUse),
            ('\u{0378}', GeneralCategory::Unassigned),
            ('\u{10FFFF}', GeneralCategory::Unassigned),
            ('\u{2028}', GeneralCategory::LineSeparator),
            ('\u{2029}', GeneralCategory::ParagraphSeparator),
        ];
        for &(ch, expected_cat) in rejected_samples {
            assert_eq!(get_general_category(ch), expected_cat, "fixture {ch:?}");
            assert!(
                !PrintableChar::test(ch),
                "expected {ch:?} ({expected_cat:?}) to be rejected"
            );
        }
        assert!(is_non_ascii_printable_runtime('é'));
        assert!(!is_non_ascii_printable_runtime('\u{200E}'));
    }

    #[test]
    fn each_char_and_first_char_work_across_all_str_carriers_with_exact_utf8_offsets() {
        let sample = "Hello, Café résumé 漢字 🦀!";
        let owned: Refined<String, EachChar<PrintableChar>> =
            Refined::try_new(String::from(sample)).unwrap();
        assert_eq!(owned.as_inner(), sample);

        let borrowed: Refined<&str, EachChar<PrintableChar>> = Refined::try_new(sample).unwrap();
        assert_eq!(*borrowed.as_inner(), sample);

        let boxed: Refined<Box<str>, EachChar<PrintableChar>> =
            Refined::try_new(Box::<str>::from(sample)).unwrap();
        assert_eq!(boxed.as_inner().as_ref(), sample);

        let cow: Refined<Cow<'_, str>, EachChar<PrintableChar>> =
            Refined::try_new(Cow::Borrowed(sample)).unwrap();
        assert_eq!(cow.as_inner().as_ref(), sample);

        // 'é' is 2 UTF-8 bytes, so the trailing LRM (U+200E) fails at byte offset 2.
        assert_eq!(
            Refined::<&str, EachChar<PrintableChar>>::try_new("é\u{200E}x"),
            Err(StringError::BadChar { offset: 2 }),
        );
        // '🦀' is 4 UTF-8 bytes, so U+2028 fails at byte offset 4.
        assert_eq!(
            Refined::<&str, EachChar<PrintableChar>>::try_new("🦀\u{2028}"),
            Err(StringError::BadChar { offset: 4 }),
        );
        // FirstChar rejects leading non-printable and accepts leading printable.
        assert_eq!(
            *Refined::<&str, FirstChar<PrintableChar>>::try_new("🦀\t")
                .unwrap()
                .as_inner(),
            "🦀\t",
        );
        assert_eq!(
            Refined::<&str, FirstChar<PrintableChar>>::try_new("\u{2029}ok"),
            Err(StringError::BadFirstChar),
        );
    }

    #[test]
    fn printable_char_deliberately_omits_schema_char_and_falls_back_to_opaque() {
        assert_eq!(
            admitted_set!(String, EachChar<PrintableChar>),
            "opaque (hand-written refine)",
        );
        assert_eq!(
            admitted_set!(String, FirstChar<PrintableChar>),
            "opaque (hand-written refine)",
        );
        assert_eq!(
            admitted_set!(String, And<LenChars<1, 64>, EachChar<PrintableChar>>),
            "opaque (hand-written refine)",
        );
    }

    #[test]
    fn reexported_layer1_printable_line_and_multiline_preserve_identity_and_schema_char() {
        assert_eq!(
            TypeId::of::<PrintableLine>(),
            TypeId::of::<crate::primitive::PrintableLine>(),
        );
        assert_eq!(
            TypeId::of::<PrintableMultiline>(),
            TypeId::of::<crate::primitive::PrintableMultiline>(),
        );

        let line_cs = PrintableLine::char_set().expect("PrintableLine has non-empty CharSet");
        let multi_cs =
            PrintableMultiline::char_set().expect("PrintableMultiline has non-empty CharSet");

        assert!(!line_cs.contains('\n'));
        assert!(multi_cs.contains('\n'));
        assert!(line_cs.contains(' '));
        assert!(!line_cs.contains('\u{200D}'));
        assert!(line_cs.contains('\u{200E}')); // dep-free PrintableLine admits LRM
        assert!(!PrintableChar::test('\u{200E}')); // full PrintableChar rejects LRM
        assert!(line_cs.contains('\u{2028}'));
        assert!(!PrintableChar::test('\u{2028}'));
        assert!(line_cs.contains('\u{E000}'));
        assert!(!PrintableChar::test('\u{E000}'));

        assert_ne!(
            admitted_set!(String, EachChar<PrintableLine>),
            "opaque (hand-written refine)",
        );
        assert_ne!(
            admitted_set!(String, EachChar<PrintableMultiline>),
            "opaque (hand-written refine)",
        );
    }

    #[test]
    fn printable_char_composes_with_trim_and_ascii_case_transformers() {
        type NormalizedPrintable = Trim<AsciiLowercase<And<NonEmpty, EachChar<PrintableChar>>>>;

        let trimmed: Refined<String, Trim<EachChar<PrintableChar>>> =
            Refined::try_new(String::from("  Café 🦀 \t")).unwrap();
        assert_eq!(trimmed.as_inner(), "Café 🦀");

        let lowered: Refined<String, AsciiLowercase<EachChar<PrintableChar>>> =
            Refined::try_new(String::from("Hello Éclair 漢字")).unwrap();
        assert_eq!(lowered.as_inner(), "hello Éclair 漢字");

        let uppered: Refined<String, AsciiUppercase<EachChar<PrintableChar>>> =
            Refined::try_new(String::from("Hello Café 漢字")).unwrap();
        assert_eq!(uppered.as_inner(), "HELLO CAFé 漢字");

        let stacked: Refined<String, NormalizedPrintable> =
            Refined::try_new(String::from("  RUST 🦀  ")).unwrap();
        assert_eq!(stacked.as_inner(), "rust 🦀");

        assert_eq!(
            Refined::<String, Trim<EachChar<PrintableChar>>>::try_new(String::from(
                "  a\u{200E}b  "
            )),
            Err(StringError::BadChar { offset: 1 }),
        );
        assert!(EachChar::<PrintableChar>::accepts("Café 🦀"));
    }

    #[cfg(feature = "serde")]
    #[test]
    fn serde_round_trips_and_gates_printable_char_rules() {
        use alloc::string::ToString as _;

        let owned: Refined<String, EachChar<PrintableChar>> =
            serde_json::from_str(r#""Café 漢字 🦀""#).unwrap();
        assert_eq!(owned.as_inner(), "Café 漢字 🦀");
        assert_eq!(serde_json::to_string(&owned).unwrap(), r#""Café 漢字 🦀""#);

        let borrowed: Refined<&str, EachChar<PrintableChar>> =
            serde_json::from_str(r#""Hello world""#).unwrap();
        assert_eq!(*borrowed.as_inner(), "Hello world");

        let bad_format =
            serde_json::from_str::<Refined<String, EachChar<PrintableChar>>>("\"a\\u200Eb\"")
                .unwrap_err();
        assert!(bad_format.to_string().contains("byte offset 1"));

        let bad_pua =
            serde_json::from_str::<Refined<String, EachChar<PrintableChar>>>("\"a\\uE000b\"")
                .unwrap_err();
        assert!(bad_pua.to_string().contains("byte offset 1"));

        let bad_ls =
            serde_json::from_str::<Refined<String, EachChar<PrintableChar>>>("\"a\\u2028b\"")
                .unwrap_err();
        assert!(bad_ls.to_string().contains("byte offset 1"));
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn arbitrary_char_cross_check_and_non_vacuous_diversity() {
        use super::CURATED_PRINTABLE_CHARS;
        use crate::boundary::proptest::ArbitraryChar as _;
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        for &ch in CURATED_PRINTABLE_CHARS {
            assert!(
                PrintableChar::test(ch),
                "curated sample {ch:?} must be printable"
            );
        }

        let strat = PrintableChar::char_strategy();
        let mut runner = TestRunner::deterministic();
        let mut saw_ascii = false;
        let mut saw_space = false;
        let mut saw_bmp_non_ascii = false;
        let mut saw_cjk = false;
        let mut saw_emoji_smp = false;

        for _ in 0..512 {
            let ch = strat
                .new_tree(&mut runner)
                .expect("PrintableChar strategy must produce a value")
                .current();
            let scalar = u32::from(ch);
            let category = get_general_category(ch);
            assert!(
                PrintableChar::test(ch),
                "ArbitraryChar emitted non-printable scalar {ch:?} (U+{scalar:04X}, {category:?})",
            );
            if ch.is_ascii_graphic() {
                saw_ascii = true;
            }
            if category == GeneralCategory::SpaceSeparator {
                saw_space = true;
            }
            if ch > '\u{7F}' && ch <= '\u{FFFF}' {
                saw_bmp_non_ascii = true;
            }
            if ('\u{4E00}'..='\u{9FFF}').contains(&ch) {
                saw_cjk = true;
            }
            if scalar > 0xFFFF {
                saw_emoji_smp = true;
            }
        }

        assert!(saw_ascii, "expected ASCII samples");
        assert!(saw_space, "expected SpaceSeparator samples");
        assert!(saw_bmp_non_ascii, "expected non-ASCII BMP samples");
        assert!(saw_cjk, "expected CJK samples");
        assert!(saw_emoji_smp, "expected supplementary-plane emoji samples");
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn layer1_printable_line_and_multiline_pass_testing_schema_oracles() {
        use crate::boundary::testing::{
            assert_string_boundary_matrix, prop_string_schema_cross_check,
        };

        assert_string_boundary_matrix::<EachChar<PrintableLine>>();
        assert_string_boundary_matrix::<EachChar<PrintableMultiline>>();
        prop_string_schema_cross_check::<EachChar<PrintableLine>>();
        prop_string_schema_cross_check::<EachChar<PrintableMultiline>>();
    }

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        #[test]
        fn arbitrary_each_char_first_char_and_transformers_are_admissible(
            plain in proptest::arbitrary::any::<Refined<String, EachChar<PrintableChar>>>(),
            bounded in proptest::arbitrary::any::<Refined<String, And<LenChars<1, 32>, EachChar<PrintableChar>>>>(),
            reversed in proptest::arbitrary::any::<Refined<String, And<EachChar<PrintableChar>, LenChars<1, 32>>>>(),
            headed in proptest::arbitrary::any::<Refined<String, FirstChar<PrintableChar>>>(),
            trimmed in proptest::arbitrary::any::<Refined<String, Trim<EachChar<PrintableChar>>>>(),
            lowered in proptest::arbitrary::any::<Refined<String, AsciiLowercase<EachChar<PrintableChar>>>>(),
            uppered in proptest::arbitrary::any::<Refined<String, AsciiUppercase<EachChar<PrintableChar>>>>(),
        ) {
            proptest::prop_assert!(plain.as_inner().chars().all(PrintableChar::test));
            proptest::prop_assert!((1..=32).contains(&bounded.as_inner().chars().count()));
            proptest::prop_assert!(bounded.as_inner().chars().all(PrintableChar::test));
            proptest::prop_assert!((1..=32).contains(&reversed.as_inner().chars().count()));
            proptest::prop_assert!(reversed.as_inner().chars().all(PrintableChar::test));
            if let Some(first) = headed.as_inner().chars().next() {
                proptest::prop_assert!(PrintableChar::test(first));
            }
            proptest::prop_assert_eq!(trimmed.as_inner().trim(), trimmed.as_inner().as_str());
            proptest::prop_assert!(trimmed.as_inner().chars().all(PrintableChar::test));
            proptest::prop_assert!(!lowered.as_inner().bytes().any(|b| b.is_ascii_uppercase()));
            proptest::prop_assert!(lowered.as_inner().chars().all(PrintableChar::test));
            proptest::prop_assert!(!uppered.as_inner().bytes().any(|b| b.is_ascii_lowercase()));
            proptest::prop_assert!(uppered.as_inner().chars().all(PrintableChar::test));
        }
    }
}
