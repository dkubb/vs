//! Layer 4 Unicode `PrintableChar` boundary and Layer 1
//! `PrintableLine`/`PrintableMultiline` re-exports (`L4-09`, `ARC-L4-02`,
//! `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-03`, `VS-SCH-01`, `VS-SCH-02`,
//! `VS-TCB-01`).

#![cfg(feature = "unicode")]
#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps assertions concise"
)]

use core::any::TypeId;
use std::borrow::Cow;

use vs::primitive::{
    BoundedLine, BoundedText, CharPredicate as _, EachChar, FirstChar, LenChars, NonEmpty,
    StringError,
};
use vs::transform::{AsciiLowercase, AsciiUppercase};
use vs::{
    And, PrintableChar, PrintableLine, PrintableMultiline, Refined, SchemaChar as _, Trim,
    admitted_set, refinement,
};

refinement! {
    /// Simple named domain type backed by `EachChar<PrintableChar>`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub PrintableNote: String, EachChar<PrintableChar>;
    impl Display;
}

refinement! {
    /// Bounded display name backed by `And<LenChars<1, 64>, EachChar<PrintableChar>>`
    /// with flat domain errors and verified residual arms.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub DisplayName: String, And<LenChars<1, 64>, EachChar<PrintableChar>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error for [`DisplayName`].
    error StringError => pub DisplayNameError {
        /// Display name length (in characters) is outside `1..=64`.
        StringError::CharCountOutOfRange { actual } => BadLen {
            /// Observed character count.
            actual: usize,
        }: "display name length {actual} not in 1..=64",
        /// Character at the given UTF-8 byte offset is not Unicode printable.
        StringError::BadChar { offset } => NonPrintable {
            /// UTF-8 byte offset of the offending character.
            offset: usize,
        }: "display name character at byte offset {offset} is not printable",
        unreachable StringError::Empty
            | StringError::ByteLenOutOfRange { .. }
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}

#[test]
fn printable_char_admits_diverse_unicode_and_rejects_excluded_categories() {
    let sample = "Hello, world! Café Ω € 漢字 한 🦀 \u{00A0}\u{3000}";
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

    // Every reachable excluded Unicode General Category is rejected with exact
    // UTF-8 byte offsets (note 'é' = 2 bytes, '🦀' = 4 bytes).
    let rejections = [
        ("a\tb", 1),        // Cc (Control)
        ("a\nb", 1),        // Cc (Control)
        ("a\u{0085}b", 1),  // Cc (C1 Control)
        ("a\u{200E}b", 1),  // Cf (Format, not in PrintableLine's hardcoded list)
        ("é\u{200D}b", 2),  // Cf (Format after 2-byte UTF-8 prefix)
        ("a\u{E000}b", 1),  // Co (PrivateUse)
        ("a\u{0378}b", 1),  // Cn (Unassigned)
        ("🦀\u{2028}b", 4), // Zl (LineSeparator after 4-byte UTF-8 prefix)
        ("a\u{2029}b", 1),  // Zp (ParagraphSeparator)
    ];
    for (input, expected_offset) in rejections {
        assert_eq!(
            Refined::<&str, EachChar<PrintableChar>>::try_new(input),
            Err(StringError::BadChar {
                offset: expected_offset
            }),
            "expected rejection for {input:?} at offset {expected_offset}",
        );
    }

    assert_eq!(
        *Refined::<&str, FirstChar<PrintableChar>>::try_new("🦀\n")
            .unwrap()
            .as_inner(),
        "🦀\n",
    );
    assert_eq!(
        Refined::<&str, FirstChar<PrintableChar>>::try_new("\u{2028}ok"),
        Err(StringError::BadFirstChar),
    );
}

#[test]
fn printable_char_is_opaque_and_composes_with_transformers_and_refinement_macro() {
    type NormalizedPrintable = Trim<AsciiLowercase<And<NonEmpty, EachChar<PrintableChar>>>>;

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

    let trimmed: Refined<String, Trim<EachChar<PrintableChar>>> =
        Refined::try_new(String::from("  Café 🦀  ")).unwrap();
    assert_eq!(trimmed.as_inner(), "Café 🦀");

    let lowered: Refined<String, AsciiLowercase<EachChar<PrintableChar>>> =
        Refined::try_new(String::from("Hello Éclair 漢字")).unwrap();
    assert_eq!(lowered.as_inner(), "hello Éclair 漢字");

    let uppered: Refined<String, AsciiUppercase<EachChar<PrintableChar>>> =
        Refined::try_new(String::from("Hello Café 漢字")).unwrap();
    assert_eq!(uppered.as_inner(), "HELLO CAFé 漢字");

    let normalized: Refined<String, NormalizedPrintable> =
        Refined::try_new(String::from("  HELLO 🦀  ")).unwrap();
    assert_eq!(normalized.as_inner(), "hello 🦀");

    let note = PrintableNote::try_new(String::from("Café 漢字 🦀")).unwrap();
    assert_eq!(note.to_string(), "Café 漢字 🦀");
    assert_eq!(
        PrintableNote::try_new(String::from("bad\u{200E}")),
        Err(StringError::BadChar { offset: 3 }),
    );

    let name = DisplayName::try_new(String::from("Ada Lovelace 🦀")).unwrap();
    assert_eq!(name.to_string(), "Ada Lovelace 🦀");
    assert_eq!(
        DisplayName::try_new(String::new()),
        Err(DisplayNameError::BadLen { actual: 0 }),
    );
    assert_eq!(
        DisplayName::try_new(String::from("é\u{2028}")),
        Err(DisplayNameError::NonPrintable { offset: 2 }),
    );
}

#[test]
fn layer1_printable_line_and_multiline_reexports_share_identity_and_schema_char() {
    assert_eq!(
        TypeId::of::<PrintableLine>(),
        TypeId::of::<vs::boundary::unicode::PrintableLine>(),
    );
    assert_eq!(
        TypeId::of::<PrintableLine>(),
        TypeId::of::<vs::primitive::PrintableLine>(),
    );
    assert_eq!(
        TypeId::of::<PrintableMultiline>(),
        TypeId::of::<vs::boundary::unicode::PrintableMultiline>(),
    );
    assert_eq!(
        TypeId::of::<PrintableMultiline>(),
        TypeId::of::<vs::primitive::PrintableMultiline>(),
    );

    // Layer 1 predicates retain verified SchemaChar + SchemaRule exactness.
    let line_cs = PrintableLine::char_set().expect("PrintableLine CharSet");
    let multi_cs = PrintableMultiline::char_set().expect("PrintableMultiline CharSet");
    assert!(!line_cs.contains('\n'));
    assert!(multi_cs.contains('\n'));
    assert!(line_cs.contains('\u{200E}'));
    assert!(!PrintableChar::test('\u{200E}'));

    assert!(!<EachChar<PrintableLine> as vs::SchemaRule<String>>::schema().is_empty());
    assert!(!<EachChar<PrintableMultiline> as vs::SchemaRule<String>>::schema().is_empty());
    assert!(!<BoundedLine<32> as vs::SchemaRule<String>>::schema().is_empty());
    assert!(!<BoundedText<64> as vs::SchemaRule<String>>::schema().is_empty());
    assert_ne!(
        admitted_set!(String, EachChar<PrintableLine>),
        "opaque (hand-written refine)",
    );
    assert_ne!(
        admitted_set!(String, EachChar<PrintableMultiline>),
        "opaque (hand-written refine)",
    );
}

#[cfg(feature = "serde")]
#[test]
fn serde_round_trips_and_rejects_non_printable_wire_inputs() {
    let raw_ok: Refined<String, EachChar<PrintableChar>> =
        serde_json::from_str(r#""Café 漢字 🦀""#).unwrap();
    assert_eq!(raw_ok.as_inner(), "Café 漢字 🦀");
    assert_eq!(serde_json::to_string(&raw_ok).unwrap(), r#""Café 漢字 🦀""#);

    let borrowed: Refined<&str, EachChar<PrintableChar>> =
        serde_json::from_str(r#""Hello world""#).unwrap();
    assert_eq!(*borrowed.as_inner(), "Hello world");

    let note: PrintableNote = serde_json::from_str(r#""Note ✨""#).unwrap();
    assert_eq!(serde_json::to_string(&note).unwrap(), r#""Note ✨""#);

    let name: DisplayName = serde_json::from_str(r#""Grace Hopper""#).unwrap();
    assert_eq!(serde_json::to_string(&name).unwrap(), r#""Grace Hopper""#);

    let err = serde_json::from_str::<DisplayName>("\"a\\u200Eb\"").unwrap_err();
    assert!(
        err.to_string()
            .contains("display name character at byte offset 1 is not printable"),
    );

    let err_empty = serde_json::from_str::<DisplayName>(r#""""#).unwrap_err();
    assert!(
        err_empty
            .to_string()
            .contains("display name length 0 not in 1..=64"),
    );

    let err_pua = serde_json::from_str::<Refined<String, EachChar<PrintableChar>>>("\"a\\uE000b\"")
        .unwrap_err();
    assert!(err_pua.to_string().contains("byte offset 1"));
}

#[cfg(feature = "proptest")]
#[test]
fn proptest_generators_cross_check_and_layer1_schema_oracles_agree() {
    use proptest::strategy::{Strategy as _, ValueTree as _};
    use proptest::test_runner::TestRunner;
    use vs::ArbitraryChar as _;
    use vs::testing::{assert_string_boundary_matrix, prop_string_schema_cross_check};

    // Cross-check `PrintableChar::char_strategy()` directly against executable
    // `PrintableChar::test` and confirm non-vacuous script/plane diversity.
    let strat = PrintableChar::char_strategy();
    let mut runner = TestRunner::deterministic();
    let mut saw_ascii = false;
    let mut saw_space = false;
    let mut saw_accented_or_bmp = false;
    let mut saw_cjk = false;
    let mut saw_emoji = false;

    for _ in 0..512 {
        let ch = strat.new_tree(&mut runner).unwrap().current();
        assert!(
            PrintableChar::test(ch),
            "generated non-printable scalar {ch:?}",
        );
        if ch.is_ascii_graphic() {
            saw_ascii = true;
        }
        if ch == ' ' || ch == '\u{00A0}' || ch == '\u{3000}' {
            saw_space = true;
        }
        if ch > '\u{7F}' && ch <= '\u{FFFF}' {
            saw_accented_or_bmp = true;
        }
        if ('\u{4E00}'..='\u{9FFF}').contains(&ch) {
            saw_cjk = true;
        }
        if u32::from(ch) > 0xFFFF {
            saw_emoji = true;
        }
    }
    assert!(saw_ascii);
    assert!(saw_space);
    assert!(saw_accented_or_bmp);
    assert!(saw_cjk);
    assert!(saw_emoji);

    // Explicit `testing` oracle cross-checks for Layer 1 re-exports.
    assert_string_boundary_matrix::<EachChar<PrintableLine>>();
    assert_string_boundary_matrix::<EachChar<PrintableMultiline>>();
    assert_string_boundary_matrix::<BoundedLine<32>>();
    assert_string_boundary_matrix::<BoundedText<64>>();
    prop_string_schema_cross_check::<EachChar<PrintableLine>>();
    prop_string_schema_cross_check::<EachChar<PrintableMultiline>>();
    prop_string_schema_cross_check::<BoundedLine<32>>();
    prop_string_schema_cross_check::<BoundedText<64>>();
}

#[cfg(feature = "proptest")]
proptest::proptest! {
    #[test]
    fn arbitrary_domain_types_and_printable_rules_round_trip(
        note in proptest::arbitrary::any::<PrintableNote>(),
        name in proptest::arbitrary::any::<DisplayName>(),
        trimmed in proptest::arbitrary::any::<Refined<String, Trim<EachChar<PrintableChar>>>>(),
        lowered in proptest::arbitrary::any::<Refined<String, AsciiLowercase<EachChar<PrintableChar>>>>(),
        uppered in proptest::arbitrary::any::<Refined<String, AsciiUppercase<EachChar<PrintableChar>>>>(),
    ) {
        proptest::prop_assert!(note.as_inner().chars().all(PrintableChar::test));
        let again_note = PrintableNote::try_new(note.as_inner().clone()).unwrap();
        proptest::prop_assert_eq!(again_note, note);

        proptest::prop_assert!((1..=64).contains(&name.as_inner().chars().count()));
        proptest::prop_assert!(name.as_inner().chars().all(PrintableChar::test));
        let again_name = DisplayName::try_new(name.as_inner().clone()).unwrap();
        proptest::prop_assert_eq!(again_name, name);

        proptest::prop_assert_eq!(trimmed.as_inner().trim(), trimmed.as_inner().as_str());
        proptest::prop_assert!(trimmed.as_inner().chars().all(PrintableChar::test));
        proptest::prop_assert!(!lowered.as_inner().bytes().any(|b| b.is_ascii_uppercase()));
        proptest::prop_assert!(lowered.as_inner().chars().all(PrintableChar::test));
        proptest::prop_assert!(!uppered.as_inner().bytes().any(|b| b.is_ascii_lowercase()));
        proptest::prop_assert!(uppered.as_inner().chars().all(PrintableChar::test));
    }
}
