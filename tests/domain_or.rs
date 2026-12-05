//! Domain disjunctions with `Or<L, R>` and `Any<TUPLE>` (`VS-API-01`,
//! `VS-CORE-01`, `VS-TEST-01`, `ARC-TEST-01`).
//!
//! Covers:
//! - Pure numeric unions (`BatchSize`: `1..=10` or `100..=1000`, excluding the
//!   inefficient intermediate gap `11..=99`).
//! - Multi-way `Any` unions (`QuotaTier`: `0`, `10..=50`, or `>= 100`).
//! - Pure + canonicalising branch unions (`FlexibleCode`: already-canonical
//!   short code OR trimmed-and-uppercased code) proving fixed-point idempotence.
//! - Flat domain error collapsing via `refinement!`, `admitted_set!`, and
//!   optional `serde` + `proptest` verification.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the disjunction API"
)]

use core::error::Error;
use vs::primitive::{
    AsciiAlphanumeric, AsciiDigit, AsciiUppercase as AsciiUpperChar, AtLeast, CharEither, EachChar,
    EqualTo, LenChars, NumericError, StringError, Within,
};
use vs::transform::{AsciiUppercase, Trim};
use vs::{And, Any, Or, Refined, admitted_set, refinement};

refinement! {
    /// Worker-pool batch size: small (`1..=10`) or large (`100..=1000`).
    ///
    /// The intermediate range (`11..=99`) is excluded deliberately; both arms
    /// report `NumericError::OutOfRange` for the same offending value so the
    /// flat domain error carries it once.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub BatchSize: u32, Or<Within<1, 10>, Within<100, 1000>>;
    impl Display;
    verified(Clone, Eq, Ord);

    /// Flat domain error for [`BatchSize`].
    #[derive(Clone, Copy)]
    error [NumericError; 2] => pub BatchSizeError {
        /// Value sits in neither `1..=10` nor `100..=1000`.
        [NumericError::OutOfRange { value }, NumericError::OutOfRange { .. }] => OutOfRange {
            /// Offending batch size.
            value: i128,
        }: "batch size {value} is not in 1..=10 or 100..=1000",
    }
}

refinement! {
    /// Three-way numeric union: disabled (`0`), standard (`10..=50`), or bulk (`>= 100`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub QuotaLimit: u32, Any<(EqualTo<0>, Within<10, 50>, AtLeast<100>)>;
    impl Display;

    /// Flat domain error for [`QuotaLimit`].
    #[derive(Clone, Copy)]
    error [NumericError; 3] => pub QuotaLimitError {
        /// Value falls outside all three admissible quota bands.
        [
            NumericError::OutOfRange { value },
            NumericError::OutOfRange { .. },
            NumericError::OutOfRange { .. },
        ] => InvalidBand {
            /// Offending quota value.
            value: i128,
        }: "quota {value} must be 0, in 10..=50, or at least 100",
    }
}

/// Pure + canonicalising disjunction: either already an uppercase 2..=6 char
/// alphanumeric code, or ASCII-uppercased into a 2..=6 char alphanumeric code.
type CanonicalShortCodeRule = Or<
    And<LenChars<2, 6>, EachChar<CharEither<AsciiUpperChar, AsciiDigit>>>,
    AsciiUppercase<And<LenChars<2, 6>, EachChar<AsciiAlphanumeric>>>,
>;

/// Pure + trimming disjunction: clean alphanumeric token or trimmed alphanumeric token.
type TrimmedTokenRule = Or<EachChar<AsciiAlphanumeric>, Trim<EachChar<AsciiAlphanumeric>>>;

refinement! {
    /// Short code admitted directly if already uppercase, or canonicalised by
    /// ASCII-uppercasing on the fallback branch.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub FlexibleCode: String, CanonicalShortCodeRule;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
}

refinement! {
    /// Alphanumeric token admitted directly or trimmed on the fallback branch.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub TrimmedToken: String, TrimmedTokenRule;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
}

#[test]
fn batch_size_admits_both_ranges_and_rejects_excluded_gap_with_flat_error() {
    assert_eq!(*BatchSize::try_new(1).unwrap().as_inner(), 1);
    assert_eq!(*BatchSize::try_new(10).unwrap().as_inner(), 10);
    assert_eq!(*BatchSize::try_new(100).unwrap().as_inner(), 100);
    assert_eq!(*BatchSize::try_new(1000).unwrap().as_inner(), 1000);

    let zero = BatchSize::try_new(0).unwrap_err();
    assert_eq!(zero, BatchSizeError::OutOfRange { value: 0 });
    let _: &dyn Error = &zero;
    assert_eq!(
        zero.to_string(),
        "batch size 0 is not in 1..=10 or 100..=1000"
    );

    assert_eq!(
        BatchSize::try_new(50),
        Err(BatchSizeError::OutOfRange { value: 50 }),
    );
    assert_eq!(
        BatchSize::try_new(1001),
        Err(BatchSizeError::OutOfRange { value: 1001 }),
    );
}

#[test]
fn quota_limit_three_way_any_enforces_all_bands() {
    assert_eq!(*QuotaLimit::try_new(0).unwrap().as_inner(), 0);
    assert_eq!(*QuotaLimit::try_new(10).unwrap().as_inner(), 10);
    assert_eq!(*QuotaLimit::try_new(50).unwrap().as_inner(), 50);
    assert_eq!(*QuotaLimit::try_new(100).unwrap().as_inner(), 100);
    assert_eq!(*QuotaLimit::try_new(9_999).unwrap().as_inner(), 9_999);

    assert_eq!(
        QuotaLimit::try_new(5),
        Err(QuotaLimitError::InvalidBand { value: 5 }),
    );
    assert_eq!(
        QuotaLimit::try_new(75),
        Err(QuotaLimitError::InvalidBand { value: 75 }),
    );
    assert_eq!(
        QuotaLimitError::InvalidBand { value: 75 }.to_string(),
        "quota 75 must be 0, in 10..=50, or at least 100",
    );
}

#[test]
fn pure_plus_canonicalising_or_branch_is_idempotent_and_reports_both_errors() {
    // Pure left branch admits already-uppercase alphanumeric input verbatim.
    let direct = FlexibleCode::try_from("AB12").unwrap();
    assert_eq!(direct.as_inner(), "AB12");

    // Lowercase input fails the left branch, then canonicalises via the right
    // branch (`AsciiUppercase<...>`).
    let mixed = FlexibleCode::try_from("ab12").unwrap();
    assert_eq!(mixed.as_inner(), "AB12");

    // Idempotence: re-refining the carried output stays identical.
    let re_refined = FlexibleCode::try_new(mixed.as_inner().clone()).unwrap();
    assert_eq!(re_refined, mixed);

    // Rejection surfaces ordered errors from both branches.
    let errs: [StringError; 2] = FlexibleCode::try_from("x").unwrap_err();
    assert_eq!(errs[0], StringError::CharCountOutOfRange { actual: 1 });
    assert_eq!(errs[1], StringError::CharCountOutOfRange { actual: 1 });

    // Pure + Trim branch union canonicalises padded input and stays idempotent.
    let trimmed = TrimmedToken::try_from("  abc123 \t").unwrap();
    assert_eq!(trimmed.as_inner(), "abc123");
    assert_eq!(
        TrimmedToken::try_new(trimmed.as_inner().clone()).unwrap(),
        trimmed,
    );
}

#[test]
fn admitted_set_renders_canonical_union_schemas() {
    assert_eq!(
        admitted_set!(u32, Or<Within<1, 10>, Within<100, 1000>>),
        "any of\n  int in 1..=10\n  int in 100..=1000",
    );
    assert_eq!(
        admitted_set!(u32, Any<(EqualTo<0>, Within<10, 50>, AtLeast<100>)>),
        "any of\n  int in 0..=0\n  int in 10..=50\n  int in 100..",
    );

    // Direct `Refined` carrier also reflects the union cleanly.
    let ok: Refined<u32, Or<Within<1, 10>, Within<100, 1000>>> = Refined::try_new(250).unwrap();
    assert_eq!(*ok.as_inner(), 250);
}

#[cfg(feature = "serde")]
#[test]
fn domain_or_types_round_trip_and_canonicalise_on_serde_ingress() {
    let batch = BatchSize::try_new(500).unwrap();
    let json = serde_json::to_string(&batch).unwrap();
    assert_eq!(json, "500");
    assert_eq!(serde_json::from_str::<BatchSize>(&json).unwrap(), batch);
    drop(serde_json::from_str::<BatchSize>("50").unwrap_err());

    let quota = QuotaLimit::try_new(25).unwrap();
    assert_eq!(
        serde_json::from_str::<QuotaLimit>(&serde_json::to_string(&quota).unwrap()).unwrap(),
        quota,
    );
    drop(serde_json::from_str::<QuotaLimit>("99").unwrap_err());

    // Canonicalising ingress stability: decode(encode(decode(r))) == decode(r).
    let decoded: FlexibleCode = serde_json::from_str(r#""xy9""#).unwrap();
    assert_eq!(decoded.as_inner(), "XY9");
    let encoded = serde_json::to_string(&decoded).unwrap();
    assert_eq!(encoded, r#""XY9""#);
    assert_eq!(
        serde_json::from_str::<FlexibleCode>(&encoded).unwrap(),
        decoded
    );
    drop(serde_json::from_str::<FlexibleCode>(r#""!""#).unwrap_err());

    let tok: TrimmedToken = serde_json::from_str(r#""  xy9  ""#).unwrap();
    assert_eq!(tok.as_inner(), "xy9");
    assert_eq!(serde_json::to_string(&tok).unwrap(), r#""xy9""#);
}

#[cfg(feature = "proptest")]
proptest::proptest! {
    #[test]
    fn domain_or_and_any_arbitrary_strategies_emit_only_admissible_values(
        batch in proptest::arbitrary::any::<BatchSize>(),
        quota in proptest::arbitrary::any::<QuotaLimit>(),
        code in proptest::arbitrary::any::<FlexibleCode>(),
        tok in proptest::arbitrary::any::<TrimmedToken>(),
    ) {
        let b = *batch.as_inner();
        proptest::prop_assert!((1..=10).contains(&b) || (100..=1000).contains(&b));

        let q = *quota.as_inner();
        proptest::prop_assert!(q == 0 || (10..=50).contains(&q) || q >= 100);

        let re_refined = FlexibleCode::try_new(code.as_inner().clone()).unwrap();
        proptest::prop_assert_eq!(re_refined, code);

        proptest::prop_assert_eq!(tok.as_inner(), tok.as_inner().trim());
    }
}
