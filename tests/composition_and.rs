//! `And<R1, R2>` and `All<TUPLE>`: sequential conjunction, whole-pipeline
//! idempotence, unconditional projection, and single-sided weakening
//! (`ARC-L1-05`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::primitive::{
    AllItems, AndCollection, AtLeast, AtMost, EachChar, FirstChar, IdentChar, IdentStart, LenChars,
    LenItems, NonEmpty, NumericError, StringError, Within,
};
use vs::transform::Trim;
use vs::{All, And, Refined, Rule};

type Ident = And<LenChars<1, 10>, EachChar<IdentChar>>;

#[test]
fn and_admits_when_both_sides_accept_and_returns_the_rules_shared_error() {
    type InRange = And<AtLeast<0>, AtMost<100>>;

    let ok: Refined<i32, InRange> = Refined::try_new(50).unwrap();
    assert_eq!(*ok.as_inner(), 50);

    let low = Refined::<i32, InRange>::try_new(-1).unwrap_err();
    assert_eq!(low, NumericError::OutOfRange { value: -1 });

    let high = Refined::<i32, InRange>::try_new(101).unwrap_err();
    assert_eq!(high, NumericError::OutOfRange { value: 101 });
}

#[test]
fn and_composes_string_length_and_character_predicate() {
    let id: Refined<String, Ident> = Refined::try_new("user_42".to_string()).unwrap();
    assert_eq!(id.as_inner(), "user_42");

    let admitted = <Ident as Rule<String>>::refine("u".to_string()).unwrap();
    assert_eq!(admitted, "u");
}

#[test]
fn and_projection_congruence_and_single_sided_weakening() {
    type TrimmedCode = And<Trim<NonEmpty>, LenChars<3, 3>>;

    // Pure congruence: weaken both operands simultaneously via `weaken()`.
    let tight: Refined<i32, And<Within<10, 20>, AtLeast<15>>> = Refined::try_new(18).unwrap();
    let wide: Refined<i32, And<Within<0, 100>, AtLeast<10>>> = tight.weaken();
    assert_eq!(*wide.as_inner(), 18);

    // Single-sided left weakening preserves a predicate-fixed right operand
    // (`EachChar<IdentChar>`) without needing an identity edge.
    let ident: Refined<String, And<LenChars<3, 8>, EachChar<IdentChar>>> =
        Refined::try_new("abc_1".to_string()).unwrap();
    let wider_len: Refined<String, And<LenChars<1, 16>, EachChar<IdentChar>>> = ident.weaken_left();
    let non_empty_ident: Refined<String, And<NonEmpty, EachChar<IdentChar>>> =
        wider_len.weaken_left();
    assert_eq!(non_empty_ident.as_inner(), "abc_1");

    // Canonicalising left operand + pure right operand supports unconditional
    // `project_left`, `project_right`, and `weaken_right`.
    let code: Refined<String, TrimmedCode> = Refined::try_new("  xyz  ".to_string()).unwrap();
    assert_eq!(code.as_inner(), "xyz");
    let left: Refined<String, Trim<NonEmpty>> = code.clone().project_left();
    let right: Refined<String, LenChars<3, 3>> = code.clone().project_right();
    let relaxed: Refined<String, And<Trim<NonEmpty>, LenChars<1, 8>>> = code.weaken_right();
    assert_eq!(left.as_inner(), "xyz");
    assert_eq!(right.as_inner(), "xyz");
    assert_eq!(relaxed.as_inner(), "xyz");

    // Heterogeneous `AndCollection` supports both `project_*` and single-sided
    // `weaken_left` / `weaken_right`.
    let nums: Refined<
        Vec<i32>,
        AndCollection<LenItems<1, 3>, AllItems<Within<10, 20>>, NumericError>,
    > = Refined::try_new(vec![12, 18]).unwrap();
    let nums_left: Refined<Vec<i32>, LenItems<1, 3>> = nums.clone().project_left();
    let nums_wide: Refined<
        Vec<i32>,
        AndCollection<LenItems<0, 8>, AllItems<Within<0, 100>>, NumericError>,
    > = nums.weaken_left().weaken_right();
    assert_eq!(nums_left.as_inner(), &[12, 18]);
    assert_eq!(nums_wide.as_inner(), &[12, 18]);
}

#[test]
fn n_ary_all_composes_three_string_rules_with_flat_error() {
    type StrictIdent = All<(LenChars<1, 10>, FirstChar<IdentStart>, EachChar<IdentChar>)>;

    let ok: Refined<String, StrictIdent> = Refined::try_new("foo_1".to_string()).unwrap();
    assert_eq!(ok.as_inner(), "foo_1");
    assert_eq!(
        Refined::<String, StrictIdent>::try_new("9foo".to_string()).unwrap_err(),
        StringError::BadFirstChar
    );
    assert_eq!(
        Refined::<String, StrictIdent>::try_new("foo-1".to_string()).unwrap_err(),
        StringError::BadChar { offset: 3 }
    );
}

#[test]
fn newtype_wraps_and_composition_with_a_flat_domain_enum() {
    #[derive(Debug, PartialEq, Eq)]
    enum LabelError {
        Length { actual: usize },
        BadChar { offset: usize },
    }

    #[derive(Debug)]
    struct Label(Refined<String, Ident>);

    impl Label {
        #[expect(
            clippy::unreachable,
            clippy::rest_pattern_accessible_field,
            reason = "pedagogical integration test matching residual StringError variants"
        )]
        fn try_new(raw: String) -> Result<Self, LabelError> {
            Refined::try_new(raw)
                .map(Self)
                .map_err(|err: StringError| match err {
                    StringError::CharCountOutOfRange { actual } => LabelError::Length { actual },
                    StringError::BadChar { offset } => LabelError::BadChar { offset },
                    StringError::ByteLenOutOfRange { .. }
                    | StringError::Empty
                    | StringError::BadFirstChar
                    | StringError::BadHexLength { .. } => {
                        unreachable!("composition emits only CharCountOutOfRange and BadChar")
                    }
                })
        }
    }

    let label = Label::try_new("ok_42".to_string()).unwrap();
    assert_eq!(label.0.as_inner(), "ok_42");

    let too_long = Label::try_new("a".repeat(20)).unwrap_err();
    assert_eq!(too_long, LabelError::Length { actual: 20 });

    let bad_byte = Label::try_new("ok-42".to_string()).unwrap_err();
    assert_eq!(bad_byte, LabelError::BadChar { offset: 2 });
}
