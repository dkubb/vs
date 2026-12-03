//! `Or<R1, R2>` and `Any<TUPLE>`: ordered disjunction, idempotence with
//! canonicalising right operands, and collapsing rejection arrays into flat
//! domain errors (`ARC-L1-05`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::primitive::{AtLeast, AtMost, EqualTo, LenChars, NumericError, StringError, Within};
use vs::transform::Trim;
use vs::{Any, Or, Refined};

#[test]
fn or_admits_via_either_alternative_and_returns_both_errors_when_neither_accepts() {
    type OutsideMiddle = Or<AtMost<10>, AtLeast<100>>;

    let small: Refined<i32, OutsideMiddle> = Refined::try_new(5).unwrap();
    assert_eq!(*small.as_inner(), 5);

    let big: Refined<i32, OutsideMiddle> = Refined::try_new(150).unwrap();
    assert_eq!(*big.as_inner(), 150);

    let both: [NumericError; 2] = Refined::<i32, OutsideMiddle>::try_new(50).unwrap_err();
    assert_eq!(both[0], NumericError::OutOfRange { value: 50 });
    assert_eq!(both[1], NumericError::OutOfRange { value: 50 });
}

#[test]
fn or_with_pure_left_and_canonicalising_right_remains_idempotent() {
    type ShortOrTrimmedShort = Or<LenChars<1, 2>, Trim<LenChars<1, 2>>>;

    // `"  ab  "` fails left (6 chars), canonicalises via right to `"ab"`, and
    // re-running `try_new` on `"ab"` hits left with the exact same value.
    let first: Refined<String, ShortOrTrimmedShort> =
        Refined::try_new("  ab  ".to_string()).unwrap();
    assert_eq!(first.as_inner(), "ab");

    let second: Refined<String, ShortOrTrimmedShort> =
        Refined::try_new(first.as_inner().clone()).unwrap();
    assert_eq!(second, first);

    let errs: [StringError; 2] =
        Refined::<String, ShortOrTrimmedShort>::try_new("  abcd  ".to_string()).unwrap_err();
    assert_eq!(errs[0], StringError::CharCountOutOfRange { actual: 8 });
    assert_eq!(errs[1], StringError::CharCountOutOfRange { actual: 4 });
}

#[test]
fn any_three_way_disjunction_returns_ordered_error_triple() {
    type AllowedBands = Any<(EqualTo<0>, Within<10, 20>, AtLeast<100>)>;

    assert_eq!(
        *Refined::<i32, AllowedBands>::try_new(0).unwrap().as_inner(),
        0
    );
    assert_eq!(
        *Refined::<i32, AllowedBands>::try_new(15)
            .unwrap()
            .as_inner(),
        15
    );
    assert_eq!(
        *Refined::<i32, AllowedBands>::try_new(120)
            .unwrap()
            .as_inner(),
        120
    );

    let errs: [NumericError; 3] = Refined::<i32, AllowedBands>::try_new(50).unwrap_err();
    assert_eq!(
        errs,
        [
            NumericError::OutOfRange { value: 50 },
            NumericError::OutOfRange { value: 50 },
            NumericError::OutOfRange { value: 50 },
        ]
    );
}

#[test]
fn newtype_collapses_or_error_pair_into_a_flat_domain_enum() {
    type OutsideMiddle = Or<AtMost<10>, AtLeast<100>>;

    #[derive(Debug, PartialEq, Eq)]
    enum ExtremeError {
        NotExtreme { value: i128 },
    }

    #[derive(Debug)]
    struct Extreme(Refined<i32, OutsideMiddle>);

    impl Extreme {
        fn try_new(raw: i32) -> Result<Self, ExtremeError> {
            Refined::try_new(raw)
                .map(Self)
                .map_err(|errs: [NumericError; 2]| {
                    let [left, _right] = errs;
                    let NumericError::OutOfRange { value } = left;
                    ExtremeError::NotExtreme { value }
                })
        }
    }

    let edge = Extreme::try_new(150).unwrap();
    assert_eq!(*edge.0.as_inner(), 150);

    let stuck = Extreme::try_new(50).unwrap_err();
    assert_eq!(stuck, ExtremeError::NotExtreme { value: 50 });
}
