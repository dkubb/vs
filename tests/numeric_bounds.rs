//! Numeric primitives: bounded ranges, sign, non-zero.
//!
//! Walks through `Within`, `AtLeast`, `AtMost`, `GreaterThan`, `LessThan`,
//! `EqualTo`, `NotEqualTo`, `NonZero`, `Positive`, `Negative`, `Not`, and
//! `Xor`. Every numeric primitive exposes the flat `NumericError`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use core::num::NonZeroUsize;
use vs::primitive::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, NotEqualTo, NumericError,
    Positive, Within,
};
use vs::{Not, Refined, Xor};

#[test]
fn within_admits_in_range_and_rejects_out_of_range_with_flat_error() {
    let mid: Refined<i32, Within<0, 100>> = Refined::try_new(50).unwrap();
    assert_eq!(*mid.as_inner(), 50);

    let low_err = Refined::<i32, Within<0, 100>>::try_new(-1).unwrap_err();
    assert_eq!(low_err, NumericError::OutOfRange { value: -1 });
    let high_err = Refined::<i32, Within<0, 100>>::try_new(101).unwrap_err();
    assert_eq!(high_err, NumericError::OutOfRange { value: 101 });
}

#[test]
fn at_least_and_at_most_admit_boundary_values() {
    let above: Refined<i32, AtLeast<10>> = Refined::try_new(10).unwrap();
    let below: Refined<i32, AtMost<100>> = Refined::try_new(100).unwrap();
    assert_eq!(*above.as_inner(), 10);
    assert_eq!(*below.as_inner(), 100);
}

#[test]
fn strict_equality_and_boolean_numeric_combinators_work_end_to_end() {
    type Outside = Xor<AtLeast<0>, AtMost<10>>;

    assert_eq!(
        *Refined::<i32, GreaterThan<10>>::try_new(11)
            .unwrap()
            .as_inner(),
        11
    );
    assert_eq!(
        Refined::<i32, GreaterThan<10>>::try_new(10),
        Err(NumericError::OutOfRange { value: 10 }),
    );
    assert_eq!(
        *Refined::<i32, LessThan<10>>::try_new(9).unwrap().as_inner(),
        9
    );
    assert_eq!(
        Refined::<i32, LessThan<10>>::try_new(10),
        Err(NumericError::OutOfRange { value: 10 }),
    );
    assert_eq!(
        *Refined::<i32, EqualTo<42>>::try_new(42).unwrap().as_inner(),
        42
    );
    assert_eq!(
        *Refined::<i32, Not<EqualTo<42>>>::try_new(7)
            .unwrap()
            .as_inner(),
        7
    );
    assert_eq!(
        *Refined::<i32, NotEqualTo<42>>::try_new(7)
            .unwrap()
            .as_inner(),
        7
    );

    assert_eq!(
        *Refined::<i32, Outside>::try_new(-1).unwrap().as_inner(),
        -1
    );
    assert_eq!(
        *Refined::<i32, Outside>::try_new(11).unwrap().as_inner(),
        11
    );
    assert_eq!(
        Refined::<i32, Outside>::try_new(5),
        Err(NumericError::OutOfRange { value: 5 }),
    );

    let nz = NonZeroUsize::new(64).unwrap();
    let bounded: Refined<NonZeroUsize, Within<1, 1024>> = Refined::try_new(nz).unwrap();
    assert_eq!(bounded.as_inner().get(), 64);
}

#[test]
fn sign_and_non_zero_primitives_admit_and_reject_with_flat_error() {
    let pos: Refined<i32, Positive> = Refined::try_new(1).unwrap();
    let neg: Refined<i32, Negative> = Refined::try_new(-1).unwrap();
    let nz: Refined<u32, NonZero> = Refined::try_new(5).unwrap();
    assert_eq!(*pos.as_inner(), 1);
    assert_eq!(*neg.as_inner(), -1);
    assert_eq!(*nz.as_inner(), 5);

    let pos_zero = Refined::<i32, Positive>::try_new(0).unwrap_err();
    assert_eq!(pos_zero, NumericError::OutOfRange { value: 0 });

    let neg_zero = Refined::<i32, Negative>::try_new(0).unwrap_err();
    assert_eq!(neg_zero, NumericError::OutOfRange { value: 0 });

    let nz_zero = Refined::<u32, NonZero>::try_new(0).unwrap_err();
    assert_eq!(nz_zero, NumericError::OutOfRange { value: 0 });
}
