//! Layer 1 proof and execution witnesses for [`Numeric`] and numeric rules
//! (`L1-01`, `ARC-L1-01`, `ARC-L1-05`).
//!
//! Includes a custom fixed-width [`Numeric`] carrier (`PercentByte`, `0..=100`)
//! exercising every [`Numeric`] extension law, plus witnesses for `Within`,
//! `AtLeast`, `AtMost`, `GreaterThan`, `LessThan`, `EqualTo`, `Not`, `Xor`,
//! aliases (`NotEqualTo`, `NonZero`, `Positive`, `Negative`), `NonZeroUsize`,
//! and `const fn try_new_*`.

use crate::kernel::carrier::Refined;
use crate::kernel::laws::PureFilter;
use crate::kernel::traits::{Model, Rule, StableModel};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, Not, NotEqualTo, Numeric,
    NumericError, Positive, Within, Xor,
};
use core::num::NonZeroUsize;
use vstd::prelude::*;

verus! {

/// Custom fixed-width numeric carrier (`0..=100`) proving the [`Numeric`]
/// extension laws compose cleanly with every numeric rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SmallUnit {
    val: u8,
}

impl SmallUnit {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.val <= 100
    }

    const fn try_from_u8(val: u8) -> (res: Option<Self>)
        ensures
            match res {
                Some(u) => val <= 100 && u.model() == val as int,
                None => val > 100,
            },
    {
        if val <= 100 {
            Some(Self { val })
        } else {
            None
        }
    }

    const fn get(self) -> (v: u8)
        ensures
            v as int == self.model(),
            v <= 100,
    {
        proof {
            use_type_invariant(&self);
        }
        self.val
    }
}

impl Model for SmallUnit {
    type M = int;

    closed spec fn model(&self) -> int {
        self.val as int
    }
}

impl StableModel for SmallUnit {

}

impl Numeric for SmallUnit {
    const NATIVE_MIN: i128 = 0;

    const NATIVE_MAX: i128 = 100;

    open spec fn spec_native_min() -> int {
        0
    }

    open spec fn spec_native_max() -> int {
        100
    }

    proof fn lemma_native_bounds() {
    }

    proof fn lemma_model_bounds(tracked x: &Self) {
        use_type_invariant(x);
    }

    proof fn lemma_model_injective(_a: Self, _b: Self) {
    }

    fn to_i128(&self) -> (widened: i128) {
        i128::from(self.get())
    }

    #[expect(
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Result/Option match directly without closure spec plumbing"
    )]
    fn from_i128(value: i128) -> (res: Result<Self, NumericError>) {
        match u8::try_from(value) {
            Ok(b) => match Self::try_from_u8(b) {
                Some(u) => Ok(u),
                None => Err(NumericError::OutOfRange { value }),
            },
            Err(_) => Err(NumericError::OutOfRange { value }),
        }
    }
}

/// Generic pure-filter identity witness for numeric rules.
fn witness_numeric_pure<T: Numeric, R: PureFilter<T>>(raw: T) -> (res: Result<T, R::Error>)
    requires
        R::rule_wf(),
    ensures
        res.is_ok() <==> R::spec_admits(raw.model()),
        match res {
            Ok(out) => out == raw,
            Err(_) => !R::spec_admits(raw.model()),
        },
{
    proof {
        R::lemma_pure_filter(raw.model());
    }
    R::refine(raw)
}

/// Proof witness: `Within`, `AtLeast`, `AtMost`, `GreaterThan`, `LessThan`,
/// `EqualTo`, `Not`, `Xor`, and aliases all verify with exact specs.
fn witness_within_i32(raw: i32) -> (res: Result<Refined<i32, Within<0, 100>>, NumericError>)
    ensures
        res.is_ok() <==> (0 <= raw && raw <= 100),
{
    Refined::<i32, Within<0, 100>>::try_new(raw)
}

fn witness_nonzero_usize_within(raw: NonZeroUsize) -> (res: Result<
    Refined<NonZeroUsize, Within<1, 64>>,
    NumericError,
>)
    ensures
        res.is_ok() <==> (1 <= raw.model() && raw.model() <= 64),
{
    Refined::<NonZeroUsize, Within<1, 64>>::try_new(raw)
}

fn witness_xor_outside(raw: i32) -> (res: Result<
    Refined<i32, Xor<AtLeast<0>, AtMost<10>>>,
    NumericError,
>)
    ensures
        res.is_ok() <==> (raw < 0 || raw > 10),
{
    Refined::<i32, Xor<AtLeast<0>, AtMost<10>>>::try_new(raw)
}

fn witness_not_equal_and_aliases(raw: i32) -> (res: (bool, bool, bool, bool))
    ensures
        res.0 <==> raw != 5,
        res.1 <==> raw != 0,
        res.2 <==> raw > 0,
        res.3 <==> raw < 0,
{
    (
        <NotEqualTo<5> as Rule<i32>>::accepts(raw),
        <NonZero as Rule<i32>>::accepts(raw),
        <Positive as Rule<i32>>::accepts(raw),
        <Negative as Rule<i32>>::accepts(raw),
    )
}

fn witness_small_unit_within(raw: SmallUnit) -> (res: Result<
    Refined<SmallUnit, Within<10, 90>>,
    NumericError,
>)
    ensures
        res.is_ok() <==> (10 <= raw.model() && raw.model() <= 90),
{
    Refined::<SmallUnit, Within<10, 90>>::try_new(raw)
}

const fn witness_const_within_u8(raw: u8) -> (res: Result<
    Refined<u8, Within<1, 200>>,
    NumericError,
>)
    ensures
        res.is_ok() <==> (1 <= raw && raw <= 200),
{
    Within::<1, 200>::try_new_u8(raw)
}

type PureRuleResults = (
    Result<i32, NumericError>,
    Result<i32, NumericError>,
    Result<i32, NumericError>,
    Result<i32, NumericError>,
    Result<i32, NumericError>,
);

fn witness_pure_rules(raw: i32) -> (res: PureRuleResults)
    ensures
        res.0.is_ok() <==> raw >= 1,
        res.1.is_ok() <==> raw <= 10,
        res.2.is_ok() <==> raw > 1,
        res.3.is_ok() <==> raw < 10,
        res.4.is_ok() <==> raw == 5,
{
    (
        witness_numeric_pure::<i32, AtLeast<1>>(raw),
        witness_numeric_pure::<i32, AtMost<10>>(raw),
        witness_numeric_pure::<i32, GreaterThan<1>>(raw),
        witness_numeric_pure::<i32, LessThan<10>>(raw),
        witness_numeric_pure::<i32, EqualTo<5>>(raw),
    )
}

fn witness_not_pure(raw: i32) -> (res: Result<i32, NumericError>)
    ensures
        res.is_ok() <==> raw != 0,
{
    witness_numeric_pure::<i32, Not<EqualTo<0>>>(raw)
}

} // verus!

#[cfg(test)]
mod tests {
    use core::num::NonZeroUsize;

    use super::{
        SmallUnit, witness_const_within_u8, witness_nonzero_usize_within,
        witness_not_equal_and_aliases, witness_not_pure, witness_pure_rules,
        witness_small_unit_within, witness_within_i32, witness_xor_outside,
    };
    use crate::primitive::numeric::{Numeric, NumericError};

    #[test]
    fn numeric_witnesses_cover_custom_carrier_and_all_rules() {
        assert_eq!(SmallUnit::try_from_u8(101), None);
        let u50 = SmallUnit::try_from_u8(50).expect("50 <= 100");
        let u5 = SmallUnit::try_from_u8(5).expect("5 <= 100");
        assert_eq!(u50.to_i128(), 50);
        assert_eq!(SmallUnit::from_i128(50), Ok(u50));
        assert_eq!(
            SmallUnit::from_i128(101),
            Err(NumericError::OutOfRange { value: 101 }),
        );
        assert_eq!(
            SmallUnit::from_i128(-1),
            Err(NumericError::OutOfRange { value: -1 }),
        );
        assert_eq!(
            *witness_small_unit_within(u50)
                .expect("50 in 10..=90")
                .as_inner(),
            u50
        );
        assert_eq!(
            witness_small_unit_within(u5),
            Err(NumericError::OutOfRange { value: 5 }),
        );

        assert_eq!(
            *witness_within_i32(50).expect("50 in 0..=100").as_inner(),
            50
        );
        assert_eq!(
            witness_within_i32(-1),
            Err(NumericError::OutOfRange { value: -1 }),
        );

        let nz10 = NonZeroUsize::new(10).expect("10 != 0");
        let nz99 = NonZeroUsize::new(99).expect("99 != 0");
        assert_eq!(
            witness_nonzero_usize_within(nz10)
                .expect("10 in 1..=64")
                .as_inner()
                .get(),
            10
        );
        assert_eq!(
            witness_nonzero_usize_within(nz99),
            Err(NumericError::OutOfRange { value: 99 }),
        );

        assert_eq!(
            *witness_xor_outside(-1)
                .expect("-1 outside 0..=10")
                .as_inner(),
            -1
        );
        assert_eq!(
            *witness_xor_outside(11)
                .expect("11 outside 0..=10")
                .as_inner(),
            11
        );
        assert_eq!(
            witness_xor_outside(5),
            Err(NumericError::OutOfRange { value: 5 }),
        );

        assert_eq!(
            witness_not_equal_and_aliases(0),
            (true, false, false, false)
        );
        assert_eq!(witness_not_equal_and_aliases(5), (false, true, true, false));
        assert_eq!(witness_not_equal_and_aliases(-2), (true, true, false, true));

        assert_eq!(
            *witness_const_within_u8(100)
                .expect("100 in 1..=200")
                .as_inner(),
            100
        );
        assert_eq!(
            witness_const_within_u8(0),
            Err(NumericError::OutOfRange { value: 0 }),
        );

        assert_eq!(witness_pure_rules(5), (Ok(5), Ok(5), Ok(5), Ok(5), Ok(5)));
        assert_eq!(witness_not_pure(1), Ok(1));
        assert_eq!(
            witness_not_pure(0),
            Err(NumericError::OutOfRange { value: 0 })
        );
    }
}
