//! Layer 1 proof and runtime witnesses for `L1-00` (`And`, `Or`, `All`, `Any`,
//! `MapErr`, `PipelineCompatible`, `OrCompatible`, `ErrorLift`, `IdLift`,
//! `LiftErr`, `AndLift`, `AllLift`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

#[cfg(verus_only)]
use crate::composition::lemma_and_whole_pipeline_idempotent;
use crate::composition::{All, AllLift, And, AndLift, Any, ErrorLift, IdLift, LiftErr, MapErr, Or};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, Rejected, VerifiedErrorMapper, unwrap_proved_some};
use crate::kernel::traits::{Check, Filter, Model, Rule, SpecRule, StableModel};
use core::convert::Infallible;
use vstd::prelude::*;

verus! {

/// Structured error enum for homogeneous composition witnesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompErr {
    ZeroOrMin,
    TooSmall { min: i32, actual: i32 },
    TooLarge { max: i32, actual: i32 },
    NotEqual { expected: i32, actual: i32 },
    UnreachableVariant,
}

impl Model for CompErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Narrowed target error proving `UnreachableVariant` is statically dead under
/// `MapErr` + `Rejected::into_err`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MappedCompErr {
    BadSign,
    ExceedsCap { max: i32, actual: i32 },
}

impl Model for MappedCompErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Canonicalising rule on `i32`: rejects `0` and `i32::MIN`, maps negative
/// integers to their positive negation, and leaves positive integers unchanged.
///
/// Carried set: `{ x | x > 0 }`. NOT a `PureFilter`.
pub struct AbsNonZero;

impl SpecRule<i32> for AbsNonZero {
    type Error = CompErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw != 0 && raw != i32::MIN as int
    }

    open spec fn spec_canon(raw: int) -> int {
        if raw < 0 {
            -raw
        } else {
            raw
        }
    }

    open spec fn spec_carried(val: int) -> bool {
        val > 0
    }

    open spec fn spec_error(_raw: int) -> CompErr {
        CompErr::ZeroOrMin
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl Rule<i32> for AbsNonZero {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "raw != i32::MIN is checked immediately before negation and proved by Verus"
    )]
    fn refine(raw: i32) -> (res: Result<i32, CompErr>) {
        if raw == 0 || raw == i32::MIN {
            Err(CompErr::ZeroOrMin)
        } else if raw < 0 {
            Ok(-raw)
        } else {
            Ok(raw)
        }
    }
}

/// Pure check: `v >= MIN`.
pub struct CheckMin<const MIN: i32>;

impl<const MIN: i32> Check<i32> for CheckMin<MIN> {
    type Error = CompErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= MIN as int
    }

    open spec fn spec_error(raw: int) -> CompErr {
        CompErr::TooSmall { min: MIN, actual: raw as i32 }
    }

    fn check(v: &i32) -> (res: Result<(), CompErr>) {
        if *v >= MIN {
            Ok(())
        } else {
            Err(CompErr::TooSmall { min: MIN, actual: *v })
        }
    }
}

/// Pure check: `v <= MAX`.
pub struct CheckMax<const MAX: i32>;

impl<const MAX: i32> Check<i32> for CheckMax<MAX> {
    type Error = CompErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw <= MAX as int
    }

    open spec fn spec_error(raw: int) -> CompErr {
        CompErr::TooLarge { max: MAX, actual: raw as i32 }
    }

    fn check(v: &i32) -> (res: Result<(), CompErr>) {
        if *v <= MAX {
            Ok(())
        } else {
            Err(CompErr::TooLarge { max: MAX, actual: *v })
        }
    }
}

/// Pure check: `0 <= v <= 10` (used as pure left operand of `Or` paired with
/// canonicalising right operand `AbsNonZero`).
pub struct CheckZeroToTen;

impl Check<i32> for CheckZeroToTen {
    type Error = CompErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        0 <= raw && raw <= 10
    }

    open spec fn spec_error(raw: int) -> CompErr {
        if raw < 0 {
            CompErr::TooSmall { min: 0, actual: raw as i32 }
        } else {
            CompErr::TooLarge { max: 10, actual: raw as i32 }
        }
    }

    fn check(v: &i32) -> (res: Result<(), CompErr>) {
        if *v < 0 {
            Err(CompErr::TooSmall { min: 0, actual: *v })
        } else if *v > 10 {
            Err(CompErr::TooLarge { max: 10, actual: *v })
        } else {
            Ok(())
        }
    }
}

/// Pure check: `v == TARGET`.
pub struct CheckEq<const TARGET: i32>;

impl<const TARGET: i32> Check<i32> for CheckEq<TARGET> {
    type Error = CompErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw == TARGET as int
    }

    open spec fn spec_error(raw: int) -> CompErr {
        CompErr::NotEqual { expected: TARGET, actual: raw as i32 }
    }

    fn check(v: &i32) -> (res: Result<(), CompErr>) {
        if *v == TARGET {
            Ok(())
        } else {
            Err(CompErr::NotEqual { expected: TARGET, actual: *v })
        }
    }
}

/// Proof-carrying partial error mapper for `And<AbsNonZero, Filter<CheckMax<10>>>`.
pub struct AbsMaxMapper;

impl AbsMaxMapper {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "unreachable variants map uniformly to None"
    )]
    const fn try_map(err: CompErr) -> (out: Option<MappedCompErr>)
        ensures
            match err {
                CompErr::ZeroOrMin => out == Some(MappedCompErr::BadSign),
                CompErr::TooLarge { max, actual } => out == Some(
                    MappedCompErr::ExceedsCap { max, actual },
                ),
                CompErr::TooSmall { .. }
                | CompErr::NotEqual { .. }
                | CompErr::UnreachableVariant => out.is_none(),
            },
    {
        match err {
            CompErr::ZeroOrMin => Some(MappedCompErr::BadSign),
            CompErr::TooLarge { max, actual } => Some(MappedCompErr::ExceedsCap { max, actual }),
            CompErr::TooSmall { .. } | CompErr::NotEqual { .. } | CompErr::UnreachableVariant => {
                None
            },
        }
    }
}

impl VerifiedErrorMapper<i32, And<AbsNonZero, Filter<CheckMax<10>>>> for AbsMaxMapper {
    type Error = MappedCompErr;

    open spec fn spec_map_error(src: CompErr) -> MappedCompErr {
        match src {
            CompErr::ZeroOrMin => MappedCompErr::BadSign,
            CompErr::TooLarge { max, actual } => MappedCompErr::ExceedsCap { max, actual },
            CompErr::TooSmall { .. } | CompErr::NotEqual { .. } | CompErr::UnreachableVariant => {
                MappedCompErr::BadSign
            },
        }
    }

    fn map_error(rejected: Rejected<i32, And<AbsNonZero, Filter<CheckMax<10>>>>) -> (out:
        MappedCompErr) {
        let err = rejected.into_err();
        unwrap_proved_some(Self::try_map(err))
    }
}

// ─── Heterogeneous error lifting fixtures (including `Infallible` identity) ──
/// Parameterized container-style error proving zero coherence overlap between
/// `IdLift` and concrete lifts even when `E = Infallible`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum ParamErr<E = Infallible> {
    OuterBound { actual: i32 },
    Inner(E),
}

impl<E: Model> Model for ParamErr<E> {
    type M = ParamErr<E::M>;

    open spec fn model(&self) -> ParamErr<E::M> {
        match self {
            Self::OuterBound { actual } => ParamErr::OuterBound { actual: *actual },
            Self::Inner(e) => ParamErr::Inner(e.model()),
        }
    }
}

/// Concrete lift from `ParamErr<Infallible>` into `ParamErr<E>` for any `E`
/// (including `E = Infallible`, without overlapping `IdLift`).
pub struct ParamOuterLift;

impl<E: Model> ErrorLift<ParamErr<Infallible>, ParamErr<E>> for ParamOuterLift {
    open spec fn spec_lift(src: ParamErr<Infallible>) -> ParamErr<E::M> {
        match src {
            ParamErr::OuterBound { actual } => ParamErr::OuterBound { actual },
        }
    }

    fn lift(src: ParamErr<Infallible>) -> (dst: ParamErr<E>) {
        match src {
            ParamErr::OuterBound { actual } => ParamErr::OuterBound { actual },
        }
    }
}

/// Concrete lift wrapping a `CompErr` inside `ParamErr::Inner`.
pub struct WrapInnerLift;

impl ErrorLift<CompErr, ParamErr<CompErr>> for WrapInnerLift {
    open spec fn spec_lift(src: CompErr) -> ParamErr<CompErr> {
        ParamErr::Inner(src)
    }

    fn lift(src: CompErr) -> (dst: ParamErr<CompErr>) {
        ParamErr::Inner(src)
    }
}

/// Pure check returning `ParamErr<Infallible>` (`v >= MIN`).
pub struct OuterMin<const MIN: i32>;

impl<const MIN: i32> Check<i32> for OuterMin<MIN> {
    type Error = ParamErr<Infallible>;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= MIN as int
    }

    open spec fn spec_error(raw: int) -> ParamErr<Infallible> {
        ParamErr::OuterBound { actual: raw as i32 }
    }

    fn check(v: &i32) -> (res: Result<(), ParamErr<Infallible>>) {
        if *v >= MIN {
            Ok(())
        } else {
            Err(ParamErr::OuterBound { actual: *v })
        }
    }
}

// ─── Verus proof & execution witnesses ───────────────────────────────────────
/// Proves whole-pipeline idempotence for `And<AbsNonZero, Filter<CheckMax<10>>>`.
fn witness_and_canon_then_pure(raw: i32) -> (res: Result<
    Refined<i32, And<AbsNonZero, Filter<CheckMax<10>>>>,
    CompErr,
>)
    ensures
        res.is_ok() <==> (raw != 0 && raw != i32::MIN && (if raw < 0 {
            -raw
        } else {
            raw as int
        }) <= 10),
        match res {
            Ok(v) => v.model() > 0 && v.model() <= 10,
            Err(_) => true,
        },
{
    proof {
        if <And<AbsNonZero, Filter<CheckMax<10>>> as SpecRule<i32>>::spec_admits(raw.model()) {
            lemma_and_whole_pipeline_idempotent::<i32, CompErr, AbsNonZero, Filter<CheckMax<10>>>(
                raw.model(),
            );
        }
    }
    Refined::<i32, And<AbsNonZero, Filter<CheckMax<10>>>>::try_new(raw)
}

type OrPureCanon = Or<Filter<CheckZeroToTen>, AbsNonZero>;

/// Positive `Or` witness combining a pure left operand (`Filter<CheckZeroToTen>`)
/// and a canonicalising right operand (`AbsNonZero`), proving idempotence even
/// when the canonicalised right output (`-5 -> 5`) crosses into the left branch.
fn witness_or_pure_left_canon_right(raw: i32) -> (res: Result<
    Refined<i32, OrPureCanon>,
    [CompErr; 2],
>)
    ensures
        res.is_ok() <==> ((0 <= raw as int && raw as int <= 10) || (raw != 0 && raw != i32::MIN)),
        match res {
            Ok(v) => (0 <= v.model() && v.model() <= 10) || v.model() > 0,
            Err(errs) => errs.model().len() == 2,
        },
{
    Refined::<i32, OrPureCanon>::try_new(raw)
}

/// Proof witness: re-running `Or<Filter<CheckZeroToTen>, AbsNonZero>` on the
/// canonicalised output of `-5` (`5`, which enters the left branch) is idempotent.
proof fn lemma_or_branch_crossing_idempotent()
    ensures
        <Or<Filter<CheckZeroToTen>, AbsNonZero> as SpecRule<i32>>::spec_admits(-5),
        <Or<Filter<CheckZeroToTen>, AbsNonZero> as SpecRule<i32>>::spec_canon(-5) == 5,
        <Or<Filter<CheckZeroToTen>, AbsNonZero> as SpecRule<i32>>::spec_carried(5),
        <Filter<CheckZeroToTen> as SpecRule<i32>>::spec_admits(5),
        <Or<Filter<CheckZeroToTen>, AbsNonZero> as SpecRule<i32>>::spec_canon(5) == 5,
{
    <Or<Filter<CheckZeroToTen>, AbsNonZero> as SpecRule<i32>>::lemma_canon_carried(-5);
    <Or<Filter<CheckZeroToTen>, AbsNonZero> as SpecRule<i32>>::lemma_carried_idempotent(5);
}

/// Generic proof witness that `PureFilter` propagates through `And`, `Or`,
/// `All`, `Any`, `MapErr`, `LiftErr`, `AndLift`, and `AllLift`.
fn witness_pure_identity<T: StableModel, R: PureFilter<T>>(raw: T) -> (res: Result<T, R::Error>)
    requires
        R::rule_wf(),
    ensures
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

/// Proof witness for `MapErr` constructing `Rejected` exclusively on `Err`.
fn witness_map_err(raw: i32) -> (res: Result<i32, MappedCompErr>)
    ensures
        res.is_ok() <==> <And<AbsNonZero, Filter<CheckMax<10>>> as SpecRule<i32>>::spec_admits(
            raw.model(),
        ),
{
    <MapErr<And<AbsNonZero, Filter<CheckMax<10>>>, AbsMaxMapper> as Rule<i32>>::refine(raw)
}

/// Proof witness for `AndLift` with heterogeneous errors and `IdLift`.
fn witness_and_lift(raw: i32) -> (res: Result<i32, ParamErr<CompErr>>)
    ensures
        res.is_ok() <==> (raw as int >= 0 && raw as int <= 10),
{
    <AndLift<
        Filter<OuterMin<0>>,
        ParamOuterLift,
        Filter<CheckMax<10>>,
        WrapInnerLift,
        ParamErr<CompErr>,
    > as Rule<i32>>::refine(raw)
}

/// Proof witness for `LiftErr` + `IdLift` at `E = Infallible` (zero coherence overlap).
fn witness_lift_infallible_identity(raw: i32) -> (res: Result<i32, ParamErr<Infallible>>)
    ensures
        res.is_ok() <==> (raw as int >= 1 && raw as int >= 2),
{
    <AndLift<
        LiftErr<Filter<OuterMin<1>>, ParamOuterLift, ParamErr<Infallible>>,
        IdLift,
        Filter<OuterMin<2>>,
        IdLift,
        ParamErr<Infallible>,
    > as Rule<i32>>::refine(raw)
}

/// Non-vacuity witness for `All` (canonicaliser + pure filters).
fn witness_all_canon_prefix(raw: i32) -> (res: Result<i32, CompErr>)
    ensures
        res.is_ok() ==> (res.unwrap().model() >= 2 && res.unwrap().model() <= 10),
{
    <All<(AbsNonZero, Filter<CheckMin<2>>, Filter<CheckMax<10>>)> as Rule<i32>>::refine(raw)
}

/// Non-vacuity witness for `Any` (pure filters + canonicaliser last).
fn witness_any_pure_then_canon(raw: i32) -> (res: Result<i32, [CompErr; 3]>)
    ensures
        res.is_ok() ==> (res.unwrap().model() == 0 || res.unwrap().model() > 0),
{
    <Any<(Filter<CheckEq<0>>, Filter<CheckEq<1>>, AbsNonZero)> as Rule<i32>>::refine(raw)
}

/// Non-vacuity witness for `AllLift` (canonicaliser + heterogeneous pure filters).
fn witness_all_lift_canon_prefix(raw: i32) -> (res: Result<i32, ParamErr<CompErr>>)
    ensures
        res.is_ok() ==> (res.unwrap().model() >= 2 && res.unwrap().model() <= 10),
{
    <AllLift<
        (
            (AbsNonZero, WrapInnerLift),
            (Filter<OuterMin<2>>, ParamOuterLift),
            (Filter<CheckMax<10>>, WrapInnerLift),
        ),
        ParamErr<CompErr>,
    > as Rule<i32>>::refine(raw)
}

/// Pure `MapErr` identity witness mapper (used to exercise `PureFilter` on `MapErr`).
pub struct PureIdentityMapper;

impl VerifiedErrorMapper<i32, Filter<CheckMin<0>>> for PureIdentityMapper {
    type Error = CompErr;

    open spec fn spec_map_error(src: CompErr) -> CompErr {
        src
    }

    fn map_error(rejected: Rejected<i32, Filter<CheckMin<0>>>) -> (out: CompErr) {
        rejected.into_err()
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::{
        AbsMaxMapper, CheckEq, CheckMax, CheckMin, CheckZeroToTen, CompErr, MappedCompErr,
        OuterMin, ParamErr, ParamOuterLift, PureIdentityMapper, WrapInnerLift,
        witness_all_canon_prefix, witness_all_lift_canon_prefix, witness_and_canon_then_pure,
        witness_and_lift, witness_any_pure_then_canon, witness_lift_infallible_identity,
        witness_map_err, witness_or_pure_left_canon_right, witness_pure_identity,
    };
    use crate::composition::{All, AllLift, And, AndLift, Any, LiftErr, MapErr, Or};
    use crate::kernel::traits::{Filter, Rule};
    use core::convert::Infallible;

    type PureAnd = And<Filter<CheckMin<0>>, Filter<CheckMax<10>>>;
    type PureOr = Or<Filter<CheckEq<1>>, Filter<CheckEq<2>>>;
    type PureMapErr = MapErr<Filter<CheckMin<0>>, PureIdentityMapper>;
    type PureLiftErr = LiftErr<Filter<OuterMin<0>>, ParamOuterLift, ParamErr<CompErr>>;
    type PureAndLift = AndLift<
        Filter<OuterMin<0>>,
        ParamOuterLift,
        Filter<CheckMax<10>>,
        WrapInnerLift,
        ParamErr<CompErr>,
    >;

    #[test]
    fn and_canonicaliser_then_pure_filter_and_pure_propagation() {
        let ok = witness_and_canon_then_pure(-7).expect("canonicalised -7 -> 7 <= 10");
        assert_eq!(*ok.as_inner(), 7);
        // Whole-pipeline idempotence at runtime:
        let again = witness_and_canon_then_pure(*ok.as_inner()).expect("idempotent on 7");
        assert_eq!(*again.as_inner(), 7);

        assert_eq!(
            witness_and_canon_then_pure(0).expect_err("0 rejected by AbsNonZero"),
            CompErr::ZeroOrMin
        );
        assert_eq!(
            witness_and_canon_then_pure(i32::MIN).expect_err("i32::MIN rejected by AbsNonZero"),
            CompErr::ZeroOrMin
        );
        assert_eq!(
            witness_and_canon_then_pure(-20).expect_err("20 exceeds max 10"),
            CompErr::TooLarge {
                max: 10,
                actual: 20,
            }
        );

        assert_eq!(witness_pure_identity::<i32, PureAnd>(5), Ok(5));
        assert_eq!(
            witness_pure_identity::<i32, PureAnd>(-1),
            Err(CompErr::TooSmall { min: 0, actual: -1 })
        );
        assert_eq!(
            witness_pure_identity::<i32, PureAnd>(11),
            Err(CompErr::TooLarge {
                max: 10,
                actual: 11,
            })
        );
    }

    #[test]
    fn or_pure_left_and_canonicalising_right_with_branch_crossing_idempotence() {
        // Left accepts directly:
        let left_ok = witness_or_pure_left_canon_right(0).expect("0 accepted by left");
        assert_eq!(*left_ok.as_inner(), 0);

        // Right canonicalises -5 -> 5, and re-running on 5 crosses into left unchanged:
        let right_cross = witness_or_pure_left_canon_right(-5).expect("-5 -> 5 via right");
        assert_eq!(*right_cross.as_inner(), 5);
        let idempotent =
            witness_or_pure_left_canon_right(*right_cross.as_inner()).expect("5 via left");
        assert_eq!(*idempotent.as_inner(), 5);

        // Right canonicalises -20 -> 20 (stays in right):
        let right_only = witness_or_pure_left_canon_right(-20).expect("-20 -> 20 via right");
        assert_eq!(*right_only.as_inner(), 20);
        let right_again = witness_or_pure_left_canon_right(20).expect("20 via right");
        assert_eq!(*right_again.as_inner(), 20);

        // Both reject i32::MIN:
        let both_err =
            witness_or_pure_left_canon_right(i32::MIN).expect_err("i32::MIN rejected by both");
        assert_eq!(
            both_err,
            [
                CompErr::TooSmall {
                    min: 0,
                    actual: i32::MIN,
                },
                CompErr::ZeroOrMin,
            ]
        );

        // CheckZeroToTen's > 10 error branch covered via direct CheckMax/Or rejection:
        let high_err = <Or<Filter<CheckZeroToTen>, Filter<CheckEq<99>>> as Rule<i32>>::refine(50)
            .expect_err("50 rejected by both");
        assert_eq!(
            high_err,
            [
                CompErr::TooLarge {
                    max: 10,
                    actual: 50,
                },
                CompErr::NotEqual {
                    expected: 99,
                    actual: 50,
                },
            ]
        );

        // PureFilter propagation on Or:
        assert_eq!(witness_pure_identity::<i32, PureOr>(1), Ok(1));
        assert_eq!(witness_pure_identity::<i32, PureOr>(2), Ok(2));
        assert_eq!(
            witness_pure_identity::<i32, PureOr>(3),
            Err([
                CompErr::NotEqual {
                    expected: 1,
                    actual: 3,
                },
                CompErr::NotEqual {
                    expected: 2,
                    actual: 3,
                },
            ])
        );
    }

    #[test]
    fn all_arities_2_through_8_cover_every_branch_and_pure_filter() {
        type A2 = All<(Filter<CheckMin<1>>, Filter<CheckMax<10>>)>;
        type A3 = All<(
            Filter<CheckMin<1>>,
            Filter<CheckMin<2>>,
            Filter<CheckMax<10>>,
        )>;
        type A4 = All<(
            Filter<CheckMin<1>>,
            Filter<CheckMin<2>>,
            Filter<CheckMin<3>>,
            Filter<CheckMax<10>>,
        )>;
        type A5 = All<(
            Filter<CheckMin<1>>,
            Filter<CheckMin<2>>,
            Filter<CheckMin<3>>,
            Filter<CheckMin<4>>,
            Filter<CheckMax<10>>,
        )>;
        type A6 = All<(
            Filter<CheckMin<1>>,
            Filter<CheckMin<2>>,
            Filter<CheckMin<3>>,
            Filter<CheckMin<4>>,
            Filter<CheckMin<5>>,
            Filter<CheckMax<10>>,
        )>;
        type A7 = All<(
            Filter<CheckMin<1>>,
            Filter<CheckMin<2>>,
            Filter<CheckMin<3>>,
            Filter<CheckMin<4>>,
            Filter<CheckMin<5>>,
            Filter<CheckMin<6>>,
            Filter<CheckMax<10>>,
        )>;
        type A8 = All<(
            Filter<CheckMin<1>>,
            Filter<CheckMin<2>>,
            Filter<CheckMin<3>>,
            Filter<CheckMin<4>>,
            Filter<CheckMin<5>>,
            Filter<CheckMin<6>>,
            Filter<CheckMin<7>>,
            Filter<CheckMax<10>>,
        )>;

        // Canonicaliser first in All:
        assert_eq!(witness_all_canon_prefix(-5), Ok(5));
        assert_eq!(witness_all_canon_prefix(0), Err(CompErr::ZeroOrMin));
        assert_eq!(
            witness_all_canon_prefix(-20),
            Err(CompErr::TooLarge {
                max: 10,
                actual: 20,
            })
        );

        // Cover Ok, prefix Err, and tail Err on every arity 2..=8:
        macro_rules! check_all {
            ($ty:ty, $ok:expr, $pre_err:expr, $tail_err:expr) => {
                assert_eq!(witness_pure_identity::<i32, $ty>($ok), Ok($ok));
                assert!(<$ty as Rule<i32>>::refine($pre_err).is_err());
                assert_eq!(
                    <$ty as Rule<i32>>::refine($tail_err),
                    Err(CompErr::TooLarge {
                        max: 10,
                        actual: $tail_err,
                    })
                );
            };
        }

        check_all!(A2, 8, 0, 11);
        check_all!(A3, 8, 1, 11);
        check_all!(A4, 8, 2, 11);
        check_all!(A5, 8, 3, 11);
        check_all!(A6, 8, 4, 11);
        check_all!(A7, 8, 5, 11);
        check_all!(A8, 8, 6, 11);
    }

    fn check_any_arity<const N: usize, R>(admitted: &[i32])
    where
        R: crate::kernel::laws::PureFilter<i32, Error = [CompErr; N]>,
    {
        for &v in admitted {
            assert_eq!(witness_pure_identity::<i32, R>(v), Ok(v));
        }
        let errs = R::refine(99).expect_err("99 rejected by all");
        assert_eq!(errs.len(), N);
    }

    #[test]
    fn any_arities_2_through_5_cover_every_branch_and_pure_filter() {
        type Y2 = Any<(Filter<CheckEq<1>>, Filter<CheckEq<2>>)>;
        type Y3 = Any<(Filter<CheckEq<1>>, Filter<CheckEq<2>>, Filter<CheckEq<3>>)>;
        type Y4 = Any<(
            Filter<CheckEq<1>>,
            Filter<CheckEq<2>>,
            Filter<CheckEq<3>>,
            Filter<CheckEq<4>>,
        )>;
        type Y5 = Any<(
            Filter<CheckEq<1>>,
            Filter<CheckEq<2>>,
            Filter<CheckEq<3>>,
            Filter<CheckEq<4>>,
            Filter<CheckEq<5>>,
        )>;
        // Canonicaliser last in Any:
        assert_eq!(witness_any_pure_then_canon(0), Ok(0));
        assert_eq!(witness_any_pure_then_canon(-9), Ok(9));
        assert_eq!(
            witness_any_pure_then_canon(i32::MIN)
                .expect_err("i32::MIN rejected by all 3")
                .len(),
            3
        );

        check_any_arity::<2, Y2>(&[1, 2]);
        check_any_arity::<3, Y3>(&[1, 2, 3]);
        check_any_arity::<4, Y4>(&[1, 2, 3, 4]);
        check_any_arity::<5, Y5>(&[1, 2, 3, 4, 5]);
    }

    #[test]
    fn any_arities_6_through_8_cover_every_branch_and_pure_filter() {
        type Y6 = Any<(
            Filter<CheckEq<1>>,
            Filter<CheckEq<2>>,
            Filter<CheckEq<3>>,
            Filter<CheckEq<4>>,
            Filter<CheckEq<5>>,
            Filter<CheckEq<6>>,
        )>;
        type Y7 = Any<(
            Filter<CheckEq<1>>,
            Filter<CheckEq<2>>,
            Filter<CheckEq<3>>,
            Filter<CheckEq<4>>,
            Filter<CheckEq<5>>,
            Filter<CheckEq<6>>,
            Filter<CheckEq<7>>,
        )>;
        type Y8 = Any<(
            Filter<CheckEq<1>>,
            Filter<CheckEq<2>>,
            Filter<CheckEq<3>>,
            Filter<CheckEq<4>>,
            Filter<CheckEq<5>>,
            Filter<CheckEq<6>>,
            Filter<CheckEq<7>>,
            Filter<CheckEq<8>>,
        )>;

        check_any_arity::<6, Y6>(&[1, 2, 3, 4, 5, 6]);
        check_any_arity::<7, Y7>(&[1, 2, 3, 4, 5, 6, 7]);
        check_any_arity::<8, Y8>(&[1, 2, 3, 4, 5, 6, 7, 8]);
    }

    #[test]
    fn map_err_and_rejected_prove_partial_mapping_and_pure_filter() {
        assert_eq!(witness_map_err(-4), Ok(4));
        assert_eq!(witness_map_err(0), Err(MappedCompErr::BadSign));
        assert_eq!(
            witness_map_err(-15),
            Err(MappedCompErr::ExceedsCap {
                max: 10,
                actual: 15,
            })
        );
        // Exercise unreachable-variant None arm of try_map directly for coverage:
        assert_eq!(AbsMaxMapper::try_map(CompErr::UnreachableVariant), None);

        assert_eq!(witness_pure_identity::<i32, PureMapErr>(3), Ok(3));
        assert_eq!(
            witness_pure_identity::<i32, PureMapErr>(-3),
            Err(CompErr::TooSmall { min: 0, actual: -3 })
        );
    }

    fn check_all_lift_arity<R>(ok: i32, pre_err: i32, tail_err: i32)
    where
        R: crate::kernel::laws::PureFilter<i32, Error = ParamErr<CompErr>>,
    {
        assert_eq!(witness_pure_identity::<i32, R>(ok), Ok(ok));
        assert_eq!(
            R::refine(pre_err),
            Err(ParamErr::OuterBound { actual: pre_err })
        );
        assert_eq!(
            R::refine(tail_err),
            Err(ParamErr::Inner(CompErr::TooLarge {
                max: 10,
                actual: tail_err,
            }))
        );
    }

    #[test]
    fn error_lift_id_lift_lift_err_and_and_lift() {
        // LiftErr + PureFilter:
        assert_eq!(witness_pure_identity::<i32, PureLiftErr>(5), Ok(5));
        assert_eq!(
            witness_pure_identity::<i32, PureLiftErr>(-1),
            Err(ParamErr::OuterBound { actual: -1 })
        );

        // AndLift (heterogeneous):
        assert_eq!(witness_and_lift(5), Ok(5));
        assert_eq!(
            witness_and_lift(-2),
            Err(ParamErr::OuterBound { actual: -2 })
        );
        assert_eq!(
            witness_and_lift(25),
            Err(ParamErr::Inner(CompErr::TooLarge {
                max: 10,
                actual: 25,
            }))
        );
        assert_eq!(witness_pure_identity::<i32, PureAndLift>(7), Ok(7));

        // Coherence-safe E = Infallible identity case (ParamOuterLift + IdLift):
        assert_eq!(witness_lift_infallible_identity(5), Ok(5));
        assert_eq!(
            witness_lift_infallible_identity(0),
            Err(ParamErr::<Infallible>::OuterBound { actual: 0 })
        );
        assert_eq!(
            witness_lift_infallible_identity(1),
            Err(ParamErr::<Infallible>::OuterBound { actual: 1 })
        );
    }

    #[test]
    fn all_lift_arities_2_through_5() {
        type E = ParamErr<CompErr>;
        type L2 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;
        type L3 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<OuterMin<2>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;
        type L4 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<OuterMin<2>>, ParamOuterLift),
                (Filter<OuterMin<3>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;
        type L5 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<OuterMin<2>>, ParamOuterLift),
                (Filter<OuterMin<3>>, ParamOuterLift),
                (Filter<OuterMin<4>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;

        // Canonicaliser first in AllLift:
        assert_eq!(witness_all_lift_canon_prefix(-5), Ok(5));
        assert_eq!(
            witness_all_lift_canon_prefix(0),
            Err(ParamErr::Inner(CompErr::ZeroOrMin))
        );
        assert_eq!(
            witness_all_lift_canon_prefix(-1),
            Err(ParamErr::OuterBound { actual: 1 })
        );
        assert_eq!(
            witness_all_lift_canon_prefix(-20),
            Err(ParamErr::Inner(CompErr::TooLarge {
                max: 10,
                actual: 20,
            }))
        );

        check_all_lift_arity::<L2>(8, 0, 11);
        check_all_lift_arity::<L3>(8, 1, 11);
        check_all_lift_arity::<L4>(8, 2, 11);
        check_all_lift_arity::<L5>(8, 3, 11);
    }

    #[test]
    fn all_lift_arities_6_through_8() {
        type E = ParamErr<CompErr>;
        type L6 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<OuterMin<2>>, ParamOuterLift),
                (Filter<OuterMin<3>>, ParamOuterLift),
                (Filter<OuterMin<4>>, ParamOuterLift),
                (Filter<OuterMin<5>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;
        type L7 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<OuterMin<2>>, ParamOuterLift),
                (Filter<OuterMin<3>>, ParamOuterLift),
                (Filter<OuterMin<4>>, ParamOuterLift),
                (Filter<OuterMin<5>>, ParamOuterLift),
                (Filter<OuterMin<6>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;
        type L8 = AllLift<
            (
                (Filter<OuterMin<1>>, ParamOuterLift),
                (Filter<OuterMin<2>>, ParamOuterLift),
                (Filter<OuterMin<3>>, ParamOuterLift),
                (Filter<OuterMin<4>>, ParamOuterLift),
                (Filter<OuterMin<5>>, ParamOuterLift),
                (Filter<OuterMin<6>>, ParamOuterLift),
                (Filter<OuterMin<7>>, ParamOuterLift),
                (Filter<CheckMax<10>>, WrapInnerLift),
            ),
            E,
        >;

        check_all_lift_arity::<L6>(8, 4, 11);
        check_all_lift_arity::<L7>(8, 5, 11);
        check_all_lift_arity::<L8>(8, 6, 11);
    }
}
