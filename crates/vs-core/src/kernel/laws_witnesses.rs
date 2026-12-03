//! Layer 0 proof and execution witnesses for `L0-02` (`PureFilter`, `Filter`,
//! `Rejected::into_err`, `VerifiedErrorMapper`, `Opaque<T: Copy>`).
//!
//! Compiled ONLY under `cfg(verus_only)` (so `scripts/verify` discharges every
//! lemma and contract with Z3) and `cfg(test)` (so runtime unit tests cover
//! every reachable branch). Excluded from non-test release library builds.

use crate::kernel::laws::{PureFilter, Rejected, VerifiedErrorMapper, unwrap_proved_some};
#[cfg(verus_only)]
use crate::kernel::traits::SpecRule;
use crate::kernel::traits::{Check, Filter, Model, Opaque, Rule, StableModel, VerifiedClone};
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TestInt(pub i32);

impl Model for TestInt {
    type M = int;

    open spec fn model(&self) -> int {
        self.0 as int
    }
}

impl StableModel for TestInt {

}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestSourceErr {
    Length { actual: usize },
    BadOffset { offset: usize },
    Unused,
}

impl Model for TestSourceErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestDomainErr {
    Length { actual: usize },
    BadOffset { offset: usize },
}

impl Model for TestDomainErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

struct EvenNonNeg;

impl Check<TestInt> for EvenNonNeg {
    type Error = TestSourceErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= 0 && raw % 2 == 0
    }

    open spec fn spec_error(raw: int) -> TestSourceErr {
        if raw < 0 {
            TestSourceErr::Length { actual: 0 }
        } else {
            TestSourceErr::BadOffset { offset: (raw as usize) }
        }
    }

    #[expect(
        clippy::integer_division_remainder_used,
        reason = "witness predicate checks evenness modulo 2"
    )]
    fn check(v: &TestInt) -> (res: Result<(), TestSourceErr>) {
        if v.0 < 0 {
            Err(TestSourceErr::Length { actual: 0 })
        } else if v.0 % 2 != 0 {
            #[expect(
                clippy::cast_sign_loss,
                clippy::as_conversions,
                reason = "v.0 >= 0 is proved by the preceding branch"
            )]
            Err(TestSourceErr::BadOffset { offset: v.0 as usize })
        } else {
            Ok(())
        }
    }
}

/// Generic caller proving `PureFilter<T>` implies `out == raw` on `Rule::refine`.
fn generic_pure_refine_preserves_identity<T: StableModel, R: PureFilter<T>>(raw: T) -> (res: Result<
    T,
    R::Error,
>)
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

struct TestMapper;

impl TestMapper {
    const fn try_map_source(err: TestSourceErr) -> (out: Option<TestDomainErr>)
        ensures
            match err {
                TestSourceErr::Length { actual } => out == Some(TestDomainErr::Length { actual }),
                TestSourceErr::BadOffset { offset } => out == Some(
                    TestDomainErr::BadOffset { offset },
                ),
                TestSourceErr::Unused => out.is_none(),
            },
    {
        match err {
            TestSourceErr::Length { actual } => Some(TestDomainErr::Length { actual }),
            TestSourceErr::BadOffset { offset } => Some(TestDomainErr::BadOffset { offset }),
            TestSourceErr::Unused => None,
        }
    }
}

impl VerifiedErrorMapper<TestInt, Filter<EvenNonNeg>> for TestMapper {
    type Error = TestDomainErr;

    open spec fn spec_map_error(src: TestSourceErr) -> TestDomainErr {
        match src {
            TestSourceErr::Length { actual } => TestDomainErr::Length { actual },
            TestSourceErr::BadOffset { offset } => TestDomainErr::BadOffset { offset },
            TestSourceErr::Unused => TestDomainErr::Length { actual: 0 },
        }
    }

    fn map_error(rejected: Rejected<TestInt, Filter<EvenNonNeg>>) -> (out: TestDomainErr) {
        let err = rejected.into_err();
        unwrap_proved_some(Self::try_map_source(err))
    }
}

/// Proof witness: distinct negative inputs share `Length { actual: 0 }` while
/// distinct odd offsets produce distinct error models.
proof fn lemma_two_offset_error_mapping()
    ensures
        <Filter<EvenNonNeg> as SpecRule<TestInt>>::spec_error(-1) == <Filter<
            EvenNonNeg,
        > as SpecRule<TestInt>>::spec_error(-5),
        <Filter<EvenNonNeg> as SpecRule<TestInt>>::spec_error(3) != <Filter<EvenNonNeg> as SpecRule<
            TestInt,
        >>::spec_error(5),
{
}

/// Proof witness: `Opaque<T: Copy>` preserves exact model on `verified_clone`.
fn opaque_copy_clone_witness(x: Opaque<u32>) -> (y: Opaque<u32>)
    ensures
        y.model() == x.model(),
{
    x.verified_clone()
}

/// Verified helper constructing `Rejected` solely from `Filter::refine`.
#[cfg_attr(
    not(verus_only),
    expect(
        clippy::unreachable,
        reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
    )
)]
fn refine_and_map_test(raw: TestInt) -> (res: Result<TestInt, TestDomainErr>)
    ensures
        res.is_ok() <==> <Filter<EvenNonNeg> as SpecRule<TestInt>>::spec_admits(raw.model()),
        match res {
            Ok(v) => v == raw,
            Err(e) => e.model() == TestMapper::spec_map_error(
                <Filter<EvenNonNeg> as SpecRule<TestInt>>::spec_error(raw.model()),
            ),
        },
{
    let ghost raw_m = raw.model();
    match <Filter<EvenNonNeg> as Rule<TestInt>>::refine(raw) {
        Ok(v) => Ok(v),
        Err(err) => Err(TestMapper::map_error(Rejected::new(err, Ghost(raw_m)))),
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::{
        EvenNonNeg, TestDomainErr, TestInt, TestMapper, TestSourceErr,
        generic_pure_refine_preserves_identity, opaque_copy_clone_witness, refine_and_map_test,
    };
    use crate::kernel::traits::{Filter, Opaque, Rule};

    #[test]
    fn filter_and_pure_filter_verify_and_execute() {
        assert_eq!(
            generic_pure_refine_preserves_identity::<TestInt, Filter<EvenNonNeg>>(TestInt(4)),
            Ok(TestInt(4))
        );
        assert!(<Filter<EvenNonNeg> as Rule<TestInt>>::accepts(TestInt(0)));
        assert!(!<Filter<EvenNonNeg> as Rule<TestInt>>::accepts(TestInt(-2)));
        assert!(!<Filter<EvenNonNeg> as Rule<TestInt>>::accepts(TestInt(3)));
    }

    #[test]
    fn rejected_into_err_maps_shared_length_and_distinct_offsets() {
        assert_eq!(refine_and_map_test(TestInt(4)), Ok(TestInt(4)));
        let mapped_a = refine_and_map_test(TestInt(-1)).expect_err("negative rejected");
        let mapped_b = refine_and_map_test(TestInt(-5)).expect_err("negative rejected");
        assert_eq!(mapped_a, TestDomainErr::Length { actual: 0 });
        assert_eq!(mapped_a, mapped_b);

        let mapped_3 = refine_and_map_test(TestInt(3)).expect_err("odd rejected");
        let mapped_5 = refine_and_map_test(TestInt(5)).expect_err("odd rejected");
        assert_eq!(mapped_3, TestDomainErr::BadOffset { offset: 3 });
        assert_eq!(mapped_5, TestDomainErr::BadOffset { offset: 5 });
        assert_ne!(mapped_3, mapped_5);
        assert_eq!(TestMapper::try_map_source(TestSourceErr::Unused), None);
    }

    #[test]
    fn opaque_copy_clone_preserves_inner_value() {
        let orig = Opaque(99_u32);
        let cloned = opaque_copy_clone_witness(orig);
        assert_eq!(cloned, orig);
    }
}
