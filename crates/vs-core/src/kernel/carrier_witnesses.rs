//! Layer 0 proof and runtime witnesses for `L0-03` (`Refined<T, R>` carrier,
//! `weaken`, `try_weaken`, `try_map`, pass-through traits, layout/niche,
//! auto-traits, and drop-check).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

use crate::kernel::carrier::Refined;
use crate::kernel::laws::Implies;
use crate::kernel::sealed::EdgeSealed;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::trusted_std::AlwaysValidGate;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WitnessU32(pub u32);

impl Model for WitnessU32 {
    type M = int;

    open spec fn model(&self) -> int {
        self.0 as int
    }
}

impl StableModel for WitnessU32 {

}

impl VerifiedClone for WitnessU32 {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for WitnessU32 {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.0 == other.0
    }
}

impl VerifiedOrd for WitnessU32 {
    open spec fn spec_lt(a: int, b: int) -> bool {
        a < b
    }

    proof fn lemma_ord_irreflexive(a: int) {
    }

    proof fn lemma_ord_transitive(a: int, b: int, c: int) {
    }

    proof fn lemma_ord_total(a: int, b: int) {
    }

    #[expect(
        clippy::comparison_chain,
        reason = "Verus verifies explicit primitive `<` and `>` branches directly"
    )]
    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WitnessErr;

impl Model for WitnessErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Rule admitting values `>= 10`.
pub struct AtLeastTen;

impl SpecRule<WitnessU32> for AtLeastTen {
    type Error = WitnessErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= 10
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val >= 10
    }

    open spec fn spec_error(raw: int) -> WitnessErr {
        WitnessErr
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl Rule<WitnessU32> for AtLeastTen {
    fn refine(value: WitnessU32) -> (res: Result<WitnessU32, WitnessErr>) {
        if value.0 >= 10 {
            Ok(value)
        } else {
            Err(WitnessErr)
        }
    }
}

/// Rule admitting values `>= 1`.
pub struct AtLeastOne;

impl SpecRule<WitnessU32> for AtLeastOne {
    type Error = WitnessErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= 1
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val >= 1
    }

    open spec fn spec_error(raw: int) -> WitnessErr {
        WitnessErr
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl Rule<WitnessU32> for AtLeastOne {
    fn refine(value: WitnessU32) -> (res: Result<WitnessU32, WitnessErr>) {
        if value.0 >= 1 {
            Ok(value)
        } else {
            Err(WitnessErr)
        }
    }
}

impl EdgeSealed<WitnessU32, AtLeastOne> for AtLeastTen {

}

impl Implies<WitnessU32, AtLeastOne> for AtLeastTen {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: int) {
    }

    proof fn lemma_implies_carried(x: int) {
    }
}

/// Proof witness: `weaken` preserves inner value and establishes `AtLeastOne`.
fn witness_weaken(v: Refined<WitnessU32, AtLeastTen>) -> (out: Refined<WitnessU32, AtLeastOne>)
    ensures
        out.model() == v.model(),
        out.model() >= 1,
{
    v.weaken::<AtLeastOne>()
}

/// Proof witness: `try_weaken` statically succeeds when `AtLeastTen` implies `AtLeastOne`.
fn witness_try_weaken_succeeds(v: Refined<WitnessU32, AtLeastTen>) -> (res: Result<
    Refined<WitnessU32, AtLeastOne>,
    WitnessErr,
>)
    ensures
        res.is_ok(),
        res.unwrap().model() == v.model(),
{
    v.try_weaken::<AtLeastOne>()
}

/// Proof witness: `try_map` works cleanly with `#[trigger]` and preserves invariants.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus proves x.0 >= 10 from AtLeastTen before subtracting 5"
)]
fn witness_try_map_sub_five(v: Refined<WitnessU32, AtLeastTen>) -> (res: Result<
    Refined<WitnessU32, AtLeastTen>,
    WitnessErr,
>)
    ensures
        res.is_ok() <==> v.model() >= 15,
{
    v.try_map::<WitnessU32, AtLeastTen, _>(
        |x: WitnessU32| -> (out: WitnessU32)
            requires
                AtLeastTen::spec_carried(x.model()),
            ensures
                out.model() == x.model() - 5,
            { WitnessU32(x.0 - 5) },
    )
}

/// Non-`'static` borrowed carrier proving `Refined` and `try_map` carry no `'static` bound.
pub struct BorrowedRef<'inner>(pub &'inner WitnessU32);

impl Model for BorrowedRef<'_> {
    type M = int;

    open spec fn model(&self) -> int {
        self.0.0 as int
    }
}

impl StableModel for BorrowedRef<'_> {

}

pub struct BorrowedAtLeastOne;

impl SpecRule<BorrowedRef<'_>> for BorrowedAtLeastOne {
    type Error = WitnessErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= 1
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val >= 1
    }

    open spec fn spec_error(raw: int) -> WitnessErr {
        WitnessErr
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl<'inner> Rule<BorrowedRef<'inner>> for BorrowedAtLeastOne {
    fn refine(value: BorrowedRef<'inner>) -> (res: Result<BorrowedRef<'inner>, WitnessErr>) {
        if value.0.0 >= 1 {
            Ok(value)
        } else {
            Err(WitnessErr)
        }
    }
}

/// Proof witness: non-`'static` carrier works end-to-end with `try_new` and `try_map`.
fn witness_borrowed_try_map<'inner>(r: Refined<BorrowedRef<'inner>, BorrowedAtLeastOne>) -> (res:
    Result<Refined<WitnessU32, AtLeastTen>, WitnessErr>)
    ensures
        res.is_ok() <==> r.model() >= 10,
{
    r.try_map::<WitnessU32, AtLeastTen, _>(
        |b: BorrowedRef<'inner>| -> (out: WitnessU32)
            ensures
                out.model() == b.model(),
            { *b.0 },
    )
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::format;
    use core::cell::Cell;
    use core::cmp::Ordering;
    use core::fmt::{self, Display, Formatter};
    use core::hash::{Hash, Hasher};
    use core::mem::{align_of, size_of};
    use core::num::NonZeroU32;
    use core::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

    use super::{
        AtLeastOne, AtLeastTen, BorrowedAtLeastOne, BorrowedRef, WitnessErr, WitnessU32,
        witness_borrowed_try_map, witness_try_map_sub_five, witness_try_weaken_succeeds,
        witness_weaken,
    };
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{
        Model, Opaque, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
    };

    impl Display for WitnessU32 {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            write!(f, "{}", self.0)
        }
    }

    struct ZeroHasher(u64);

    impl Hasher for ZeroHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(31).wrapping_add(u64::from(b));
            }
        }
    }

    struct NonZeroRule;

    impl SpecRule<Opaque<NonZeroU32>> for NonZeroRule {
        type Error = WitnessErr;
    }

    struct DropCounter<'counter>(&'counter AtomicUsize);

    impl Model for DropCounter<'_> {
        type M = ();
    }

    impl StableModel for DropCounter<'_> {}

    impl Drop for DropCounter<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, AtomicOrdering::SeqCst);
        }
    }

    struct DropRule;

    impl SpecRule<DropCounter<'_>> for DropRule {
        type Error = WitnessErr;
    }

    /// Non-Send/non-Sync phantom rule type to prove `RuleMarker<R>` is variance-neutral
    /// and does NOT poison `Refined<T, R>`'s auto-traits (`Send`/`Sync`/`Unpin`).
    struct NonSendRule(core::marker::PhantomData<*const Cell<u8>>);

    impl SpecRule<WitnessU32> for NonSendRule {
        type Error = WitnessErr;
    }

    fn assert_send_sync_unpin<T: Send + Sync + Unpin>() {}

    fn assert_stable<T: Model + StableModel>() {}

    #[test]
    fn refined_try_new_weaken_try_weaken_and_try_map() {
        assert_eq!(
            Refined::<WitnessU32, AtLeastTen>::try_new(WitnessU32(9)),
            Err(WitnessErr)
        );
        let ten = Refined::<WitnessU32, AtLeastTen>::try_new(WitnessU32(10))
            .expect("10 satisfies AtLeastTen");
        assert_eq!(ten.as_inner(), &WitnessU32(10));
        assert_eq!(ten.as_ref(), &WitnessU32(10));

        let weakened = witness_weaken(ten);
        assert_eq!(weakened.into_inner(), WitnessU32(10));

        let try_weakened = witness_try_weaken_succeeds(ten).expect("AtLeastTen implies AtLeastOne");
        assert_eq!(try_weakened.into_inner(), WitnessU32(10));

        let one = Refined::<WitnessU32, AtLeastOne>::try_new(WitnessU32(1))
            .expect("1 satisfies AtLeastOne");
        assert_eq!(one.try_weaken::<AtLeastTen>(), Err(WitnessErr));
        assert_eq!(
            Refined::<WitnessU32, AtLeastOne>::try_new(WitnessU32(0)),
            Err(WitnessErr)
        );

        assert_eq!(witness_try_map_sub_five(ten), Err(WitnessErr));
        let twenty = Refined::<WitnessU32, AtLeastTen>::try_new(WitnessU32(20))
            .expect("20 satisfies AtLeastTen");
        let fifteen = witness_try_map_sub_five(twenty).expect("20 - 5 = 15 >= 10");
        assert_eq!(fifteen.into_inner(), WitnessU32(15));
    }

    #[test]
    fn refined_supports_non_static_borrowed_carriers() {
        let local_zero = WitnessU32(0);
        let local_five = WitnessU32(5);
        let local_twelve = WitnessU32(12);

        assert_eq!(
            Refined::<BorrowedRef<'_>, BorrowedAtLeastOne>::try_new(BorrowedRef(&local_zero)).err(),
            Some(WitnessErr)
        );

        let r5 = Refined::<BorrowedRef<'_>, BorrowedAtLeastOne>::try_new(BorrowedRef(&local_five))
            .expect("5 >= 1");
        assert_eq!(witness_borrowed_try_map(r5), Err(WitnessErr));

        let r12 =
            Refined::<BorrowedRef<'_>, BorrowedAtLeastOne>::try_new(BorrowedRef(&local_twelve))
                .expect("12 >= 1");
        assert_eq!(
            witness_borrowed_try_map(r12).map(Refined::into_inner),
            Ok(WitnessU32(12))
        );
    }

    #[test]
    fn refined_pass_through_traits_and_verified_ops() {
        let a = Refined::<WitnessU32, AtLeastTen>::try_new(WitnessU32(10)).expect("valid");
        let b = Refined::<WitnessU32, AtLeastTen>::try_new(WitnessU32(20)).expect("valid");
        let a_copy = a;
        #[expect(
            clippy::clone_on_copy,
            reason = "explicitly testing Clone impl on Copy Refined"
        )]
        let a_clone = Clone::clone(&a_copy);
        assert_eq!(a_clone, a);
        assert!(a.verified_eq(&a_clone));
        assert!(!a.verified_eq(&b));
        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a_clone), Ordering::Equal);
        assert_eq!(a.partial_cmp(&b), Some(Ordering::Less));
        assert_eq!(a.cmp(&b), Ordering::Less);
        assert_eq!(format!("{a:?}"), "WitnessU32(10)");
        assert_eq!(format!("{a}"), "10");

        let mut h1 = ZeroHasher(0);
        let mut h2 = ZeroHasher(0);
        a.hash(&mut h1);
        a.as_inner().hash(&mut h2);
        assert_eq!(h1.finish(), h2.finish());

        // Exercise WitnessU32 VerifiedClone directly as well.
        assert_eq!(a.as_inner().verified_clone(), WitnessU32(10));
    }

    #[test]
    fn refined_layout_niche_auto_traits_and_drop_check() {
        // Exact size, alignment, and niche optimization preservation (`VS-CORE-03`).
        assert_eq!(
            size_of::<Refined<Opaque<NonZeroU32>, NonZeroRule>>(),
            size_of::<NonZeroU32>()
        );
        assert_eq!(
            align_of::<Refined<Opaque<NonZeroU32>, NonZeroRule>>(),
            align_of::<NonZeroU32>()
        );
        assert_eq!(
            size_of::<Option<Refined<Opaque<NonZeroU32>, NonZeroRule>>>(),
            size_of::<Option<NonZeroU32>>()
        );

        // RuleMarker<R> uses `fn() -> R`, so non-Send/non-Sync R does not poison auto-traits.
        assert_send_sync_unpin::<Refined<WitnessU32, NonSendRule>>();

        // Drop-check executes inner `Drop` exactly once when Refined goes out of scope.
        let drops = AtomicUsize::new(0);
        let refined: Refined<DropCounter<'_>, DropRule> = Refined::from_proven(DropCounter(&drops));
        assert_eq!(refined.as_inner().0.load(AtomicOrdering::SeqCst), 0);
        drop(refined);
        assert_eq!(drops.load(AtomicOrdering::SeqCst), 1);

        assert_stable::<Refined<WitnessU32, AtLeastTen>>();
    }
}
