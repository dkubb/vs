//! Layer 1 proof and runtime witnesses for `L1-03a` (`primitive/collection.rs`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

#[cfg(verus_only)]
use crate::composition::ErrorLift;
use crate::composition::{And, LiftErr, MapErr};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{Rejected, VerifiedErrorMapper, unwrap_proved_some};
use crate::kernel::traits::{
    Check, Filter, Model, Rule, SpecRule, StableModel, VerifiedEq, VerifiedOrd,
};
use crate::primitive::collection::{
    AllItems, AndCollection, AnyOf, CollectionError, CollectionLenLift, Distinct, IdentityKey,
    ItemPredicate, KeyFn, LenItems, NonEmptyVec, NoneOf, Sorted, UniqueByKey,
};
#[cfg(verus_only)]
use crate::primitive::collection::{PushError, lemma_sorted_pairwise, spec_seq_lt_at};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::fmt::{self, Display, Formatter};
use core::num::NonZeroUsize;
use vstd::prelude::*;

verus! {

/// Local item error for `L1-03a` collection witnesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ItemErr {
    /// Element was zero or negative (or empty string).
    Invalid,
}

impl Model for ItemErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for ItemErr {

}

/// Non-`'static` borrowed element carrier proving `Distinct`, `Sorted`, and
/// `Vec<T>` ordering carry no `T: 'static` bound (`VS-CORE-04`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BorrowedTag<'tag>(pub &'tag u32);

impl Model for BorrowedTag<'_> {
    type M = int;

    open spec fn model(&self) -> int {
        *self.0 as int
    }
}

impl StableModel for BorrowedTag<'_> {

}

impl VerifiedEq for BorrowedTag<'_> {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        *self.0 == *other.0
    }
}

impl VerifiedOrd for BorrowedTag<'_> {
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
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        if *self.0 < *other.0 {
            Ordering::Less
        } else if *self.0 > *other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

/// Pure borrowed `&str` check: non-empty string (`s.len() > 0`).
pub struct NonEmptyStrCheck;

impl Check<&str> for NonEmptyStrCheck {
    type Error = ItemErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        raw.len() > 0
    }

    open spec fn spec_error(_raw: Seq<char>) -> ItemErr {
        ItemErr::Invalid
    }

    fn check(v: &&str) -> (res: Result<(), ItemErr>) {
        if v.is_empty() {
            Err(ItemErr::Invalid)
        } else {
            Ok(())
        }
    }
}

/// Pure `i32` check: strictly positive (`v > 0`).
pub struct PosI32Check;

impl Check<i32> for PosI32Check {
    type Error = ItemErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw > 0
    }

    open spec fn spec_error(_raw: int) -> ItemErr {
        ItemErr::Invalid
    }

    fn check(v: &i32) -> (res: Result<(), ItemErr>) {
        if *v > 0 {
            Ok(())
        } else {
            Err(ItemErr::Invalid)
        }
    }
}

/// Canonicalising `i32` rule: rejects `0` and `i32::MIN`, maps negative values
/// to `-raw`. NOT a `PureFilter`.
pub struct AbsPosI32;

impl SpecRule<i32> for AbsPosI32 {
    type Error = ItemErr;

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

    open spec fn spec_error(_raw: int) -> ItemErr {
        ItemErr::Invalid
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl Rule<i32> for AbsPosI32 {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "raw != i32::MIN is checked before negation and proved by Verus"
    )]
    fn refine(raw: i32) -> (res: Result<i32, ItemErr>) {
        if raw == 0 || raw == i32::MIN {
            Err(ItemErr::Invalid)
        } else if raw < 0 {
            Ok(-raw)
        } else {
            Ok(raw)
        }
    }
}

/// Key extractor on borrowed `&str` projecting UTF-8 byte length (zero-copy,
/// no `'static` bound).
pub struct StrByteLenKey;

impl KeyFn<&str> for StrByteLenKey {
    type Key = usize;

    open spec fn spec_key(item: Seq<char>) -> int {
        vstd::utf8::encode_utf8(item).len() as int
    }

    #[expect(
        clippy::needless_as_bytes,
        reason = "Verus links str::as_bytes().len() directly to encode_utf8(s@).len()"
    )]
    fn keys_eq(a: &&str, b: &&str) -> (eq: bool) {
        let la = a.as_bytes().len();
        let lb = b.as_bytes().len();
        la.verified_eq(&lb)
    }

    #[expect(
        clippy::needless_as_bytes,
        reason = "Verus links str::as_bytes().len() directly to encode_utf8(s@).len()"
    )]
    fn keys_cmp(a: &&str, b: &&str) -> (ord: Ordering) {
        let la = a.as_bytes().len();
        let lb = b.as_bytes().len();
        la.verified_cmp(&lb)
    }
}

/// Key extractor on `(u32, i32)` projecting the first tuple element (`u32`).
pub struct PairFirstKey;

impl KeyFn<(u32, i32)> for PairFirstKey {
    type Key = u32;

    open spec fn spec_key(item: (int, int)) -> int {
        item.0
    }

    fn keys_eq(a: &(u32, i32), b: &(u32, i32)) -> (eq: bool) {
        a.0.verified_eq(&b.0)
    }

    fn keys_cmp(a: &(u32, i32), b: &(u32, i32)) -> (ord: Ordering) {
        a.0.verified_cmp(&b.0)
    }
}

/// Predicate matching empty borrowed `&str`.
pub struct EmptyStrPred;

impl ItemPredicate<&str> for EmptyStrPred {
    open spec fn spec_matches(item: Seq<char>) -> bool {
        item.len() == 0
    }

    fn matches(item: &&str) -> (matched: bool) {
        item.is_empty()
    }
}

/// Predicate matching even `i32` values.
pub struct EvenI32Pred;

impl ItemPredicate<i32> for EvenI32Pred {
    open spec fn spec_matches(item: int) -> bool {
        item % 2 == 0
    }

    #[expect(
        clippy::integer_division_remainder_used,
        reason = "witness predicate checks parity modulo 2"
    )]
    fn matches(item: &i32) -> (matched: bool) {
        *item % 2 == 0
    }
}

/// Identity mapper on `CollectionError<Infallible>` exercising `MapErr`
/// propagation of `NonEmptyCollection`.
pub struct IdentityLenMapper;

impl VerifiedErrorMapper<Vec<i32>, LenItems<1, 4>> for IdentityLenMapper {
    type Error = CollectionError<Infallible>;

    open spec fn spec_map_error(
        src: crate::primitive::collection::SpecCollectionError<Infallible>,
    ) -> crate::primitive::collection::SpecCollectionError<Infallible> {
        src
    }

    fn map_error(rejected: Rejected<Vec<i32>, LenItems<1, 4>>) -> (out: CollectionError<
        Infallible,
    >) {
        rejected.into_err()
    }
}

/// Verus proof witness exercising borrowed `Vec<&'buf str>` across `LenItems`,
/// `AndCollection<LenItems, AllItems>`, `UniqueByKey`, `Sorted`, `NoneOf`,
/// `AnyOf`, `map_items`, `first`/`last`/`split_first`, `try_push`, and
/// `try_extend` without any `'static` bound.
pub fn witness_borrowed_str_collections<'buf>(a: &'buf str, b: &'buf str, empty: &'buf str)
    requires
        a@.len() > 0,
        b@.len() > 0,
        empty@.len() == 0,
        vstd::utf8::encode_utf8(a@).len() < vstd::utf8::encode_utf8(b@).len(),
{
    let mut bounded = unwrap_proved_some(
        Refined::<Vec<&'buf str>, NonEmptyVec<3>>::try_new(vec![a]).ok(),
    );
    let _head = bounded.first();
    let _tail_item = bounded.last();
    let (_split_h, _split_t) = bounded.split_first();
    proof {
        assert(_head.model() == a.model());
        assert(_tail_item.model() == a.model());
        assert(_split_h.model() == a.model());
        assert(_split_t@.len() == 0);
    }

    let _push_res = bounded.try_push(b);
    let _extend_res = bounded.try_extend(vec![a]);
    let _overflow_res = bounded.try_push(b);
    proof {
        assert(_push_res is Ok || _push_res is Err);
        assert(_extend_res is Ok || _extend_res is Err);
        assert(_overflow_res is Ok || _overflow_res is Err);
    }

    let _mapped: Refined<Vec<usize>, NonEmptyVec<3>> = bounded.map_items(|s: &'buf str| s.len());
    proof {
        assert(_mapped.model().len() >= 1);
    }

    let composed = unwrap_proved_some(
        Refined::<
            Vec<&'buf str>,
            AndCollection<LenItems<1, 4>, AllItems<Filter<NonEmptyStrCheck>>, ItemErr>,
        >::try_new(vec![a, b]).ok(),
    );
    let _c_first = composed.first();
    let _c_last = composed.last();
    let _c_split = composed.split_first();

    let _uniq = unwrap_proved_some(
        Refined::<Vec<&'buf str>, UniqueByKey<StrByteLenKey>>::try_new(vec![a, b]).ok(),
    );
    let _sorted = unwrap_proved_some(
        Refined::<Vec<&'buf str>, Sorted<StrByteLenKey>>::try_new(vec![a, b]).ok(),
    );
    proof {
        lemma_sorted_pairwise::<&'buf str, StrByteLenKey>(_sorted.model(), 0, 1);
    }
    let _none = unwrap_proved_some(
        Refined::<Vec<&'buf str>, NoneOf<EmptyStrPred>>::try_new(vec![a, b]).ok(),
    );
    let raw_any = vec![a, empty];
    proof {
        assert(EmptyStrPred::spec_matches(raw_any.model()[1]));
    }
    let any = unwrap_proved_some(
        Refined::<Vec<&'buf str>, AnyOf<EmptyStrPred>>::try_new(raw_any).ok(),
    );
    let _any_first = any.first();
}

/// Verus proof witness exercising non-`'static` borrowed `BorrowedTag<'tag>` with
/// `Distinct`, `Sorted<IdentityKey>`, `AndCollection<..., Infallible>`, and
/// `Vec` `VerifiedEq` / `VerifiedOrd`.
#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "witness intentionally takes &'tag u32 to construct non-'static BorrowedTag<'tag>"
)]
pub fn witness_borrowed_tag_distinct_sorted<'tag>(x: &'tag u32, y: &'tag u32)
    requires
        *x < *y,
{
    let tx = BorrowedTag(x);
    let ty = BorrowedTag(y);
    let v1 = vec![tx, ty];
    let v2 = vec![tx, ty];
    let v3 = vec![ty];
    let _eq = v1.verified_eq(&v2);
    let _ord = v1.verified_cmp(&v3);
    proof {
        assert(_eq);
        assert(spec_seq_lt_at::<BorrowedTag<'tag>>(v1.model(), v3.model(), 0));
        assert(_ord == Ordering::Less);
    }

    let _dist = unwrap_proved_some(
        Refined::<Vec<BorrowedTag<'tag>>, Distinct>::try_new(vec![tx, ty]).ok(),
    );
    let _sorted = unwrap_proved_some(
        Refined::<Vec<BorrowedTag<'tag>>, Sorted<IdentityKey>>::try_new(vec![tx, ty]).ok(),
    );
    let _combined = unwrap_proved_some(
        Refined::<
            Vec<BorrowedTag<'tag>>,
            AndCollection<LenItems<1, 4>, Distinct, Infallible>,
        >::try_new(vec![tx, ty]).ok(),
    );
}

/// Verus proof witness covering `AndCollection` with canonicalising `AllItems`
/// (`AbsPosI32`), pure `AllItems` after every structural rule, and every
/// `NonEmptyCollection` adapter (`And`, `LiftErr`, `MapErr`).
pub fn witness_compositions_and_non_empty_adapters() {
    let canon = unwrap_proved_some(
        Refined::<Vec<i32>, AndCollection<LenItems<1, 4>, AllItems<AbsPosI32>, ItemErr>>::try_new(
            vec![-3, 5],
        ).ok(),
    );
    let _first = canon.first();
    proof {
        assert(*_first == 3);
    }

    let and_ne = unwrap_proved_some(
        Refined::<Vec<i32>, And<LenItems<1, 4>, Distinct>>::try_new(vec![1, 2]).ok(),
    );
    let _and_first = and_ne.first();

    let lifted_ne = unwrap_proved_some(
        Refined::<
            Vec<i32>,
            LiftErr<LenItems<1, 4>, CollectionLenLift, CollectionError<ItemErr>>,
        >::try_new(vec![7]).ok(),
    );
    let _lifted_last = lifted_ne.last();

    let mapped_ne = unwrap_proved_some(
        Refined::<Vec<i32>, MapErr<LenItems<1, 4>, IdentityLenMapper>>::try_new(vec![9]).ok(),
    );
    let _mapped_split = mapped_ne.split_first();

    let _w_dist = unwrap_proved_some(
        Refined::<
            Vec<i32>,
            AndCollection<Distinct, AllItems<Filter<PosI32Check>>, ItemErr>,
        >::try_new(vec![1, 2]).ok(),
    );
    let _w_uniq = unwrap_proved_some(
        Refined::<
            Vec<(u32, i32)>,
            AndCollection<UniqueByKey<PairFirstKey>, AllItems<Filter<PosPairCheck>>, ItemErr>,
        >::try_new(vec![(1, 10), (2, 20)]).ok(),
    );
    let _w_sort = unwrap_proved_some(
        Refined::<
            Vec<i32>,
            AndCollection<Sorted<IdentityKey>, AllItems<Filter<PosI32Check>>, ItemErr>,
        >::try_new(vec![1, 2]).ok(),
    );
    let _w_none = unwrap_proved_some(
        Refined::<
            Vec<i32>,
            AndCollection<NoneOf<EvenI32Pred>, AllItems<Filter<PosI32Check>>, ItemErr>,
        >::try_new(vec![1, 3]).ok(),
    );
    let _w_any = unwrap_proved_some(
        Refined::<
            Vec<i32>,
            AndCollection<AnyOf<EvenI32Pred>, AllItems<Filter<PosI32Check>>, ItemErr>,
        >::try_new(vec![1, 2]).ok(),
    );
}

/// Pure check on `(u32, i32)` requiring `pair.1 > 0`.
pub struct PosPairCheck;

impl Check<(u32, i32)> for PosPairCheck {
    type Error = ItemErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: (int, int)) -> bool {
        raw.1 > 0
    }

    open spec fn spec_error(_raw: (int, int)) -> ItemErr {
        ItemErr::Invalid
    }

    fn check(v: &(u32, i32)) -> (res: Result<(), ItemErr>) {
        if v.1 > 0 {
            Ok(())
        } else {
            Err(ItemErr::Invalid)
        }
    }
}

/// Verus proof witness verifying receiver preservation on `try_push` and
/// `try_extend` overflow and allocator failure paths.
pub fn witness_checked_mutations_receiver_preservation() {
    let mut v = unwrap_proved_some(Refined::<Vec<i32>, LenItems<1, 2>>::try_new(vec![10]).ok());
    let ghost m0 = v.model();
    let max_nz = unwrap_proved_some(NonZeroUsize::new(usize::MAX));
    let _r_alloc = v.try_push_with_reserve(20, max_nz);
    proof {
        assert(_r_alloc.is_err() ==> v.model() == m0);
    }

    let mut v_full = unwrap_proved_some(
        Refined::<Vec<i32>, LenItems<1, 2>>::try_new(vec![10, 20]).ok(),
    );
    let ghost m1 = v_full.model();
    let _r_full = v_full.try_push(30);
    proof {
        assert(_r_full == Err(PushError::CapacityFull { payload: 30, max: 2 }));
        assert(v_full.model() == m1);
    }

    let _r_ext_full = v_full.try_extend(vec![40]);
    proof {
        assert(_r_ext_full is Err);
        assert(v_full.model() == m1);
    }

    let mut v2 = unwrap_proved_some(Refined::<Vec<i32>, LenItems<0, 4>>::try_new(vec![1]).ok());
    let ghost m2 = v2.model();
    let _r_ext_alloc = v2.try_extend_with_reserve(vec![2, 3], usize::MAX);
    proof {
        assert(_r_ext_alloc.is_err() ==> v2.model() == m2);
    }
    ;
}

/// Proof lemma exercising `CollectionLenLift::spec_lift` across all inhabited
/// `SpecCollectionError<Infallible>` variants, including `E = Infallible`.
pub proof fn lemma_collection_len_lift_witness(n: int)
    ensures
        <CollectionLenLift as ErrorLift<
            CollectionError<Infallible>,
            CollectionError<Infallible>,
        >>::spec_lift(
            crate::primitive::collection::SpecCollectionError::LenOutOfRange { actual: n },
        ) == (crate::primitive::collection::SpecCollectionError::LenOutOfRange { actual: n }),
{
}

} // verus!
impl Display for ItemErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid => f.write_str("invalid item"),
        }
    }
}

impl core::error::Error for ItemErr {}

#[cfg(test)]
mod tests {
    use super::{
        AbsPosI32, BorrowedTag, EvenI32Pred, IdentityLenMapper, ItemErr, NonEmptyStrCheck,
        PairFirstKey, PosI32Check, PosPairCheck, StrByteLenKey, witness_borrowed_str_collections,
        witness_borrowed_tag_distinct_sorted, witness_checked_mutations_receiver_preservation,
        witness_compositions_and_non_empty_adapters,
    };
    use crate::composition::{And, ErrorLift, LiftErr, MapErr};
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Filter, Model, Rule, StableModel, VerifiedEq, VerifiedOrd};
    use crate::primitive::collection::{
        AllItems, AndCollection, AnyOf, CollectionError, CollectionLenLift, Distinct, IdentityKey,
        LenItems, NonEmptyVec, NoneOf, PushError, Sorted, UniqueByKey,
    };
    use alloc::format;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::cmp::Ordering;
    use core::convert::Infallible;
    use core::error::Error as _;
    use core::num::NonZeroUsize;

    /// Zero-sized unit wrapper implementing `Model` + `StableModel` to test
    /// overflow-free `batch.len() <= MAX - len` at `MAX == usize::MAX`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct ZstUnit;

    impl Model for ZstUnit {
        type M = ();
    }

    impl StableModel for ZstUnit {}

    /// Iterator with controllable `size_hint` for exercising staging
    /// pre-reservation (`(0, None)` unhinted vs `(usize::MAX, None)` OOM).
    struct HintedIter<I> {
        inner: I,
        hint: usize,
    }

    impl<I: Iterator> Iterator for HintedIter<I> {
        type Item = I::Item;

        fn next(&mut self) -> Option<Self::Item> {
            self.inner.next()
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.hint, None)
        }
    }

    #[test]
    fn vec_verified_eq_and_ord_cover_all_cases() {
        let empty: Vec<i32> = vec![];
        let a = vec![1, 2];
        let b = vec![1, 2];
        let c = vec![1, 3];
        let d = vec![1, 2, 0];

        assert!(empty.verified_eq(&empty));
        assert!(a.verified_eq(&b));
        assert!(!a.verified_eq(&c));
        assert!(!a.verified_eq(&d));

        assert_eq!(empty.verified_cmp(&empty), Ordering::Equal);
        assert_eq!(empty.verified_cmp(&a), Ordering::Less);
        assert_eq!(a.verified_cmp(&empty), Ordering::Greater);
        assert_eq!(a.verified_cmp(&b), Ordering::Equal);
        assert_eq!(a.verified_cmp(&c), Ordering::Less);
        assert_eq!(c.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&d), Ordering::Less);
        assert_eq!(d.verified_cmp(&a), Ordering::Greater);

        // Nested Vec<Vec<i32>> ordering:
        let nested_lo = vec![vec![1], vec![2, 3]];
        let nested_hi = vec![vec![1], vec![2, 4]];
        assert!(!nested_lo.verified_eq(&nested_hi));
        assert_eq!(nested_lo.verified_cmp(&nested_hi), Ordering::Less);
        assert_eq!(nested_hi.verified_cmp(&nested_lo), Ordering::Greater);
        assert_eq!(nested_lo.verified_cmp(&nested_lo), Ordering::Equal);
    }

    #[test]
    fn borrowed_str_and_borrowed_tag_witnesses_run() {
        let s1 = alloc::string::String::from("a");
        let s2 = alloc::string::String::from("bb");
        let s_empty = alloc::string::String::new();
        witness_borrowed_str_collections(s1.as_str(), s2.as_str(), s_empty.as_str());

        let n1 = 10_u32;
        let n2 = 20_u32;
        witness_borrowed_tag_distinct_sorted(&n1, &n2);
        // Exercise remaining branches of BorrowedTag::verified_cmp and verified_eq.
        let t1 = BorrowedTag(&n1);
        let t2 = BorrowedTag(&n2);
        assert!(!t1.verified_eq(&t2));
        assert_eq!(t1.verified_cmp(&t1), Ordering::Equal);
        assert_eq!(t2.verified_cmp(&t1), Ordering::Greater);
    }

    #[test]
    fn len_items_and_non_empty_vec_boundaries() {
        type R = LenItems<1, 3>;
        assert_eq!(
            Refined::<Vec<i32>, R>::try_new(vec![]).expect_err("empty rejects LenItems<1, 3>"),
            CollectionError::LenOutOfRange { actual: 0 }
        );
        let one = Refined::<Vec<i32>, R>::try_new(vec![10]).expect("len 1 admitted");
        assert_eq!(one.as_inner(), &[10]);
        let three =
            Refined::<Vec<i32>, NonEmptyVec<3>>::try_new(vec![1, 2, 3]).expect("len 3 admitted");
        assert_eq!(three.as_inner(), &[1, 2, 3]);
        assert_eq!(
            Refined::<Vec<i32>, R>::try_new(vec![1, 2, 3, 4])
                .expect_err("len 4 rejects LenItems<1, 3>"),
            CollectionError::LenOutOfRange { actual: 4 }
        );

        let zero_only = Refined::<Vec<i32>, LenItems<0, 0>>::try_new(vec![])
            .expect("empty admitted for LenItems<0, 0>");
        assert_eq!(zero_only.as_inner().as_slice(), &[0_i32; 0]);
    }

    #[test]
    fn all_items_pure_and_canonicalising_and_first_bad_index() {
        let empty = Refined::<Vec<i32>, AllItems<Filter<PosI32Check>>>::try_new(vec![])
            .expect("empty admitted by AllItems");
        assert_eq!(empty.as_inner().as_slice(), &[0_i32; 0]);

        let pure_ok = Refined::<Vec<i32>, AllItems<Filter<PosI32Check>>>::try_new(vec![1, 2, 3])
            .expect("all positive admitted");
        assert_eq!(pure_ok.as_inner(), &[1, 2, 3]);

        let pure_err = Refined::<Vec<i32>, AllItems<Filter<PosI32Check>>>::try_new(vec![1, -2, -3])
            .expect_err("negative items reject");
        assert_eq!(
            pure_err,
            CollectionError::BadItem {
                index: 1,
                source: ItemErr::Invalid,
            }
        );

        let canon = Refined::<Vec<i32>, AllItems<AbsPosI32>>::try_new(vec![-5, 2, -9])
            .expect("non-zero canonicalises");
        assert_eq!(canon.as_inner(), &[5, 2, 9]);
        // Idempotence on carried output:
        let again = Refined::<Vec<i32>, AllItems<AbsPosI32>>::try_new(canon.into_inner())
            .expect("carried value is idempotent");
        assert_eq!(again.as_inner(), &[5, 2, 9]);

        assert_eq!(
            Refined::<Vec<i32>, AllItems<AbsPosI32>>::try_new(vec![-5, 0, -1])
                .expect_err("zero at index 1 rejects"),
            CollectionError::BadItem {
                index: 1,
                source: ItemErr::Invalid,
            }
        );
        assert_eq!(
            Refined::<Vec<i32>, AllItems<AbsPosI32>>::try_new(vec![i32::MIN])
                .expect_err("i32::MIN at index 0 rejects"),
            CollectionError::BadItem {
                index: 0,
                source: ItemErr::Invalid,
            }
        );
    }

    #[test]
    fn unique_by_key_and_distinct() {
        // UniqueByKey:
        assert_eq!(
            Refined::<Vec<(u32, i32)>, UniqueByKey<PairFirstKey>>::try_new(vec![])
                .expect("empty unique")
                .as_inner()
                .as_slice(),
            []
        );
        assert_eq!(
            Refined::<Vec<(u32, i32)>, UniqueByKey<PairFirstKey>>::try_new(vec![(1, 10)])
                .expect("singleton unique")
                .as_inner()
                .as_slice(),
            [(1, 10)]
        );
        assert_eq!(
            Refined::<Vec<(u32, i32)>, UniqueByKey<PairFirstKey>>::try_new(vec![(1, 10), (2, 10)])
                .expect("distinct keys admitted")
                .as_inner()
                .as_slice(),
            [(1, 10), (2, 10)]
        );
        assert_eq!(
            Refined::<Vec<(u32, i32)>, UniqueByKey<PairFirstKey>>::try_new(vec![
                (1, 10),
                (2, 20),
                (1, 30),
                (2, 40),
            ])
            .expect_err("duplicate key at index 2 rejects"),
            CollectionError::DuplicateKey { index: 2 }
        );

        // Distinct:
        assert_eq!(
            Refined::<Vec<i32>, Distinct>::try_new(vec![])
                .expect("empty distinct")
                .as_inner()
                .as_slice(),
            &[0_i32; 0]
        );
        assert_eq!(
            Refined::<Vec<i32>, Distinct>::try_new(vec![1])
                .expect("singleton distinct")
                .as_inner()
                .as_slice(),
            [1]
        );
        assert_eq!(
            Refined::<Vec<i32>, Distinct>::try_new(vec![1, 2, 3])
                .expect("distinct items")
                .as_inner()
                .as_slice(),
            [1, 2, 3]
        );
        assert_eq!(
            Refined::<Vec<i32>, Distinct>::try_new(vec![1, 2, 2, 1])
                .expect_err("duplicate at index 2 rejects"),
            CollectionError::DuplicateKey { index: 2 }
        );

        // Also cover IdentityKey::keys_eq directly via UniqueByKey<IdentityKey>:
        assert_eq!(
            Refined::<Vec<i32>, UniqueByKey<IdentityKey>>::try_new(vec![1, 2])
                .expect("distinct identity keys")
                .as_inner()
                .as_slice(),
            [1, 2]
        );
        assert_eq!(
            Refined::<Vec<i32>, UniqueByKey<IdentityKey>>::try_new(vec![1, 1])
                .expect_err("duplicate at index 1 rejects"),
            CollectionError::DuplicateKey { index: 1 }
        );
    }

    #[test]
    fn sorted_identity_and_custom_keys() {
        // Sorted<IdentityKey> (default) and Sorted<PairFirstKey>:
        assert_eq!(
            Refined::<Vec<i32>, Sorted>::try_new(vec![])
                .expect("empty sorted")
                .as_inner()
                .as_slice(),
            &[0_i32; 0]
        );
        assert_eq!(
            Refined::<Vec<i32>, Sorted>::try_new(vec![5])
                .expect("singleton sorted")
                .as_inner()
                .as_slice(),
            [5]
        );
        assert_eq!(
            Refined::<Vec<i32>, Sorted>::try_new(vec![1, 2, 2, 4])
                .expect("non-decreasing sorted")
                .as_inner()
                .as_slice(),
            [1, 2, 2, 4]
        );
        assert_eq!(
            Refined::<Vec<i32>, Sorted>::try_new(vec![1, 3, 2, 0])
                .expect_err("unsorted at index 2 rejects"),
            CollectionError::Unsorted { index: 2 }
        );

        assert_eq!(
            Refined::<Vec<(u32, i32)>, Sorted<PairFirstKey>>::try_new(vec![
                (1, 99),
                (1, -5),
                (2, 0),
            ])
            .expect("sorted by first key")
            .as_inner()
            .as_slice(),
            [(1, 99), (1, -5), (2, 0)]
        );
        assert_eq!(
            Refined::<Vec<(u32, i32)>, Sorted<PairFirstKey>>::try_new(vec![(2, 0), (1, 99)])
                .expect_err("unsorted at index 1 rejects"),
            CollectionError::Unsorted { index: 1 }
        );

        // Cover StrByteLenKey::keys_eq / keys_cmp equal and greater branches:
        assert_eq!(
            Refined::<Vec<&str>, UniqueByKey<StrByteLenKey>>::try_new(vec!["a", "bb"])
                .expect("distinct byte lengths")
                .as_inner()
                .as_slice(),
            ["a", "bb"]
        );
        assert_eq!(
            Refined::<Vec<&str>, UniqueByKey<StrByteLenKey>>::try_new(vec!["a", "b"])
                .expect_err("equal len key at index 1 rejects"),
            CollectionError::DuplicateKey { index: 1 }
        );
        assert_eq!(
            Refined::<Vec<&str>, Sorted<StrByteLenKey>>::try_new(vec!["a", "b", "cc"])
                .expect("non-decreasing byte lengths")
                .as_inner()
                .as_slice(),
            ["a", "b", "cc"]
        );
        assert_eq!(
            Refined::<Vec<&str>, Sorted<StrByteLenKey>>::try_new(vec!["bb", "a"])
                .expect_err("decreasing len key at index 1 rejects"),
            CollectionError::Unsorted { index: 1 }
        );
    }

    #[test]
    fn none_of_and_any_of_cover_boundaries() {
        assert_eq!(
            Refined::<Vec<i32>, NoneOf<EvenI32Pred>>::try_new(vec![])
                .expect("empty NoneOf")
                .as_inner()
                .as_slice(),
            &[0_i32; 0]
        );
        assert_eq!(
            Refined::<Vec<i32>, NoneOf<EvenI32Pred>>::try_new(vec![1, 3, 5])
                .expect("odd items pass NoneOf")
                .as_inner()
                .as_slice(),
            [1, 3, 5]
        );
        assert_eq!(
            Refined::<Vec<i32>, NoneOf<EvenI32Pred>>::try_new(vec![1, 4, 6])
                .expect_err("even item at index 1 rejects"),
            CollectionError::ForbiddenItem { index: 1 }
        );

        assert_eq!(
            Refined::<Vec<i32>, AnyOf<EvenI32Pred>>::try_new(vec![])
                .expect_err("empty rejects AnyOf"),
            CollectionError::NoneMatched
        );
        assert_eq!(
            Refined::<Vec<i32>, AnyOf<EvenI32Pred>>::try_new(vec![1, 3, 5])
                .expect_err("all-odd rejects AnyOf"),
            CollectionError::NoneMatched
        );
        let any_ok = Refined::<Vec<i32>, AnyOf<EvenI32Pred>>::try_new(vec![1, 4, 5])
            .expect("contains even item");
        assert_eq!(*any_ok.first(), 1);
        assert_eq!(*any_ok.last(), 5);
        assert_eq!(any_ok.split_first(), (&1, &[4, 5][..]));
    }

    #[test]
    fn compositions_and_non_empty_adapters_and_error_paths() {
        type LenAndPos = AndCollection<LenItems<1, 3>, AllItems<Filter<PosI32Check>>, ItemErr>;
        type LenAndDistinct = AndCollection<LenItems<1, 3>, Distinct>;

        witness_compositions_and_non_empty_adapters();

        // Exercise error paths of AndCollection<LenItems, AllItems> and identity EI = Infallible:
        assert_eq!(
            Refined::<Vec<i32>, LenAndPos>::try_new(vec![]).expect_err("empty rejects length"),
            CollectionError::LenOutOfRange { actual: 0 }
        );
        assert_eq!(
            Refined::<Vec<i32>, LenAndPos>::try_new(vec![1, -2])
                .expect_err("negative rejects item"),
            CollectionError::BadItem {
                index: 1,
                source: ItemErr::Invalid,
            }
        );

        assert_eq!(
            Refined::<Vec<i32>, LenAndDistinct>::try_new(vec![]).expect_err("empty rejects"),
            CollectionError::LenOutOfRange { actual: 0 }
        );
        assert_eq!(
            Refined::<Vec<i32>, LenAndDistinct>::try_new(vec![1, 1])
                .expect_err("duplicate rejects"),
            CollectionError::DuplicateKey { index: 1 }
        );

        // Cover error paths on NonEmptyStrCheck, PosPairCheck, IdentityLenMapper:
        assert_eq!(
            Refined::<Vec<&str>, AllItems<Filter<NonEmptyStrCheck>>>::try_new(vec![""])
                .expect_err("empty str rejects"),
            CollectionError::BadItem {
                index: 0,
                source: ItemErr::Invalid,
            }
        );
        assert_eq!(
            Refined::<Vec<(u32, i32)>, AllItems<Filter<PosPairCheck>>>::try_new(vec![(1, 0)])
                .expect_err("zero second element rejects"),
            CollectionError::BadItem {
                index: 0,
                source: ItemErr::Invalid,
            }
        );
        assert_eq!(
            Refined::<Vec<i32>, MapErr<LenItems<1, 4>, IdentityLenMapper>>::try_new(vec![])
                .expect_err("empty rejects MapErr"),
            CollectionError::LenOutOfRange { actual: 0 }
        );

        // Cover LiftErr + And non-empty accessors on multi-element vectors:
        let and_ne = Refined::<Vec<i32>, And<LenItems<1, 4>, Distinct>>::try_new(vec![1, 2])
            .expect("valid And");
        assert_eq!(and_ne.split_first(), (&1, &[2][..]));
        let lift_ne = Refined::<
            Vec<i32>,
            LiftErr<LenItems<1, 4>, CollectionLenLift, CollectionError<ItemErr>>,
        >::try_new(vec![7, 8])
        .expect("valid LiftErr");
        assert_eq!(*lift_ne.first(), 7);
        assert_eq!(*lift_ne.last(), 8);
    }

    #[test]
    fn map_items_preserves_len_items() {
        let empty = Refined::<Vec<i32>, LenItems<0, 2>>::try_new(vec![]).expect("empty valid");
        let mapped_empty = empty.map_items(i32::is_positive);
        assert_eq!(mapped_empty.as_inner().as_slice(), &[false; 0]);

        let non_empty =
            Refined::<Vec<i32>, LenItems<0, 2>>::try_new(vec![1, -2]).expect("two items valid");
        let mapped_flags = non_empty.map_items(i32::is_positive);
        assert_eq!(mapped_flags.as_inner(), &[true, false]);

        let words = Refined::<Vec<&str>, NonEmptyVec<4>>::try_new(vec!["hi", "verus"])
            .expect("non-empty words");
        let lens = words.map_items(str::len);
        assert_eq!(lens.as_inner(), &[2, 5]);
        assert_eq!(*lens.first(), 2);
        assert_eq!(*lens.last(), 5);
    }

    #[test]
    fn checked_mutations_overflow_alloc_failure_and_zst_safety() {
        witness_checked_mutations_receiver_preservation();

        // Exact try_push and try_extend paths:
        let mut items = Refined::<Vec<i32>, LenItems<1, 4>>::try_new(vec![1]).expect("len 1");
        items.try_push(2).expect("len 2 fits");
        assert_eq!(items.as_inner(), &[1, 2]);

        // Unhinted iterator (size_hint = (0, None)) exercises `pending_reserve <= 1`:
        items
            .try_extend(HintedIter {
                inner: vec![3].into_iter(),
                hint: 0,
            })
            .expect("len 3 fits");
        assert_eq!(items.as_inner(), &[1, 2, 3]);

        // Empty iterator (same HintedIter<alloc::vec::IntoIter<i32>> monomorphization):
        items
            .try_extend(HintedIter {
                inner: Vec::<i32>::new().into_iter(),
                hint: 0,
            })
            .expect("empty extend");
        assert_eq!(items.as_inner(), &[1, 2, 3]);

        // Staging allocator failure via huge size_hint:
        let err_stage = items
            .try_extend(HintedIter {
                inner: vec![4, 5].into_iter(),
                hint: usize::MAX,
            })
            .expect_err("huge size_hint fails staging try_reserve");
        assert_eq!(err_stage, PushError::AllocFailed { payload: vec![] });
        assert_eq!(items.as_inner(), &[1, 2, 3]);

        // Target reserve allocator failure via try_extend_with_reserve:
        let err_target = items
            .try_extend_with_reserve(
                HintedIter {
                    inner: vec![4].into_iter(),
                    hint: 2,
                },
                usize::MAX,
            )
            .expect_err("usize::MAX reserve fails on receiver");
        assert_eq!(err_target, PushError::AllocFailed { payload: vec![4] });
        assert_eq!(items.as_inner(), &[1, 2, 3]);

        // Target reserve allocator failure via try_push_with_reserve:
        let err_push_alloc = items
            .try_push_with_reserve(4, NonZeroUsize::MAX)
            .expect_err("NonZeroUsize::MAX reserve fails");
        assert_eq!(err_push_alloc, PushError::AllocFailed { payload: 4 });
        assert_eq!(items.as_inner(), &[1, 2, 3]);

        // Exact fill then CapacityFull on both try_push and try_extend:
        items
            .try_extend(HintedIter {
                inner: vec![4].into_iter(),
                hint: 2,
            })
            .expect("len 4 fits");
        assert_eq!(items.as_inner(), &[1, 2, 3, 4]);

        let err_full_push = items.try_push(5).expect_err("len 5 exceeds MAX=4");
        assert_eq!(err_full_push.payload(), &5);
        assert_eq!(err_full_push.into_payload(), 5);
        assert_eq!(items.as_inner(), &[1, 2, 3, 4]);

        let err_full_ext = items
            .try_extend(HintedIter {
                inner: vec![5, 6].into_iter(),
                hint: 2,
            })
            .expect_err("batch exceeds remaining capacity 0");
        assert_eq!(
            err_full_ext,
            PushError::CapacityFull {
                payload: vec![5, 6],
                max: 4,
            }
        );
        assert_eq!(err_full_ext.payload(), &vec![5, 6]);
        assert_eq!(err_full_ext.into_payload(), vec![5, 6]);
        assert_eq!(items.as_inner(), &[1, 2, 3, 4]);

        // Zero-sized element carrier under MAX == 2 and MAX == usize::MAX:
        let mut zsts_small =
            Refined::<Vec<ZstUnit>, LenItems<0, 2>>::try_new(vec![ZstUnit]).expect("1 ZST valid");
        assert_eq!(
            zsts_small
                .try_extend(vec![ZstUnit, ZstUnit])
                .expect_err("2 ZSTs exceed remaining capacity 1"),
            PushError::CapacityFull {
                payload: vec![ZstUnit, ZstUnit],
                max: 2,
            }
        );
        assert_eq!(zsts_small.as_inner().len(), 1);
        zsts_small.try_push(ZstUnit).expect("2nd ZST fits");
        assert_eq!(zsts_small.as_inner().len(), 2);
        assert_eq!(
            zsts_small
                .try_push(ZstUnit)
                .expect_err("3rd ZST exceeds MAX=2"),
            PushError::CapacityFull {
                payload: ZstUnit,
                max: 2,
            }
        );

        let mut zsts_max =
            Refined::<Vec<ZstUnit>, LenItems<0, { usize::MAX }>>::try_new(vec![ZstUnit])
                .expect("1 ZST under MAX == usize::MAX");
        zsts_max
            .try_extend(vec![ZstUnit, ZstUnit])
            .expect("MAX - len subtraction works cleanly at MAX == usize::MAX");
        assert_eq!(zsts_max.as_inner().len(), 3);
    }

    #[test]
    fn collection_len_lift_and_collection_error_traits() {
        // Cover every inhabited arm of CollectionLenLift::lift (including E = Infallible):
        let variants: [CollectionError<Infallible>; 5] = [
            CollectionError::LenOutOfRange { actual: 9 },
            CollectionError::DuplicateKey { index: 2 },
            CollectionError::Unsorted { index: 3 },
            CollectionError::ForbiddenItem { index: 4 },
            CollectionError::NoneMatched,
        ];
        for err in variants {
            let lifted_item: CollectionError<ItemErr> = CollectionLenLift::lift(err);
            let lifted_id: CollectionError<Infallible> = CollectionLenLift::lift(err);
            assert_eq!(lifted_id, err);
            assert!(lifted_item.source().is_none());
            assert_ne!(format!("{lifted_item}"), "");
            assert_ne!(format!("{lifted_item:?}"), "");
        }

        // Cover BadItem formatting, Error::source, Clone, and PartialEq:
        let bad = CollectionError::BadItem {
            index: 1,
            source: ItemErr::Invalid,
        };
        #[expect(
            clippy::clone_on_copy,
            reason = "explicitly exercising derived Clone impl for CollectionError"
        )]
        let bad_clone = bad.clone();
        assert_eq!(bad, bad_clone);
        assert_ne!(
            bad,
            CollectionError::BadItem {
                index: 2,
                source: ItemErr::Invalid,
            }
        );
        assert_ne!(bad, CollectionError::NoneMatched);
        assert_ne!(
            CollectionError::<ItemErr>::LenOutOfRange { actual: 1 },
            CollectionError::LenOutOfRange { actual: 2 }
        );
        assert_ne!(
            CollectionError::<ItemErr>::DuplicateKey { index: 1 },
            CollectionError::DuplicateKey { index: 2 }
        );
        assert_ne!(
            CollectionError::<ItemErr>::Unsorted { index: 1 },
            CollectionError::Unsorted { index: 2 }
        );
        assert_ne!(
            CollectionError::<ItemErr>::ForbiddenItem { index: 1 },
            CollectionError::ForbiddenItem { index: 2 }
        );
        assert_eq!(
            format!("{bad}"),
            "invalid collection item at index 1: invalid item"
        );
        assert_eq!(
            format!("{}", bad.source().expect("BadItem exposes source")),
            "invalid item"
        );
        assert_ne!(format!("{bad:?}"), "");
    }

    #[test]
    fn push_error_formatting_and_traits() {
        // Cover all PushError traits and helpers:
        let full = PushError::CapacityFull { payload: 7, max: 3 };
        let alloc = PushError::AllocFailed { payload: 8 };
        assert_eq!(full, full.clone());
        assert_ne!(full, PushError::CapacityFull { payload: 9, max: 3 });
        assert_ne!(full, PushError::CapacityFull { payload: 7, max: 4 });
        assert_eq!(alloc, alloc.clone());
        assert_ne!(alloc, PushError::AllocFailed { payload: 9 });
        assert_ne!(full, alloc);
        assert_eq!(full.payload(), &7);
        assert_eq!(alloc.payload(), &8);
        assert_eq!(
            format!("{full}"),
            "collection cannot exceed maximum capacity of 3"
        );
        assert_eq!(
            format!("{alloc}"),
            "allocator failed to reserve collection capacity"
        );
        assert_ne!(format!("{full:?}"), "");
        assert_ne!(format!("{alloc:?}"), "");
        let err_ref: &dyn core::error::Error = &alloc;
        assert!(err_ref.source().is_none());
        assert_eq!(full.into_payload(), 7);
        assert_eq!(alloc.into_payload(), 8);

        // Cover Rule::accepts on a collection rule:
        assert!(<LenItems<1, 2> as Rule<Vec<i32>>>::accepts(vec![1]));
        assert!(!<LenItems<1, 2> as Rule<Vec<i32>>>::accepts(vec![]));
    }
}
