//! Layer 1 `BTreeMap` proof and runtime witnesses (`L1-03b`, `ARC-L1-03`,
//! `ARC-L1-05`, `VS-PRIM-04`, `VS-API-01`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).
//!
//! Supersedes the throwaway `SPIKE-04` prototype with production witnesses over
//! [`crate::primitive::map`]:
//! - `VerifiedBTreeKey` across integers, `Option<K>`, tuples `2..=8`,
//!   `Refined<K, R>`, and strictly non-`Clone` `NonCloneKey`.
//! - `BTreeMap` `VerifiedEq` and `VerifiedOrd` laws (including non-`Clone`
//!   keys/values).
//! - `LenEntries`, `AllKeys`, `AllValues` (both pure and canonicalising),
//!   `MapLenLift` / `MapKeyLift` / `MapValLift` (including `Infallible`
//!   identity cases alongside `IdLift`), `AllLift`, and `AllMap` (2-tuple and
//!   3-tuple forms).

use crate::composition::{AllLift, AndLift, IdLift, LiftErr};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::PureFilter;
use crate::kernel::traits::{
    Check, Filter, Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::primitive::map::{
    AllKeys, AllMap, AllValues, LenEntries, MapError, MapKeyLift, MapLenLift, MapValLift,
    VerifiedBTreeKey,
};
#[cfg(verus_only)]
use crate::primitive::map::{
    is_first_bad_key_index, is_first_bad_value_index, is_sorted_keys, lemma_first_bad_key_index_eq,
    lemma_first_bad_value_index_eq, lemma_spec_sorted_keys_eq, spec_first_bad_key_index,
    spec_first_bad_value_index, spec_sorted_keys,
};
use alloc::collections::BTreeMap;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
#[cfg(verus_only)]
use vstd::laws_cmp::{
    obeys_cmp, obeys_cmp_ord, obeys_cmp_partial_ord, obeys_partial_cmp_spec_properties,
};
#[cfg(verus_only)]
use vstd::laws_eq::{obeys_concrete_eq, obeys_eq, obeys_eq_spec_properties};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::cmp::{OrdSpecImpl, PartialEqSpecImpl, PartialOrdSpecImpl};

verus! {

// ─── Strictly non-Clone, non-Copy key & value fixtures ──────────────────────
/// Strictly non-`Clone`, non-`Copy` key type proving zero `Clone` bounds on
/// `BTreeMap` rules and ordering laws.
#[derive(Debug)]
pub struct NonCloneKey(pub i32);

impl Model for NonCloneKey {
    type M = int;

    open spec fn model(&self) -> int {
        self.0 as int
    }
}

impl StableModel for NonCloneKey {

}

impl VerifiedEq for NonCloneKey {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.0 == other.0
    }
}

impl VerifiedOrd for NonCloneKey {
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
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

#[cfg(verus_only)]
impl PartialEqSpecImpl for NonCloneKey {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl PartialEq for NonCloneKey {
    fn eq(&self, other: &Self) -> (eq: bool) {
        self.0 == other.0
    }
}

impl Eq for NonCloneKey {

}

#[cfg(verus_only)]
impl PartialOrdSpecImpl for NonCloneKey {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        if self.0 < other.0 {
            Some(Ordering::Less)
        } else if self.0 > other.0 {
            Some(Ordering::Greater)
        } else {
            Some(Ordering::Equal)
        }
    }
}

impl PartialOrd for NonCloneKey {
    fn partial_cmp(&self, other: &Self) -> (ord: Option<Ordering>) {
        Some(self.cmp(other))
    }
}

#[cfg(verus_only)]
impl OrdSpecImpl for NonCloneKey {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

impl Ord for NonCloneKey {
    fn cmp(&self, other: &Self) -> (ord: Ordering) {
        self.verified_cmp(other)
    }
}

impl VerifiedBTreeKey for NonCloneKey {
    proof fn lemma_ord_matches_verified_ord() {
        reveal(obeys_eq_spec_properties);
        reveal(obeys_concrete_eq);
        reveal(obeys_partial_cmp_spec_properties);
        reveal(obeys_cmp_partial_ord);
        reveal(obeys_cmp_ord);
        assert(obeys_eq::<NonCloneKey>());
        assert(obeys_concrete_eq::<NonCloneKey>());
        assert(obeys_cmp::<NonCloneKey>());
    }
}

/// Strictly non-`Clone`, non-`Copy` value type proving zero `Clone` bounds on
/// `AllValues`, `AllKeys`, `LenEntries`, and `BTreeMap` `VerifiedEq`/`VerifiedOrd`.
#[derive(Debug, PartialEq, Eq)]
pub struct NonCloneVal(pub i32);

impl Model for NonCloneVal {
    type M = int;

    open spec fn model(&self) -> int {
        self.0 as int
    }
}

impl StableModel for NonCloneVal {

}

impl VerifiedEq for NonCloneVal {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.0 == other.0
    }
}

impl VerifiedOrd for NonCloneVal {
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
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

/// Key rejection error for witness fixtures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyErr {
    /// Key was not strictly positive.
    NonPositive,
}

impl Model for KeyErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for KeyErr {

}

impl VerifiedClone for KeyErr {
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for KeyErr {
    fn verified_eq(&self, _other: &Self) -> (eq: bool) {
        true
    }
}

/// Value rejection error for witness fixtures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValErr {
    /// Zero is rejected.
    Zero,
    /// `i32::MIN` cannot be negated without overflow.
    MinInt,
}

impl Model for ValErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for ValErr {

}

impl VerifiedClone for ValErr {
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for ValErr {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!((self, other), (Self::Zero, Self::Zero) | (Self::MinInt, Self::MinInt))
    }
}

/// Pure key check: requires `NonCloneKey.0 > 0`.
pub struct PosNonCloneKey;

impl Check<NonCloneKey> for PosNonCloneKey {
    type Error = KeyErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw > 0
    }

    open spec fn spec_error(_raw: int) -> KeyErr {
        KeyErr::NonPositive
    }

    fn check(v: &NonCloneKey) -> (res: Result<(), KeyErr>) {
        if v.0 > 0 {
            Ok(())
        } else {
            Err(KeyErr::NonPositive)
        }
    }
}

/// Pure key check on `i32`: requires `*v > 0`.
pub struct PosI32Key;

impl Check<i32> for PosI32Key {
    type Error = KeyErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw > 0
    }

    open spec fn spec_error(_raw: int) -> KeyErr {
        KeyErr::NonPositive
    }

    fn check(v: &i32) -> (res: Result<(), KeyErr>) {
        if *v > 0 {
            Ok(())
        } else {
            Err(KeyErr::NonPositive)
        }
    }
}

/// Pure value check: requires `NonCloneVal.0 > 0`.
pub struct PosNonCloneVal;

impl Check<NonCloneVal> for PosNonCloneVal {
    type Error = ValErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw > 0
    }

    open spec fn spec_error(raw: int) -> ValErr {
        if raw == i32::MIN as int {
            ValErr::MinInt
        } else {
            ValErr::Zero
        }
    }

    fn check(v: &NonCloneVal) -> (res: Result<(), ValErr>) {
        if v.0 > 0 {
            Ok(())
        } else if v.0 == i32::MIN {
            Err(ValErr::MinInt)
        } else {
            Err(ValErr::Zero)
        }
    }
}

/// Canonicalising value rule on `NonCloneVal`: rejects `0` and `i32::MIN`,
/// negates negative values to positive, and preserves positive values.
pub struct CanonNonCloneVal;

impl SpecRule<NonCloneVal> for CanonNonCloneVal {
    type Error = ValErr;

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

    open spec fn spec_error(raw: int) -> ValErr {
        if raw == 0 {
            ValErr::Zero
        } else {
            ValErr::MinInt
        }
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl Rule<NonCloneVal> for CanonNonCloneVal {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves raw.0 != i32::MIN before negating raw.0"
    )]
    fn refine(raw: NonCloneVal) -> (res: Result<NonCloneVal, ValErr>) {
        if raw.0 == 0 {
            Err(ValErr::Zero)
        } else if raw.0 == i32::MIN {
            Err(ValErr::MinInt)
        } else if raw.0 < 0 {
            Ok(NonCloneVal(-raw.0))
        } else {
            Ok(raw)
        }
    }
}

// ─── Named Verus proof & execution witnesses (`L1-03b`) ─────────────────────
/// Witness: `AllMap<(LenEntries<1, 4>, AllKeys<Filter<PosNonCloneKey>>, AllValues<CanonNonCloneVal>)>`
/// compiles, verifies whole-pipeline idempotence, handles strictly non-`Clone`
/// keys and values, and canonicalises values while preserving the exact key set.
pub type FullCanonMapRule = AllMap<
    (LenEntries<1, 4>, AllKeys<Filter<PosNonCloneKey>>, AllValues<CanonNonCloneVal>),
>;

/// Witness: pure `AllMap` (implements `PureFilter`).
pub type FullPureMapRule = AllMap<
    (LenEntries<1, 4>, AllKeys<Filter<PosNonCloneKey>>, AllValues<Filter<PosNonCloneVal>>),
>;

/// Generic pure-filter identity witness confirming `PureFilter` propagation on
/// `LenEntries`, `AllKeys`, `AllValues<Pure>`, and `AllMap<Pure>`.
pub fn witness_pure_map_rule<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<BTreeMap<K, V>>>(
    raw: BTreeMap<K, V>,
) -> (res: Result<BTreeMap<K, V>, R::Error>)
    requires
        R::rule_wf(),
    ensures
        res.is_ok() <==> R::spec_admits(raw.model()),
        match res {
            Ok(out) => out == raw,
            Err(e) => e.model() == R::spec_error(raw.model()),
        },
{
    proof {
        R::lemma_pure_filter(raw.model());
    }
    R::refine(raw)
}

/// Witness exercising `AllMap<(LenEntries<1, 4>, AllKeys, AllValues<Canon>)>`
/// over strictly non-`Clone` keys and values.
pub fn witness_all_map_canon(raw: BTreeMap<NonCloneKey, NonCloneVal>) -> (res: Result<
    Refined<BTreeMap<NonCloneKey, NonCloneVal>, FullCanonMapRule>,
    MapError<KeyErr, ValErr>,
>)
    ensures
        res.is_ok() <==> FullCanonMapRule::spec_admits(raw.model()),
        match res {
            Ok(refined) => {
                &&& refined.model().dom() == raw.model().dom()
                &&& 1 <= refined.model().len() <= 4
                &&& forall|k: int| #[trigger]
                    refined.model().contains_key(k) ==> k > 0 && refined.model()[k] > 0
            },
            Err(err) => err.model() == FullCanonMapRule::spec_error(raw.model()),
        },
{
    Refined::<BTreeMap<NonCloneKey, NonCloneVal>, FullCanonMapRule>::try_new(raw)
}

/// Witness alias for `AllLift` directly over `LenEntries`, `AllKeys`, and pure `AllValues`.
pub type LiftedPureMapRule = AllLift<
    (
        (LenEntries<1, 4>, MapLenLift),
        (AllKeys<Filter<PosNonCloneKey>>, MapKeyLift),
        (AllValues<Filter<PosNonCloneVal>>, MapValLift),
    ),
    MapError<KeyErr, ValErr>,
>;

/// Witness exercising `AllLift` directly with `MapLenLift`, `MapKeyLift`, and
/// `MapValLift` over pure map rules.
pub fn witness_all_lift_map(raw: BTreeMap<NonCloneKey, NonCloneVal>) -> (res: Result<
    BTreeMap<NonCloneKey, NonCloneVal>,
    MapError<KeyErr, ValErr>,
>)
    ensures
        res.is_ok() <==> FullPureMapRule::spec_admits(raw.model()),
        match res {
            Ok(out) => out == raw,
            Err(_) => true,
        },
{
    witness_pure_map_rule::<NonCloneKey, NonCloneVal, LiftedPureMapRule>(raw)
}

/// Witness alias lifting `LenEntries` via `MapLenLift` to `MapError<Infallible, Infallible>`.
pub type ViaMapLenInfallible = LiftErr<LenEntries<1, 4>, MapLenLift, MapError>;

/// Witness alias composing `IdLift` alongside `MapLenLift` at `MapError<Infallible, Infallible>`.
pub type BothInfallibleMapLifts = AndLift<
    ViaMapLenInfallible,
    IdLift,
    LenEntries<1, 4>,
    MapLenLift,
    MapError,
>;

/// Witness exercising `Infallible` identity lift coexistence (`MapLenLift`
/// alongside `IdLift` at `MapError<Infallible, Infallible>`).
pub fn witness_infallible_lifts_coexist(raw: BTreeMap<i32, NonCloneVal>) -> (res: Result<
    BTreeMap<i32, NonCloneVal>,
    MapError,
>)
    ensures
        res.is_ok() <==> (1 <= raw.model().len() <= 4),
        match res {
            Ok(out) => out == raw,
            Err(e) => e == MapError::LenOutOfRange { actual: raw.model().len() as usize },
        },
{
    witness_pure_map_rule::<i32, NonCloneVal, BothInfallibleMapLifts>(raw)
}

/// Alias for a refined positive `i32` map key.
pub type RefinedPosI32 = Refined<i32, Filter<PosI32Key>>;

/// Result alias for `witness_refined_key_map`.
pub type RefinedKeyMapResult = Result<
    Refined<BTreeMap<RefinedPosI32, NonCloneVal>, AllValues<CanonNonCloneVal>>,
    MapError<Infallible, ValErr>,
>;

/// Witness exercising `Refined<i32, Filter<PosI32Key>>` as a `VerifiedBTreeKey`
/// inside `BTreeMap` `VerifiedOrd` and `AllValues`.
pub fn witness_refined_key_map(raw: BTreeMap<RefinedPosI32, NonCloneVal>) -> (res:
    RefinedKeyMapResult)
    ensures
        res.is_ok() <==> <AllValues<CanonNonCloneVal> as SpecRule<
            BTreeMap<RefinedPosI32, NonCloneVal>,
        >>::spec_admits(raw.model()),
{
    Refined::<BTreeMap<RefinedPosI32, NonCloneVal>, AllValues<CanonNonCloneVal>>::try_new(raw)
}

/// Proof witness: `spec_sorted_keys` and exact 0-based first failing indices
/// for both `AllKeys` and `AllValues`.
pub proof fn lemma_map_sorted_first_failures()
    ensures
        ({
            let m_keys = Map::<int, int>::empty().insert(30, 1).insert(-5, 1).insert(0, 1);
            &&& spec_sorted_keys::<NonCloneKey>(m_keys.dom()) == seq![-5int, 0int, 30int]
            &&& !<AllKeys<Filter<PosNonCloneKey>> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_admits(m_keys)
            &&& spec_first_bad_key_index::<NonCloneKey, Filter<PosNonCloneKey>>(m_keys.dom()) == 0
            &&& <AllKeys<Filter<PosNonCloneKey>> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_error(m_keys) == MapError::BadKey {
                index: 0usize,
                source: KeyErr::NonPositive,
            }
        }),
        ({
            let m_vals = Map::<int, int>::empty().insert(30, i32::MIN as int).insert(10, -1).insert(
                20,
                0,
            );
            &&& spec_sorted_keys::<NonCloneKey>(m_vals.dom()) == seq![10int, 20int, 30int]
            &&& !<AllValues<CanonNonCloneVal> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_admits(m_vals)
            &&& spec_first_bad_value_index::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(m_vals)
                == 1
            &&& <AllValues<CanonNonCloneVal> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_error(m_vals) == MapError::BadValue { index: 1usize, source: ValErr::Zero }
        }),
{
    let m_keys = Map::<int, int>::empty().insert(30, 1).insert(-5, 1).insert(0, 1);
    let ks_k = seq![-5int, 0int, 30int];
    assert(m_keys.contains_key(-5) && m_keys.contains_key(0) && m_keys.contains_key(30));
    assert(ks_k.to_set() =~= m_keys.dom()) by {
        assert(ks_k[0] == -5);
        assert(ks_k[1] == 0);
        assert(ks_k[2] == 30);
    }
    assert(is_sorted_keys::<NonCloneKey>(ks_k, m_keys.dom()));
    lemma_spec_sorted_keys_eq::<NonCloneKey>(ks_k, m_keys.dom());
    assert(!<Filter<PosNonCloneKey> as SpecRule<NonCloneKey>>::spec_admits(-5));
    assert(is_first_bad_key_index::<NonCloneKey, Filter<PosNonCloneKey>>(ks_k, 0));
    lemma_first_bad_key_index_eq::<NonCloneKey, Filter<PosNonCloneKey>>(m_keys.dom(), 0);

    let m_vals = Map::<int, int>::empty().insert(30, i32::MIN as int).insert(10, -1).insert(20, 0);
    let ks_v = seq![10int, 20int, 30int];
    assert(m_vals.contains_key(10) && m_vals[10] == -1);
    assert(m_vals.contains_key(20) && m_vals[20] == 0);
    assert(m_vals.contains_key(30) && m_vals[30] == i32::MIN as int);
    assert(ks_v.to_set() =~= m_vals.dom()) by {
        assert(ks_v[0] == 10);
        assert(ks_v[1] == 20);
        assert(ks_v[2] == 30);
    }
    assert(is_sorted_keys::<NonCloneKey>(ks_v, m_vals.dom()));
    lemma_spec_sorted_keys_eq::<NonCloneKey>(ks_v, m_vals.dom());
    assert(CanonNonCloneVal::spec_admits(m_vals[10]));
    assert(!CanonNonCloneVal::spec_admits(m_vals[20]));
    assert(is_first_bad_value_index::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(m_vals, ks_v, 1));
    lemma_first_bad_value_index_eq::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(m_vals, 1);
}

/// Proof witness: `FullCanonMapRule` is whole-pipeline idempotent on carried
/// outputs.
pub proof fn lemma_full_canon_map_idempotent(m: Map<int, int>)
    requires
        FullCanonMapRule::spec_admits(m),
    ensures
        ({
            let c1 = FullCanonMapRule::spec_canon(m);
            let c2 = FullCanonMapRule::spec_canon(c1);
            &&& c1.dom() == m.dom()
            &&& FullCanonMapRule::spec_carried(c1)
            &&& c2 == c1
        }),
{
    FullCanonMapRule::lemma_canon_carried(m);
    let c1 = FullCanonMapRule::spec_canon(m);
    FullCanonMapRule::lemma_carried_idempotent(c1);
}

} // verus!
impl Display for KeyErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonPositive => f.write_str("key must be positive"),
        }
    }
}

impl Error for KeyErr {}

impl Display for ValErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Zero => f.write_str("value must be non-zero"),
            Self::MinInt => f.write_str("value must not be i32::MIN"),
        }
    }
}

impl Error for ValErr {}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::format;
    use core::cmp::Ordering;
    use core::convert::Infallible;
    use core::error::Error;

    use super::{
        CanonNonCloneVal, FullCanonMapRule, FullPureMapRule, KeyErr, NonCloneKey, NonCloneVal,
        PosI32Key, PosNonCloneKey, PosNonCloneVal, ValErr, witness_all_lift_map,
        witness_all_map_canon, witness_infallible_lifts_coexist, witness_pure_map_rule,
        witness_refined_key_map,
    };
    use crate::composition::{ErrorLift, IdLift};
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Filter, Rule, VerifiedClone, VerifiedEq, VerifiedOrd};
    use crate::primitive::map::{
        AllKeys, AllMap, AllValues, LenEntries, MapError, MapKeyLift, MapLenLift, MapValLift,
        VerifiedBTreeKey,
    };

    fn assert_btree_key<K: VerifiedBTreeKey>() {}

    #[test]
    fn built_in_verified_btree_key_carriers_compile() {
        assert_btree_key::<i8>();
        assert_btree_key::<i16>();
        assert_btree_key::<i32>();
        assert_btree_key::<i64>();
        assert_btree_key::<i128>();
        assert_btree_key::<isize>();
        assert_btree_key::<u8>();
        assert_btree_key::<u16>();
        assert_btree_key::<u32>();
        assert_btree_key::<u64>();
        assert_btree_key::<usize>();
        assert_btree_key::<Option<i32>>();
        assert_btree_key::<(i32, u8)>();
        assert_btree_key::<(i8, i16, i32)>();
        assert_btree_key::<(u8, u16, u32, u64)>();
        assert_btree_key::<(i8, i16, i32, i64, isize)>();
        assert_btree_key::<(u8, u16, u32, u64, usize, i8)>();
        assert_btree_key::<(u8, u16, u32, u64, usize, i8, i16)>();
        assert_btree_key::<(u8, u16, u32, u64, usize, i8, i16, i32)>();
        assert_btree_key::<Refined<i32, Filter<PosI32Key>>>();
        assert_btree_key::<NonCloneKey>();
    }

    #[test]
    fn non_clone_fixtures_cover_equality_ordering_and_errors() {
        let a = NonCloneKey(1);
        let b = NonCloneKey(2);
        let a_dup = NonCloneKey(1);
        assert!(a.verified_eq(&a_dup));
        assert!(!a.verified_eq(&b));
        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a_dup), Ordering::Equal);
        assert_eq!(a, a_dup);
        assert_ne!(a, b);
        assert_eq!(a.partial_cmp(&b), Some(Ordering::Less));
        assert_eq!(b.partial_cmp(&a), Some(Ordering::Greater));
        assert_eq!(a.partial_cmp(&a_dup), Some(Ordering::Equal));

        let va = NonCloneVal(1);
        let vb = NonCloneVal(2);
        let va_dup = NonCloneVal(1);
        assert!(va.verified_eq(&va_dup));
        assert!(!va.verified_eq(&vb));
        assert_eq!(va.verified_cmp(&vb), Ordering::Less);
        assert_eq!(vb.verified_cmp(&va), Ordering::Greater);
        assert_eq!(va.verified_cmp(&va_dup), Ordering::Equal);

        assert_eq!(KeyErr::NonPositive.verified_clone(), KeyErr::NonPositive);
        assert!(KeyErr::NonPositive.verified_eq(&KeyErr::NonPositive));
        assert_eq!(format!("{}", KeyErr::NonPositive), "key must be positive");

        assert_eq!(ValErr::Zero.verified_clone(), ValErr::Zero);
        assert!(ValErr::Zero.verified_eq(&ValErr::Zero));
        assert!(ValErr::MinInt.verified_eq(&ValErr::MinInt));
        assert!(!ValErr::Zero.verified_eq(&ValErr::MinInt));
        assert_eq!(format!("{}", ValErr::Zero), "value must be non-zero");
        assert_eq!(format!("{}", ValErr::MinInt), "value must not be i32::MIN");
    }

    #[test]
    fn btree_map_verified_eq_and_verified_ord_cover_all_branches() {
        let empty_a: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        let empty_b: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        assert!(empty_a.verified_eq(&empty_b));
        assert_eq!(empty_a.verified_cmp(&empty_b), Ordering::Equal);

        let mut m1 = BTreeMap::new();
        assert!(m1.insert(NonCloneKey(1), NonCloneVal(10)).is_none());
        assert!(m1.insert(NonCloneKey(2), NonCloneVal(20)).is_none());

        let mut m1_same = BTreeMap::new();
        assert!(m1_same.insert(NonCloneKey(2), NonCloneVal(20)).is_none());
        assert!(m1_same.insert(NonCloneKey(1), NonCloneVal(10)).is_none());

        let mut m_shorter = BTreeMap::new();
        assert!(m_shorter.insert(NonCloneKey(1), NonCloneVal(10)).is_none());

        let mut m_diff_key = BTreeMap::new();
        assert!(m_diff_key.insert(NonCloneKey(1), NonCloneVal(10)).is_none());
        assert!(m_diff_key.insert(NonCloneKey(3), NonCloneVal(20)).is_none());

        let mut m_diff_val = BTreeMap::new();
        assert!(m_diff_val.insert(NonCloneKey(1), NonCloneVal(10)).is_none());
        assert!(m_diff_val.insert(NonCloneKey(2), NonCloneVal(25)).is_none());

        // VerifiedEq branches: equal, different len, key mismatch, value mismatch
        assert!(m1.verified_eq(&m1_same));
        assert!(!m1.verified_eq(&m_shorter));
        assert!(!m1.verified_eq(&m_diff_key));
        assert!(!m1.verified_eq(&m_diff_val));

        // VerifiedOrd branches: equal, prefix Less/Greater, key Less/Greater, value Less/Greater
        assert_eq!(m1.verified_cmp(&m1_same), Ordering::Equal);
        assert_eq!(m_shorter.verified_cmp(&m1), Ordering::Less);
        assert_eq!(m1.verified_cmp(&m_shorter), Ordering::Greater);
        assert_eq!(m1.verified_cmp(&m_diff_key), Ordering::Less);
        assert_eq!(m_diff_key.verified_cmp(&m1), Ordering::Greater);
        assert_eq!(m1.verified_cmp(&m_diff_val), Ordering::Less);
        assert_eq!(m_diff_val.verified_cmp(&m1), Ordering::Greater);
    }

    #[test]
    fn map_error_display_source_clone_and_verified_eq() {
        let len_err: MapError<KeyErr, ValErr> = MapError::LenOutOfRange { actual: 0 };
        let len_err_2: MapError<KeyErr, ValErr> = MapError::LenOutOfRange { actual: 5 };
        let key_err: MapError<KeyErr, ValErr> = MapError::BadKey {
            index: 1,
            source: KeyErr::NonPositive,
        };
        let key_err_idx2: MapError<KeyErr, ValErr> = MapError::BadKey {
            index: 2,
            source: KeyErr::NonPositive,
        };
        let val_err: MapError<KeyErr, ValErr> = MapError::BadValue {
            index: 2,
            source: ValErr::Zero,
        };
        let val_err_min: MapError<KeyErr, ValErr> = MapError::BadValue {
            index: 2,
            source: ValErr::MinInt,
        };
        let val_err_idx3: MapError<KeyErr, ValErr> = MapError::BadValue {
            index: 3,
            source: ValErr::Zero,
        };

        assert_eq!(len_err.verified_clone(), len_err);
        assert_eq!(key_err.verified_clone(), key_err);
        assert_eq!(val_err.verified_clone(), val_err);

        assert!(len_err.verified_eq(&len_err));
        assert!(!len_err.verified_eq(&len_err_2));
        assert!(key_err.verified_eq(&key_err));
        assert!(!key_err.verified_eq(&key_err_idx2));
        assert!(val_err.verified_eq(&val_err));
        assert!(!val_err.verified_eq(&val_err_min));
        assert!(!val_err.verified_eq(&val_err_idx3));

        assert!(!len_err.verified_eq(&key_err));
        assert!(!len_err.verified_eq(&val_err));
        assert!(!key_err.verified_eq(&len_err));
        assert!(!key_err.verified_eq(&val_err));
        assert!(!val_err.verified_eq(&len_err));
        assert!(!val_err.verified_eq(&key_err));

        assert_eq!(format!("{len_err}"), "map length 0 out of range");
        assert_eq!(
            format!("{key_err}"),
            "invalid map key at index 1: key must be positive"
        );
        assert_eq!(
            format!("{val_err}"),
            "invalid map value at index 2: value must be non-zero"
        );
        assert!(len_err.source().is_none());
        assert!(key_err.source().is_some());
        assert!(val_err.source().is_some());
    }

    #[test]
    fn map_lifts_cover_all_variants_and_infallible_identity() {
        let len_src: MapError = MapError::LenOutOfRange { actual: 3 };
        let lifted_len: MapError<KeyErr, ValErr> = MapLenLift::lift(len_src);
        assert_eq!(lifted_len, MapError::LenOutOfRange { actual: 3 });

        let lifted_len_id: MapError = MapLenLift::lift(len_src);
        assert_eq!(lifted_len_id, IdLift::lift(len_src));

        let key_len: MapError<KeyErr, Infallible> = MapError::LenOutOfRange { actual: 7 };
        let key_bad: MapError<KeyErr, Infallible> = MapError::BadKey {
            index: 1,
            source: KeyErr::NonPositive,
        };
        assert_eq!(
            <MapKeyLift as ErrorLift<_, MapError<KeyErr, ValErr>>>::lift(key_len),
            MapError::LenOutOfRange { actual: 7 }
        );
        assert_eq!(
            <MapKeyLift as ErrorLift<_, MapError<KeyErr, ValErr>>>::lift(key_bad),
            MapError::BadKey {
                index: 1,
                source: KeyErr::NonPositive
            }
        );

        let val_len: MapError<Infallible, ValErr> = MapError::LenOutOfRange { actual: 9 };
        let val_bad: MapError<Infallible, ValErr> = MapError::BadValue {
            index: 2,
            source: ValErr::MinInt,
        };
        assert_eq!(
            <MapValLift as ErrorLift<_, MapError<KeyErr, ValErr>>>::lift(val_len),
            MapError::LenOutOfRange { actual: 9 }
        );
        assert_eq!(
            <MapValLift as ErrorLift<_, MapError<KeyErr, ValErr>>>::lift(val_bad),
            MapError::BadValue {
                index: 2,
                source: ValErr::MinInt
            }
        );

        // Coexistence witness with Infallible identity lift:
        let empty: BTreeMap<i32, NonCloneVal> = BTreeMap::new();
        assert_eq!(
            witness_infallible_lifts_coexist(empty).expect_err("empty violates MIN=1"),
            MapError::LenOutOfRange { actual: 0 }
        );
        let mut ok_map = BTreeMap::new();
        assert!(ok_map.insert(1, NonCloneVal(5)).is_none());
        let ok = witness_infallible_lifts_coexist(ok_map).expect("1 entry in 1..=4");
        assert_eq!(ok.len(), 1);
    }

    #[test]
    fn len_entries_checks_min_and_max_bounds() {
        let empty: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        assert_eq!(
            <LenEntries<1, 2> as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(empty)
                .expect_err("0 < 1"),
            MapError::LenOutOfRange { actual: 0 }
        );

        let mut one = BTreeMap::new();
        assert!(one.insert(NonCloneKey(1), NonCloneVal(10)).is_none());
        let ok_one =
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, LenEntries<1, 2>>(one).expect("1 OK");
        assert_eq!(ok_one.len(), 1);

        let mut three = BTreeMap::new();
        assert!(three.insert(NonCloneKey(1), NonCloneVal(10)).is_none());
        assert!(three.insert(NonCloneKey(2), NonCloneVal(20)).is_none());
        assert!(three.insert(NonCloneKey(3), NonCloneVal(30)).is_none());
        assert_eq!(
            <LenEntries<1, 2> as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(three)
                .expect_err("3 > 2"),
            MapError::LenOutOfRange { actual: 3 }
        );
    }

    struct EvenI32Key;
    impl crate::kernel::traits::Check<i32> for EvenI32Key {
        type Error = KeyErr;
        fn check(v: &i32) -> Result<(), KeyErr> {
            if (*v & 1) == 0 {
                Ok(())
            } else {
                Err(KeyErr::NonPositive)
            }
        }
    }

    #[test]
    fn all_keys_checks_sorted_order_and_reports_exact_first_failing_index() {
        let empty: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        let ok_empty =
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, AllKeys<Filter<PosNonCloneKey>>>(
                empty,
            )
            .expect("empty map has all keys valid");
        assert!(ok_empty.is_empty());

        let mut valid = BTreeMap::new();
        assert!(valid.insert(NonCloneKey(30), NonCloneVal(3)).is_none());
        assert!(valid.insert(NonCloneKey(10), NonCloneVal(1)).is_none());
        let ok =
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, AllKeys<Filter<PosNonCloneKey>>>(
                valid,
            )
            .expect("all positive keys");
        assert_eq!(ok.len(), 2);

        // Out-of-order insertion: keys sorted are [-5, 0, 10] -> index 0 fails first.
        let mut bad0 = BTreeMap::new();
        assert!(bad0.insert(NonCloneKey(10), NonCloneVal(1)).is_none());
        assert!(bad0.insert(NonCloneKey(0), NonCloneVal(2)).is_none());
        assert!(bad0.insert(NonCloneKey(-5), NonCloneVal(3)).is_none());
        assert_eq!(
            <AllKeys<Filter<PosNonCloneKey>> as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(
                bad0
            )
            .expect_err("sorted index 0 (-5) fails first"),
            MapError::BadKey {
                index: 0,
                source: KeyErr::NonPositive
            }
        );

        let mut bad_idx1 = BTreeMap::new();
        assert!(bad_idx1.insert(30_i32, NonCloneVal(1)).is_none());
        assert!(bad_idx1.insert(21_i32, NonCloneVal(2)).is_none());
        assert!(bad_idx1.insert(10_i32, NonCloneVal(3)).is_none());
        assert_eq!(
            <AllKeys<Filter<EvenI32Key>> as Rule<BTreeMap<i32, NonCloneVal>>>::refine(bad_idx1)
                .expect_err("sorted keys [10, 21, 30] fail at index 1"),
            MapError::BadKey {
                index: 1,
                source: KeyErr::NonPositive
            }
        );
    }

    #[test]
    fn all_values_canonicalises_and_reports_exact_sorted_first_failure() {
        let empty: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        let refined_empty = Refined::<
            BTreeMap<NonCloneKey, NonCloneVal>,
            AllValues<CanonNonCloneVal>,
        >::try_new(empty)
        .expect("empty map admits");
        assert!(refined_empty.as_inner().is_empty());

        let mut map = BTreeMap::new();
        assert!(map.insert(NonCloneKey(30), NonCloneVal(-3)).is_none());
        assert!(map.insert(NonCloneKey(10), NonCloneVal(1)).is_none());
        assert!(map.insert(NonCloneKey(20), NonCloneVal(-2)).is_none());

        let refined =
            Refined::<BTreeMap<NonCloneKey, NonCloneVal>, AllValues<CanonNonCloneVal>>::try_new(
                map,
            )
            .expect("all values admit");
        let inner = refined.into_inner();
        assert_eq!(inner.len(), 3);
        assert_eq!(inner.get(&NonCloneKey(10)), Some(&NonCloneVal(1)));
        assert_eq!(inner.get(&NonCloneKey(20)), Some(&NonCloneVal(2)));
        assert_eq!(inner.get(&NonCloneKey(30)), Some(&NonCloneVal(3)));

        // Fail at sorted index 0 (key 10 inserted last):
        let mut fail0 = BTreeMap::new();
        assert!(fail0.insert(NonCloneKey(30), NonCloneVal(3)).is_none());
        assert!(fail0.insert(NonCloneKey(20), NonCloneVal(0)).is_none());
        assert!(
            fail0
                .insert(NonCloneKey(10), NonCloneVal(i32::MIN))
                .is_none()
        );
        assert_eq!(
            Refined::<BTreeMap<NonCloneKey, NonCloneVal>, AllValues<CanonNonCloneVal>>::try_new(
                fail0
            )
            .expect_err("index 0 fails first"),
            MapError::BadValue {
                index: 0,
                source: ValErr::MinInt
            }
        );

        // Fail at sorted index 1 (key 20):
        let mut fail1 = BTreeMap::new();
        assert!(
            fail1
                .insert(NonCloneKey(30), NonCloneVal(i32::MIN))
                .is_none()
        );
        assert!(fail1.insert(NonCloneKey(10), NonCloneVal(-1)).is_none());
        assert!(fail1.insert(NonCloneKey(20), NonCloneVal(0)).is_none());
        assert_eq!(
            Refined::<BTreeMap<NonCloneKey, NonCloneVal>, AllValues<CanonNonCloneVal>>::try_new(
                fail1
            )
            .expect_err("index 1 fails first"),
            MapError::BadValue {
                index: 1,
                source: ValErr::Zero
            }
        );

        // Fail at sorted index 2 (key 30):
        let mut fail2 = BTreeMap::new();
        assert!(
            fail2
                .insert(NonCloneKey(30), NonCloneVal(i32::MIN))
                .is_none()
        );
        assert!(fail2.insert(NonCloneKey(20), NonCloneVal(-2)).is_none());
        assert!(fail2.insert(NonCloneKey(10), NonCloneVal(1)).is_none());
        assert_eq!(
            Refined::<BTreeMap<NonCloneKey, NonCloneVal>, AllValues<CanonNonCloneVal>>::try_new(
                fail2
            )
            .expect_err("index 2 fails first"),
            MapError::BadValue {
                index: 2,
                source: ValErr::MinInt
            }
        );

        // Pure AllValues satisfies PureFilter:
        let mut pure_ok = BTreeMap::new();
        assert!(pure_ok.insert(NonCloneKey(1), NonCloneVal(7)).is_none());
        let out =
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, AllValues<Filter<PosNonCloneVal>>>(
                pure_ok,
            )
            .expect("positive value admits");
        assert_eq!(out.get(&NonCloneKey(1)), Some(&NonCloneVal(7)));
    }

    #[test]
    fn all_map_three_tuple_canon_and_pure_all_lift() {
        let empty: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        assert_eq!(
            witness_all_map_canon(empty).expect_err("len error wins first"),
            MapError::LenOutOfRange { actual: 0 }
        );

        let mut bad_key = BTreeMap::new();
        assert!(bad_key.insert(NonCloneKey(0), NonCloneVal(0)).is_none());
        assert_eq!(
            witness_all_map_canon(bad_key).expect_err("key error wins before value error"),
            MapError::BadKey {
                index: 0,
                source: KeyErr::NonPositive
            }
        );

        let mut bad_val = BTreeMap::new();
        assert!(bad_val.insert(NonCloneKey(5), NonCloneVal(-2)).is_none());
        assert!(bad_val.insert(NonCloneKey(10), NonCloneVal(0)).is_none());
        assert_eq!(
            witness_all_map_canon(bad_val).expect_err("value error at sorted index 1"),
            MapError::BadValue {
                index: 1,
                source: ValErr::Zero
            }
        );

        let mut good = BTreeMap::new();
        assert!(good.insert(NonCloneKey(20), NonCloneVal(-20)).is_none());
        assert!(good.insert(NonCloneKey(10), NonCloneVal(10)).is_none());
        let refined = witness_all_map_canon(good).expect("valid map canonicalises");
        assert_eq!(
            refined.as_inner().get(&NonCloneKey(10)),
            Some(&NonCloneVal(10))
        );
        assert_eq!(
            refined.as_inner().get(&NonCloneKey(20)),
            Some(&NonCloneVal(20))
        );
        let again = witness_all_map_canon(refined.into_inner()).expect("idempotent");
        assert_eq!(again.as_inner().len(), 2);

        let mut pure_good = BTreeMap::new();
        assert!(pure_good.insert(NonCloneKey(1), NonCloneVal(5)).is_none());
        let pure_ok = witness_pure_map_rule::<NonCloneKey, NonCloneVal, FullPureMapRule>(pure_good)
            .expect("pure AllMap succeeds");
        assert_eq!(pure_ok.len(), 1);

        let pure_lifted = witness_all_lift_map(pure_ok).expect("AllLift succeeds");
        assert_eq!(pure_lifted.len(), 1);

        let mut pure_bad_val_min = BTreeMap::new();
        assert!(
            pure_bad_val_min
                .insert(NonCloneKey(1), NonCloneVal(i32::MIN))
                .is_none()
        );
        assert_eq!(
            witness_all_lift_map(pure_bad_val_min).expect_err("MinInt fails PosNonCloneVal"),
            MapError::BadValue {
                index: 0,
                source: ValErr::MinInt
            }
        );
        let mut pure_bad_val_zero = BTreeMap::new();
        assert!(
            pure_bad_val_zero
                .insert(NonCloneKey(1), NonCloneVal(0))
                .is_none()
        );
        assert_eq!(
            witness_all_lift_map(pure_bad_val_zero).expect_err("0 fails PosNonCloneVal"),
            MapError::BadValue {
                index: 0,
                source: ValErr::Zero
            }
        );
    }

    #[test]
    fn all_map_two_tuple_compositions_cover_all_error_and_ok_paths() {
        type LenKeys = AllMap<(LenEntries<1, 2>, AllKeys<Filter<PosNonCloneKey>>)>;
        type LenVals = AllMap<(LenEntries<1, 2>, AllValues<CanonNonCloneVal>)>;
        type KeysVals = AllMap<(AllKeys<Filter<PosNonCloneKey>>, AllValues<CanonNonCloneVal>)>;

        // (LenEntries, AllKeys)
        assert_eq!(
            <LenKeys as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(BTreeMap::new())
                .expect_err("len error"),
            MapError::LenOutOfRange { actual: 0 }
        );
        let mut len_keys_bad = BTreeMap::new();
        assert!(
            len_keys_bad
                .insert(NonCloneKey(-1), NonCloneVal(0))
                .is_none()
        );
        assert_eq!(
            <LenKeys as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(len_keys_bad)
                .expect_err("key error"),
            MapError::BadKey {
                index: 0,
                source: KeyErr::NonPositive
            }
        );
        let mut len_keys_ok = BTreeMap::new();
        assert!(len_keys_ok.insert(NonCloneKey(1), NonCloneVal(0)).is_none());
        assert_eq!(
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, LenKeys>(len_keys_ok)
                .expect("len+keys ok")
                .len(),
            1
        );

        // (LenEntries, AllValues)
        assert_eq!(
            <LenVals as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(BTreeMap::new())
                .expect_err("len error"),
            MapError::LenOutOfRange { actual: 0 }
        );
        let mut len_vals_bad = BTreeMap::new();
        assert!(
            len_vals_bad
                .insert(NonCloneKey(-1), NonCloneVal(0))
                .is_none()
        );
        assert_eq!(
            <LenVals as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(len_vals_bad)
                .expect_err("val error"),
            MapError::BadValue {
                index: 0,
                source: ValErr::Zero
            }
        );
        let mut len_vals_ok = BTreeMap::new();
        assert!(
            len_vals_ok
                .insert(NonCloneKey(-1), NonCloneVal(-9))
                .is_none()
        );
        let len_vals_out =
            <LenVals as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(len_vals_ok)
                .expect("len+vals ok");
        assert_eq!(len_vals_out.get(&NonCloneKey(-1)), Some(&NonCloneVal(9)));

        // (AllKeys, AllValues)
        let mut keys_vals_bad_key = BTreeMap::new();
        assert!(
            keys_vals_bad_key
                .insert(NonCloneKey(0), NonCloneVal(-1))
                .is_none()
        );
        assert_eq!(
            <KeysVals as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(keys_vals_bad_key)
                .expect_err("key error"),
            MapError::BadKey {
                index: 0,
                source: KeyErr::NonPositive
            }
        );
        let mut keys_vals_bad_val = BTreeMap::new();
        assert!(
            keys_vals_bad_val
                .insert(NonCloneKey(1), NonCloneVal(0))
                .is_none()
        );
        assert_eq!(
            <KeysVals as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(keys_vals_bad_val)
                .expect_err("val error"),
            MapError::BadValue {
                index: 0,
                source: ValErr::Zero
            }
        );
        let mut keys_vals_ok = BTreeMap::new();
        assert!(
            keys_vals_ok
                .insert(NonCloneKey(1), NonCloneVal(-4))
                .is_none()
        );
        let keys_vals_out =
            <KeysVals as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(keys_vals_ok)
                .expect("keys+vals ok");
        assert_eq!(keys_vals_out.get(&NonCloneKey(1)), Some(&NonCloneVal(4)));
    }

    #[test]
    fn refined_key_option_key_and_tuple_key_maps_work_end_to_end() {
        type PureLenVals = AllMap<(LenEntries<1, 2>, AllValues<Filter<PosNonCloneVal>>)>;
        type PureKeysVals = AllMap<(
            AllKeys<Filter<PosNonCloneKey>>,
            AllValues<Filter<PosNonCloneVal>>,
        )>;

        let k1 = Refined::<i32, Filter<PosI32Key>>::try_new(1).expect("1 > 0");
        let k2 = Refined::<i32, Filter<PosI32Key>>::try_new(2).expect("2 > 0");
        assert_eq!(
            Refined::<i32, Filter<PosI32Key>>::try_new(0).expect_err("0 <= 0"),
            KeyErr::NonPositive
        );
        let mut rmap = BTreeMap::new();
        assert!(rmap.insert(k2, NonCloneVal(-2)).is_none());
        assert!(rmap.insert(k1, NonCloneVal(-1)).is_none());
        let refined = witness_refined_key_map(rmap).expect("valid refined-key map");
        assert_eq!(refined.as_inner().get(&k1), Some(&NonCloneVal(1)));
        assert_eq!(refined.as_inner().get(&k2), Some(&NonCloneVal(2)));

        // Option<i32> key ordering & LenEntries
        let mut omap = BTreeMap::new();
        assert!(omap.insert(Some(2_i32), 20_i32).is_none());
        assert!(omap.insert(None, 10_i32).is_none());
        let oref = Refined::<BTreeMap<Option<i32>, i32>, LenEntries<1, 4>>::try_new(omap)
            .expect("option-key map admits");
        assert_eq!(oref.as_inner().len(), 2);

        // Tuple key ordering & AllValues
        let mut tmap = BTreeMap::new();
        assert!(tmap.insert((1_i32, 2_u8), NonCloneVal(-5)).is_none());
        let tref =
            Refined::<BTreeMap<(i32, u8), NonCloneVal>, AllValues<CanonNonCloneVal>>::try_new(tmap)
                .expect("tuple-key map admits");
        assert_eq!(tref.as_inner().get(&(1, 2)), Some(&NonCloneVal(5)));

        // Exercise PureFilter on pure 2-tuple AllMap variants:
        let mut plv = BTreeMap::new();
        assert!(plv.insert(NonCloneKey(1), NonCloneVal(3)).is_none());
        assert_eq!(
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, PureLenVals>(plv)
                .expect("pure len+vals")
                .len(),
            1
        );

        let mut pkv = BTreeMap::new();
        assert!(pkv.insert(NonCloneKey(1), NonCloneVal(3)).is_none());
        assert_eq!(
            witness_pure_map_rule::<NonCloneKey, NonCloneVal, PureKeysVals>(pkv)
                .expect("pure keys+vals")
                .len(),
            1
        );
    }

    #[test]
    fn full_canon_map_rule_type_alias_sanity() {
        let mut m = BTreeMap::new();
        assert!(m.insert(NonCloneKey(1), NonCloneVal(-3)).is_none());
        let out = <FullCanonMapRule as Rule<BTreeMap<NonCloneKey, NonCloneVal>>>::refine(m)
            .expect("canonicalises");
        assert_eq!(out.get(&NonCloneKey(1)), Some(&NonCloneVal(3)));
    }
}
