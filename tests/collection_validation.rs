//! Collection and map primitives: length, items, uniqueness, ordering,
//! cross-family composition, and weakening (`ARC-L1-03`, `ARC-L1-05`).
//!
//! Covers `LenItems`, `AllItems`, `Distinct`, `UniqueByKey`, `Sorted`,
//! `NoneOf`, `AnyOf`, custom `KeyFn` / `ItemPredicate`, `AndCollection`,
//! `AllItems<Trim<_>>`, map `AllMap` / `LenEntries` / `AllKeys` / `AllValues`,
//! and a nominal `OrderItemList` domain newtype with flat errors.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    clippy::missing_errors_doc,
    missing_docs,
    reason = "integration test: unwrap keeps the focus on the API; pedagogical try_new omits doc"
)]

use core::cmp::Ordering;
use core::convert::Infallible;
use std::collections::BTreeMap;
use vs::primitive::{
    AllItems, AllKeys, AllMap, AllValues, AndCollection, AnyOf, AtLeast, CollectionError, Distinct,
    IdentityKey, ItemPredicate, KeyFn, LenChars, LenEntries, LenItems, MapError, NonEmpty, NoneOf,
    NumericError, Positive, Sorted, StringError, UniqueByKey, Within,
};
use vs::transform::Trim;
use vs::{And, Model, Refined, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

/// Custom `KeyFn<(i32, i32)>`: project the second tuple field.
enum BySecond {}

impl KeyFn<(i32, i32)> for BySecond {
    type Key = i32;

    fn keys_eq(a: &(i32, i32), b: &(i32, i32)) -> bool {
        a.1 == b.1
    }

    fn keys_cmp(a: &(i32, i32), b: &(i32, i32)) -> Ordering {
        a.1.cmp(&b.1)
    }
}

/// Custom `ItemPredicate<i32>`: detect zero.
enum IsZero {}

impl ItemPredicate<i32> for IsZero {
    fn matches(value: &i32) -> bool {
        *value == 0
    }
}

/// Opaque order-line identifier implementing Layer 0 verified comparison traits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ItemId(pub u32);

impl Model for ItemId {
    type M = u32;
}

impl StableModel for ItemId {}

impl VerifiedClone for ItemId {
    fn verified_clone(&self) -> Self {
        *self
    }
}

impl VerifiedEq for ItemId {
    fn verified_eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl VerifiedOrd for ItemId {
    fn verified_cmp(&self, other: &Self) -> Ordering {
        self.0.cmp(&other.0)
    }
}

/// Nominal domain newtype wrapping a composed collection rule:
/// - `LenItems<1, 100>` — non-empty, at most 100 items.
/// - `Distinct` — no duplicate IDs.
/// - `Sorted<IdentityKey>` — ascending (strictly ascending with `Distinct`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderItemList(Refined<Vec<ItemId>, And<LenItems<1, 100>, And<Distinct, Sorted>>>);

/// Flat domain error naming each externally observable failure mode.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum OrderItemListError {
    /// Length is outside the admissible range (`1..=100`).
    #[error("order item list length {actual} not in 1..=100")]
    Length { actual: usize },
    /// The item at `index` duplicates an earlier item.
    #[error("order item list has a duplicate at index {index}")]
    Duplicate { index: usize },
    /// The item at `index` breaks ascending order.
    #[error("order item list is out of order at index {index}")]
    OutOfOrder { index: usize },
}

impl OrderItemList {
    /// Validate `raw` and wrap into `OrderItemList`.
    #[expect(
        clippy::unreachable,
        clippy::rest_pattern_accessible_field,
        reason = "pedagogical integration test matching residual CollectionError variants"
    )]
    pub fn try_new(raw: Vec<ItemId>) -> Result<Self, OrderItemListError> {
        Refined::try_new(raw)
            .map(Self)
            .map_err(|err: CollectionError<Infallible>| match err {
                CollectionError::LenOutOfRange { actual } => OrderItemListError::Length { actual },
                CollectionError::DuplicateKey { index } => OrderItemListError::Duplicate { index },
                CollectionError::Unsorted { index } => OrderItemListError::OutOfOrder { index },
                CollectionError::BadItem { .. }
                | CollectionError::ForbiddenItem { .. }
                | CollectionError::NoneMatched => {
                    unreachable!("composition emits only LenOutOfRange, DuplicateKey, and Unsorted")
                }
            })
    }

    /// Borrow the inner vector.
    #[must_use]
    pub fn as_inner(&self) -> &[ItemId] {
        self.0.as_inner()
    }
}

#[test]
fn len_items_bounds_collection_length_inclusively() {
    let bounded: Refined<Vec<i32>, LenItems<1, 3>> = Refined::try_new(vec![1, 2]).unwrap();
    assert_eq!(bounded.as_inner(), &[1, 2]);

    let widened: Refined<Vec<i32>, LenItems<0, 8>> = bounded.weaken();
    assert_eq!(widened.as_inner(), &[1, 2]);
}

#[test]
fn all_items_lifts_item_rule_and_carries_index_with_source_error() {
    let bad = Refined::<Vec<i32>, AllItems<Within<0, 100>>>::try_new(vec![0, 50, 101]).unwrap_err();
    assert_eq!(
        bad,
        CollectionError::BadItem {
            index: 2,
            source: NumericError::OutOfRange { value: 101 },
        },
    );

    let ok: Refined<Vec<i32>, AllItems<Within<10, 20>>> = Refined::try_new(vec![10, 20]).unwrap();
    let wide: Refined<Vec<i32>, AllItems<Within<0, 100>>> = ok.weaken();
    assert_eq!(wide.as_inner(), &[10, 20]);
}

#[test]
fn distinct_admits_unique_items_including_borrowed_elements() {
    let distinct: Refined<Vec<i32>, Distinct> = Refined::try_new(vec![1, 2, 3]).unwrap();
    assert_eq!(distinct.as_inner(), &[1, 2, 3]);

    let borrowed: Refined<Vec<&str>, Distinct> = Refined::try_new(vec!["a", "b", "c"]).unwrap();
    assert_eq!(borrowed.as_inner(), &["a", "b", "c"]);
}

#[test]
fn unique_by_key_admits_unique_by_custom_projection() {
    type UniqueBySecond = Refined<Vec<(i32, i32)>, UniqueByKey<BySecond>>;
    let by_key: UniqueBySecond = Refined::try_new(vec![(1, 10), (2, 20), (3, 30)]).unwrap();
    assert_eq!(by_key.as_inner().len(), 3);
}

#[test]
fn sorted_admits_ascending_order_non_strict() {
    let sorted: Refined<Vec<i32>, Sorted<IdentityKey>> =
        Refined::try_new(vec![1, 2, 2, 5]).unwrap();
    assert_eq!(sorted.as_inner(), &[1, 2, 2, 5]);
}

#[test]
fn none_of_and_any_of_enforce_item_predicates() {
    let no_zeros: Refined<Vec<i32>, NoneOf<IsZero>> = Refined::try_new(vec![1, 2, 3]).unwrap();
    assert_eq!(no_zeros.as_inner(), &[1, 2, 3]);

    let has_zero: Refined<Vec<i32>, AnyOf<IsZero>> = Refined::try_new(vec![1, 0, 2]).unwrap();
    assert_eq!(has_zero.as_inner(), &[1, 0, 2]);
}

#[test]
fn cross_family_all_items_trim_and_and_collection_weakening() {
    type BoundedTrimmed =
        AndCollection<LenItems<1, 4>, AllItems<Trim<LenChars<2, 8>>>, StringError>;
    type WiderLenTrimmed =
        AndCollection<LenItems<0, 16>, AllItems<Trim<LenChars<2, 8>>>, StringError>;
    type WiderBothTrimmed = AndCollection<LenItems<0, 16>, AllItems<Trim<NonEmpty>>, StringError>;

    let refined: Refined<Vec<String>, BoundedTrimmed> =
        Refined::try_new(vec!["  alpha ".to_string(), "\tbeta\n".to_string()]).unwrap();
    assert_eq!(
        refined.as_inner(),
        &["alpha".to_string(), "beta".to_string()]
    );

    let bad_item = Refined::<Vec<String>, BoundedTrimmed>::try_new(vec![
        "  ok  ".to_string(),
        "   ".to_string(),
    ])
    .unwrap_err();
    assert_eq!(
        bad_item,
        CollectionError::BadItem {
            index: 1,
            source: StringError::CharCountOutOfRange { actual: 0 },
        }
    );

    let wider_len: Refined<Vec<String>, WiderLenTrimmed> = refined.weaken_left();
    let wider_items: Refined<Vec<String>, WiderBothTrimmed> = wider_len.weaken_right();
    let projected: Refined<Vec<String>, AllItems<Trim<NonEmpty>>> = wider_items.project_right();
    assert_eq!(
        projected.as_inner(),
        &["alpha".to_string(), "beta".to_string()]
    );
}

#[test]
fn cross_family_map_composition_and_weakening() {
    type ConfigMap = AllMap<(
        LenEntries<1, 4>,
        AllKeys<Positive>,
        AllValues<Trim<NonEmpty>>,
    )>;

    let mut raw = BTreeMap::new();
    raw.insert(1_i32, "  fast  ".to_string());
    raw.insert(2_i32, "\tsafe\n".to_string());
    let cfg: Refined<BTreeMap<i32, String>, ConfigMap> = Refined::try_new(raw).unwrap();
    assert_eq!(cfg.as_inner().get(&1).map(String::as_str), Some("fast"));
    assert_eq!(cfg.as_inner().get(&2).map(String::as_str), Some("safe"));

    let mut bad_key = BTreeMap::new();
    bad_key.insert(0_i32, "ok".to_string());
    assert_eq!(
        Refined::<BTreeMap<i32, String>, ConfigMap>::try_new(bad_key).unwrap_err(),
        MapError::BadKey {
            index: 0,
            source: NumericError::OutOfRange { value: 0 },
        }
    );

    let mut key_map = BTreeMap::new();
    key_map.insert(5_i32, "v");
    let pos_keys: Refined<BTreeMap<i32, &str>, AllKeys<Positive>> =
        Refined::try_new(key_map).unwrap();
    let ge_one_keys: Refined<BTreeMap<i32, &str>, AllKeys<AtLeast<1>>> = pos_keys.weaken();
    assert_eq!(ge_one_keys.as_inner().get(&5), Some(&"v"));
}

#[test]
fn order_item_list_newtype_flattens_composed_collection_error() {
    let ok = OrderItemList::try_new(vec![ItemId(1), ItemId(2), ItemId(5)]).unwrap();
    assert_eq!(ok.as_inner(), &[ItemId(1), ItemId(2), ItemId(5)]);

    let too_short = OrderItemList::try_new(vec![]).unwrap_err();
    assert_eq!(too_short, OrderItemListError::Length { actual: 0 });

    let duplicate = OrderItemList::try_new(vec![ItemId(1), ItemId(2), ItemId(2)]).unwrap_err();
    assert_eq!(duplicate, OrderItemListError::Duplicate { index: 2 });

    let out_of_order = OrderItemList::try_new(vec![ItemId(1), ItemId(5), ItemId(2)]).unwrap_err();
    assert_eq!(out_of_order, OrderItemListError::OutOfOrder { index: 2 });
}
