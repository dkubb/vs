//! Foreign carrier integration fixtures (`VS-CORE-02`, `VS-CORE-04`,
//! `VS-PRIM-04`, `VS-PRIM-06`, `ARC-L0-01`, `ARC-TEST-01`, `ARC-MIG-01`).
//!
//! Exercises the two distinct foreign-carrier patterns side by side:
//! 1. **Non-`Copy` foreign newtype** (`ForeignId` wrapping a heap-allocated
//!    `String` + sequence number) implementing `Model`, `StableModel`,
//!    `VerifiedClone`, `VerifiedEq`, and `VerifiedOrd` so it composes directly
//!    inside `Vec<ForeignId>` with `Distinct`, `Sorted`, `UniqueByKey`,
//!    `AllItems`, `NonEmptyVec`, `LenItems`, `map_items`, `try_push`,
//!    `try_extend`, `serde`, and `proptest`.
//! 2. **`Opaque<CopyThirdParty>`** wrapping a `Copy` foreign struct with no
//!    `Model` impl, exercising `Model`, `StableModel`, `VerifiedClone` (supplied
//!    by `vs-core` for `T: Copy`), zero-cost transparent layout,
//!    `Refined<Opaque<CopyThirdParty>, CustomRule>`, and composition inside
//!    `Vec<Opaque<CopyThirdParty>>` and `BTreeMap<K, Opaque<CopyThirdParty>>`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps focus on foreign carrier contracts"
)]

use core::cmp::Ordering;
use core::convert::Infallible;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use core::mem::{align_of, size_of};
use std::collections::BTreeMap;
use vs::primitive::{
    AllItems, AllKeys, AllMap, AllValues, AndCollection, CollectionError, Distinct, IdentityKey,
    KeyFn, LenEntries, LenItems, MapError, NonEmptyVec, Positive, PushError, Sorted, UniqueByKey,
};
use vs::{
    And, Check, Filter, Model, Opaque, Refined, Rule, SpecRule, StableModel, VerifiedClone,
    VerifiedEq, VerifiedOrd,
};

// ─── 1. Non-`Copy` foreign newtype with per-type verified law impls ──────────

/// Simulated third-party non-`Copy` type (e.g., heap-backed external resource ID).
mod external_non_copy {
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
    pub struct RawForeignId {
        pub namespace: String,
        pub seq: u64,
    }
}

/// Local newtype around a non-`Copy` foreign struct implementing the Layer 0
/// modeling and verified comparison traits (`ARC-L0-01`, `ARC-MIG-01`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
struct ForeignId(external_non_copy::RawForeignId);

impl ForeignId {
    fn new(namespace: &str, seq: u64) -> Self {
        Self(external_non_copy::RawForeignId {
            namespace: namespace.to_string(),
            seq,
        })
    }

    fn namespace(&self) -> &str {
        &self.0.namespace
    }

    const fn seq(&self) -> u64 {
        self.0.seq
    }
}

impl Model for ForeignId {
    type M = (String, u64);
}

impl StableModel for ForeignId {}

impl VerifiedClone for ForeignId {
    fn verified_clone(&self) -> Self {
        self.clone()
    }
}

impl VerifiedEq for ForeignId {
    fn verified_eq(&self, other: &Self) -> bool {
        self == other
    }
}

impl VerifiedOrd for ForeignId {
    fn verified_cmp(&self, other: &Self) -> Ordering {
        self.cmp(other)
    }
}

/// Custom `KeyFn<ForeignId>` projecting only the namespace string.
enum ByNamespace {}

impl KeyFn<ForeignId> for ByNamespace {
    type Key = String;

    fn keys_eq(a: &ForeignId, b: &ForeignId) -> bool {
        a.namespace() == b.namespace()
    }

    fn keys_cmp(a: &ForeignId, b: &ForeignId) -> Ordering {
        a.namespace().cmp(b.namespace())
    }
}

/// Domain check on `ForeignId`: namespace must be non-empty and `seq > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ForeignIdError {
    EmptyNamespace,
    ZeroSeq,
}

impl Model for ForeignIdError {
    type M = Self;
}

impl Display for ForeignIdError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyNamespace => f.write_str("foreign id namespace must not be empty"),
            Self::ZeroSeq => f.write_str("foreign id sequence must be non-zero"),
        }
    }
}

impl Error for ForeignIdError {}

struct ValidForeignIdCheck;

impl Check<ForeignId> for ValidForeignIdCheck {
    type Error = ForeignIdError;

    fn check(v: &ForeignId) -> Result<(), Self::Error> {
        if v.namespace().is_empty() {
            return Err(ForeignIdError::EmptyNamespace);
        }
        if v.seq() == 0 {
            return Err(ForeignIdError::ZeroSeq);
        }
        Ok(())
    }
}

// ─── 2. `Copy` third-party foreign struct wrapped in `Opaque<T>` ─────────────

/// Simulated third-party `Copy` struct with NO `Model` or `StableModel` impl.
mod external_copy {
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
    pub struct CopyThirdParty {
        pub region_id: u16,
        pub token: u32,
    }
}

use external_copy::CopyThirdParty;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ThirdPartyError {
    ZeroRegion,
    ZeroToken,
}

impl Model for ThirdPartyError {
    type M = Self;
}

impl Display for ThirdPartyError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroRegion => f.write_str("third-party region_id must be non-zero"),
            Self::ZeroToken => f.write_str("third-party token must be non-zero"),
        }
    }
}

impl Error for ThirdPartyError {}

/// Pure `Check` over `Opaque<CopyThirdParty>` (used via `Filter<...>`).
struct ValidThirdPartyCheck;

impl Check<Opaque<CopyThirdParty>> for ValidThirdPartyCheck {
    type Error = ThirdPartyError;

    fn check(v: &Opaque<CopyThirdParty>) -> Result<(), Self::Error> {
        if v.0.region_id == 0 {
            return Err(ThirdPartyError::ZeroRegion);
        }
        if v.0.token == 0 {
            return Err(ThirdPartyError::ZeroToken);
        }
        Ok(())
    }
}

/// Custom hand-written `Rule<Opaque<CopyThirdParty>>` normalizing reserved high
/// bits or validating region bounds.
enum CustomThirdPartyRule {}

impl SpecRule<Opaque<CopyThirdParty>> for CustomThirdPartyRule {
    type Error = ThirdPartyError;
}

impl Rule<Opaque<CopyThirdParty>> for CustomThirdPartyRule {
    fn refine(raw: Opaque<CopyThirdParty>) -> Result<Opaque<CopyThirdParty>, Self::Error> {
        ValidThirdPartyCheck::check(&raw)?;
        Ok(raw)
    }
}

const fn assert_stable_and_verified_clone<T: StableModel + VerifiedClone>() {}

#[test]
fn non_copy_foreign_newtype_supports_distinct_sorted_unique_all_items_and_non_empty() {
    type StrictList = And<LenItems<1, 4>, And<Distinct, Sorted<IdentityKey>>>;
    type ValidNonEmptyIds =
        AndCollection<NonEmptyVec<4>, AllItems<Filter<ValidForeignIdCheck>>, ForeignIdError>;

    assert_stable_and_verified_clone::<ForeignId>();

    let a1 = ForeignId::new("alpha", 1);
    let a2 = ForeignId::new("alpha", 2);
    let b1 = ForeignId::new("beta", 1);
    let c1 = ForeignId::new("gamma", 1);

    // Distinct + Sorted<IdentityKey> over non-Copy Vec<ForeignId>.
    let strict: Refined<Vec<ForeignId>, StrictList> =
        Refined::try_new(vec![a1.clone(), a2.clone(), b1.clone()]).unwrap();
    assert_eq!(strict.as_inner().len(), 3);
    assert_eq!(strict.clone(), strict);

    // Duplicate detected at exact index.
    let dup =
        Refined::<Vec<ForeignId>, StrictList>::try_new(vec![a1.clone(), a1.clone()]).unwrap_err();
    assert_eq!(dup, CollectionError::DuplicateKey { index: 1 });

    // Out-of-order detected at exact index.
    let unsorted =
        Refined::<Vec<ForeignId>, StrictList>::try_new(vec![b1.clone(), a1.clone()]).unwrap_err();
    assert_eq!(unsorted, CollectionError::Unsorted { index: 1 });

    // Empty rejected by leading LenItems<1, 4>.
    let empty: CollectionError<Infallible> =
        Refined::<Vec<ForeignId>, StrictList>::try_new(vec![]).unwrap_err();
    assert_eq!(empty, CollectionError::LenOutOfRange { actual: 0 });

    // UniqueByKey projecting namespace rejects same-namespace entries even when seq differs.
    let unique_ns: Refined<Vec<ForeignId>, UniqueByKey<ByNamespace>> =
        Refined::try_new(vec![a1.clone(), b1.clone(), c1]).unwrap();
    assert_eq!(unique_ns.as_inner().len(), 3);
    assert_eq!(
        Refined::<Vec<ForeignId>, UniqueByKey<ByNamespace>>::try_new(vec![a1.clone(), a2]),
        Err(CollectionError::DuplicateKey { index: 1 }),
    );

    // AllItems + NonEmptyVec via AndCollection.
    let valid_ids: Refined<Vec<ForeignId>, ValidNonEmptyIds> =
        Refined::try_new(vec![a1.clone(), b1]).unwrap();
    assert_eq!(valid_ids.as_inner().len(), 2);

    let bad_zero_seq =
        Refined::<Vec<ForeignId>, ValidNonEmptyIds>::try_new(vec![a1, ForeignId::new("beta", 0)])
            .unwrap_err();
    assert_eq!(
        bad_zero_seq,
        CollectionError::BadItem {
            index: 1,
            source: ForeignIdError::ZeroSeq,
        },
    );
}

#[test]
fn non_copy_foreign_newtype_supports_map_items_non_empty_accessors_try_push_and_try_extend() {
    let mut ids: Refined<Vec<ForeignId>, NonEmptyVec<3>> =
        Refined::try_new(vec![ForeignId::new("alpha", 1)]).unwrap();

    // Total non-empty accessors.
    assert_eq!(ids.first().namespace(), "alpha");
    assert_eq!(ids.last().seq(), 1);
    let (head, tail) = ids.split_first();
    assert_eq!(head.namespace(), "alpha");
    assert_eq!(tail, []);

    // Checked in-place `try_push`.
    ids.try_push(ForeignId::new("beta", 2)).unwrap();
    assert_eq!(ids.as_inner().len(), 2);

    // All-or-nothing `try_extend`: overflowing batch leaves receiver untouched
    // and returns the full staged payload inside `PushError::CapacityFull`.
    let overflow_batch = vec![ForeignId::new("gamma", 3), ForeignId::new("delta", 4)];
    let extend_err = ids.try_extend(overflow_batch.clone()).unwrap_err();
    assert_eq!(
        extend_err,
        PushError::CapacityFull {
            payload: overflow_batch,
            max: 3,
        },
    );
    assert_eq!(ids.as_inner().len(), 2);

    // Fitting `try_extend` commits cleanly, filling capacity to MAX (3).
    ids.try_extend(vec![ForeignId::new("gamma", 3)]).unwrap();
    assert_eq!(ids.as_inner().len(), 3);

    // Pushing at MAX returns CapacityFull with the exact rejected element.
    let rejected = ForeignId::new("epsilon", 5);
    assert_eq!(
        ids.try_push(rejected.clone()),
        Err(PushError::CapacityFull {
            payload: rejected,
            max: 3,
        }),
    );

    // Proof-preserving `map_items` transforms Vec<ForeignId> -> Vec<String>
    // while keeping NonEmptyVec<3> intact.
    let labels: Refined<Vec<String>, NonEmptyVec<3>> =
        ids.map_items(|id| format!("{}:{}", id.namespace(), id.seq()));
    assert_eq!(
        labels.as_inner(),
        &[
            "alpha:1".to_string(),
            "beta:2".to_string(),
            "gamma:3".to_string()
        ],
    );
}

#[test]
fn opaque_copy_third_party_preserves_zero_cost_layout_clone_and_container_composition() {
    type ValidTokenVec =
        AndCollection<LenItems<1, 4>, AllItems<Filter<ValidThirdPartyCheck>>, ThirdPartyError>;
    type TokenTable = AllMap<(
        LenEntries<1, 4>,
        AllKeys<Positive>,
        AllValues<Filter<ValidThirdPartyCheck>>,
    )>;

    assert_stable_and_verified_clone::<Opaque<CopyThirdParty>>();

    // Zero-cost transparent layout (`VS-CORE-03`, `VS-CORE-04`).
    assert_eq!(
        size_of::<Refined<Opaque<CopyThirdParty>, CustomThirdPartyRule>>(),
        size_of::<CopyThirdParty>(),
    );
    assert_eq!(
        align_of::<Refined<Opaque<CopyThirdParty>, CustomThirdPartyRule>>(),
        align_of::<CopyThirdParty>(),
    );

    let raw = CopyThirdParty {
        region_id: 7,
        token: 42,
    };
    let wrapped = Opaque(raw);
    assert_eq!(wrapped.verified_clone(), wrapped);

    // Custom `Rule<Opaque<CopyThirdParty>>` and `Filter<ValidThirdPartyCheck>`.
    let refined: Refined<Opaque<CopyThirdParty>, CustomThirdPartyRule> =
        Refined::try_new(wrapped).unwrap();
    let cloned = refined;
    assert_eq!(cloned.as_inner().0, raw);
    assert_eq!(cloned.into_inner().0, raw);

    assert_eq!(
        Refined::<Opaque<CopyThirdParty>, CustomThirdPartyRule>::try_new(Opaque(CopyThirdParty {
            region_id: 0,
            token: 42,
        })),
        Err(ThirdPartyError::ZeroRegion),
    );
    assert_eq!(
        Refined::<Opaque<CopyThirdParty>, Filter<ValidThirdPartyCheck>>::try_new(Opaque(
            CopyThirdParty {
                region_id: 7,
                token: 0,
            },
        )),
        Err(ThirdPartyError::ZeroToken),
    );

    // Composition inside `Vec<Opaque<CopyThirdParty>>`.
    let vec_refined: Refined<Vec<Opaque<CopyThirdParty>>, ValidTokenVec> = Refined::try_new(vec![
        Opaque(CopyThirdParty {
            region_id: 1,
            token: 100,
        }),
        Opaque(CopyThirdParty {
            region_id: 2,
            token: 200,
        }),
    ])
    .unwrap();
    assert_eq!(vec_refined.as_inner().len(), 2);

    // Composition inside `BTreeMap<i32, Opaque<CopyThirdParty>>`.
    let mut table = BTreeMap::new();
    table.insert(
        1_i32,
        Opaque(CopyThirdParty {
            region_id: 1,
            token: 100,
        }),
    );
    table.insert(
        2_i32,
        Opaque(CopyThirdParty {
            region_id: 2,
            token: 200,
        }),
    );
    let refined_table: Refined<BTreeMap<i32, Opaque<CopyThirdParty>>, TokenTable> =
        Refined::try_new(table).unwrap();
    assert_eq!(refined_table.as_inner().get(&2).unwrap().0.token, 200);

    let mut bad_table = BTreeMap::new();
    bad_table.insert(
        1_i32,
        Opaque(CopyThirdParty {
            region_id: 1,
            token: 0,
        }),
    );
    assert_eq!(
        Refined::<BTreeMap<i32, Opaque<CopyThirdParty>>, TokenTable>::try_new(bad_table)
            .unwrap_err(),
        MapError::BadValue {
            index: 0,
            source: ThirdPartyError::ZeroToken,
        },
    );
}

#[cfg(feature = "serde")]
#[test]
fn foreign_carriers_round_trip_and_reject_invalid_wire_payloads() {
    type StrictForeignVec = And<LenItems<1, 4>, And<Distinct, Sorted<IdentityKey>>>;

    let ids: Refined<Vec<ForeignId>, StrictForeignVec> =
        Refined::try_new(vec![ForeignId::new("alpha", 1), ForeignId::new("beta", 2)]).unwrap();
    let json = serde_json::to_string(&ids).unwrap();
    assert_eq!(
        serde_json::from_str::<Refined<Vec<ForeignId>, StrictForeignVec>>(&json).unwrap(),
        ids,
    );
    // Unsorted JSON payload rejected on wire ingress.
    let unsorted_json = r#"[{"namespace":"beta","seq":2},{"namespace":"alpha","seq":1}]"#;
    drop(
        serde_json::from_str::<Refined<Vec<ForeignId>, StrictForeignVec>>(unsorted_json)
            .unwrap_err(),
    );

    // `Opaque<CopyThirdParty>` serializes transparently inside `Refined` and `BTreeMap`.
    let token: Refined<Opaque<CopyThirdParty>, Filter<ValidThirdPartyCheck>> =
        Refined::try_new(Opaque(CopyThirdParty {
            region_id: 3,
            token: 99,
        }))
        .unwrap();
    let token_json = serde_json::to_string(&token).unwrap();
    assert_eq!(token_json, r#"{"region_id":3,"token":99}"#);
    assert_eq!(
        serde_json::from_str::<Refined<Opaque<CopyThirdParty>, Filter<ValidThirdPartyCheck>>>(
            &token_json,
        )
        .unwrap(),
        token,
    );
    drop(
        serde_json::from_str::<Refined<Opaque<CopyThirdParty>, Filter<ValidThirdPartyCheck>>>(
            r#"{"region_id":0,"token":99}"#,
        )
        .unwrap_err(),
    );
}

#[cfg(feature = "proptest")]
mod foreign_proptest {
    use super::{
        CopyThirdParty, Distinct, ForeignId, IdentityKey, LenItems, Opaque, Refined, Sorted,
        ValidForeignIdCheck, ValidThirdPartyCheck,
    };
    use proptest::prelude::*;
    use vs::primitive::AllItems;
    use vs::{And, ArbitraryCheck, Filter};

    impl Arbitrary for ForeignId {
        type Parameters = ();
        type Strategy = BoxedStrategy<Self>;

        fn arbitrary_with((): Self::Parameters) -> Self::Strategy {
            ("[a-z]{1,6}", 1_u64..=100_u64)
                .prop_map(|(ns, seq)| Self::new(&ns, seq))
                .boxed()
        }
    }

    impl ArbitraryCheck<ForeignId> for ValidForeignIdCheck {
        type Strategy = BoxedStrategy<ForeignId>;

        fn arbitrary_strategy() -> Self::Strategy {
            any::<ForeignId>()
        }
    }

    impl Arbitrary for CopyThirdParty {
        type Parameters = ();
        type Strategy = BoxedStrategy<Self>;

        fn arbitrary_with((): Self::Parameters) -> Self::Strategy {
            (1_u16..=50_u16, 1_u32..=1_000_u32)
                .prop_map(|(region_id, token)| Self { region_id, token })
                .boxed()
        }
    }

    impl ArbitraryCheck<Opaque<CopyThirdParty>> for ValidThirdPartyCheck {
        type Strategy = BoxedStrategy<Opaque<CopyThirdParty>>;

        fn arbitrary_strategy() -> Self::Strategy {
            any::<Opaque<CopyThirdParty>>()
        }
    }

    proptest! {
        #[test]
        fn foreign_newtype_and_opaque_copy_arbitrary_strategies_hold_invariants(
            distinct_ids in any::<Refined<Vec<ForeignId>, Distinct>>(),
            sorted_ids in any::<Refined<Vec<ForeignId>, Sorted<IdentityKey>>>(),
            valid_ids in any::<Refined<Vec<ForeignId>, And<LenItems<1, 4>, Distinct>>>(),
            checked_ids in any::<Refined<Vec<ForeignId>, AllItems<Filter<ValidForeignIdCheck>>>>(),
            opaque_tok in any::<Refined<Opaque<CopyThirdParty>, Filter<ValidThirdPartyCheck>>>(),
        ) {
            for (i, left) in distinct_ids.as_inner().iter().enumerate() {
                let next_idx = i.checked_add(1).unwrap();
                for right in distinct_ids.as_inner().iter().skip(next_idx) {
                    prop_assert_ne!(left, right);
                }
            }
            for pair in sorted_ids.as_inner().windows(2) {
                if let [first, second] = pair {
                    prop_assert!(first <= second);
                }
            }
            prop_assert!((1..=4).contains(&valid_ids.as_inner().len()));
            prop_assert!(checked_ids.as_inner().iter().all(|id| !id.namespace().is_empty() && id.seq() > 0));
            prop_assert!(opaque_tok.as_inner().0.region_id > 0);
            prop_assert!(opaque_tok.as_inner().0.token > 0);
        }
    }
}
