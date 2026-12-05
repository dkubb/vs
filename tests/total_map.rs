//! Total maps over `closed_set!` keys (`VS-PRIM-06`, `VS-SELF-03`, `ARC-L2-03`,
//! `ARC-L3-02`).
//!
//! `TotalMap<K, V>` stores exactly one `V` per member of a `closed_set!` key
//! enum in declaration order, supporting panic-free `get`/`Index`, checked
//! `try_get`, duplicate/missing-key rejection in `try_new`, and totality-
//! preserving `from_fn`, `map`, `zip`, and pointwise `PartialOrd`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the public TotalMap + closed_set! API"
)]

use core::cmp::Ordering;

use vs::{TotalMap, TotalMapError, VerifiedOrd, closed_set};

closed_set! {
    /// Cloud deployment environment.
    pub enum Environment {
        /// Local or shared development environment.
        Dev = "dev",
        /// Pre-production staging environment.
        Staging = "staging",
        /// Customer-facing production environment.
        Prod = "prod",
    }
}

#[test]
fn total_map_constructs_from_exact_key_set_and_indexes_totally() {
    let timeouts = TotalMap::try_new([
        (Environment::Prod, 30_u32),
        (Environment::Dev, 5_u32),
        (Environment::Staging, 15_u32),
    ])
    .unwrap();

    // Lookup is total in declaration order regardless of insertion order.
    assert_eq!(timeouts[Environment::Dev], 5);
    assert_eq!(*timeouts.get(Environment::Staging), 15);
    assert_eq!(timeouts.try_get(Environment::Prod), Some(&30));

    let pairs: Vec<(Environment, &u32)> = timeouts.iter().collect();
    assert_eq!(
        pairs,
        vec![
            (Environment::Dev, &5),
            (Environment::Staging, &15),
            (Environment::Prod, &30),
        ],
    );
}

#[test]
fn total_map_rejects_missing_and_duplicate_keys() {
    let missing =
        TotalMap::try_new([(Environment::Dev, 5_u32), (Environment::Prod, 30_u32)]).unwrap_err();
    assert_eq!(
        missing,
        TotalMapError::MissingKey {
            key: Environment::Staging,
        },
    );

    let duplicate = TotalMap::try_new([
        (Environment::Dev, 5_u32),
        (Environment::Staging, 15_u32),
        (Environment::Dev, 99_u32),
        (Environment::Prod, 30_u32),
    ])
    .unwrap_err();
    assert_eq!(
        duplicate,
        TotalMapError::DuplicateKey {
            key: Environment::Dev,
        },
    );
}

#[test]
fn total_map_from_fn_map_zip_and_pointwise_order_preserve_totality() {
    let base = TotalMap::from_fn(|env: Environment| match env {
        Environment::Dev => 1_u32,
        Environment::Staging => 2_u32,
        Environment::Prod => 3_u32,
    });

    let doubled = base.clone().map(|_env, v| v.checked_mul(2).unwrap());
    assert_eq!(doubled[Environment::Dev], 2);
    assert_eq!(doubled[Environment::Staging], 4);
    assert_eq!(doubled[Environment::Prod], 6);

    // Pointwise partial order: `base < doubled` on every coordinate.
    assert!(base < doubled);

    // Incomparable maps: higher on Dev, lower on Prod.
    let mixed = TotalMap::from_fn(|env: Environment| match env {
        Environment::Dev => 10_u32,
        Environment::Staging => 2_u32,
        Environment::Prod => 0_u32,
    });
    assert_eq!(base.partial_cmp(&mixed), None);
    // Lexicographical `VerifiedOrd` remains total in declaration order (`1 < 10`).
    assert_eq!(base.verified_cmp(&mixed), Ordering::Less);

    let zipped = base.zip(doubled);
    assert_eq!(zipped[Environment::Dev], (1, 2));
    assert_eq!(zipped[Environment::Staging], (2, 4));
    assert_eq!(zipped[Environment::Prod], (3, 6));
}
