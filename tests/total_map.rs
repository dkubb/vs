//! Total maps over `closed_set!` key enums.
//!
//! The carrier owns exactly one value per declared key, normalizes
//! construction into declaration order, provides total lookup, and
//! preserves the key-set proof through pointwise map and zip.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use core::cmp::Ordering;

use whittle::{TotalMap, TotalMapError, closed_set};

closed_set! {
    /// A capability in the test registry.
    pub enum Capability {
        /// Read access.
        Read = "read",
        /// Write access.
        Write = "write",
        /// Execute access.
        Execute = "execute",
    }
}

#[test]
fn constructs_only_complete_unique_assignments() {
    let grant = TotalMap::try_new([
        (Capability::Execute, 3_u32),
        (Capability::Read, 1),
        (Capability::Write, 2),
    ])
    .unwrap();

    assert_eq!(grant[Capability::Read], 1);
    assert_eq!(grant[Capability::Write], 2);
    assert_eq!(grant[Capability::Execute], 3);

    let missing = TotalMap::try_new([(Capability::Read, 1_u32)]).unwrap_err();
    assert_eq!(
        missing,
        TotalMapError::MissingKey {
            key: Capability::Write,
        }
    );

    let duplicate = TotalMap::try_new([
        (Capability::Read, 1_u32),
        (Capability::Read, 2),
        (Capability::Write, 3),
        (Capability::Execute, 4),
    ])
    .unwrap_err();
    assert_eq!(
        duplicate,
        TotalMapError::DuplicateKey {
            key: Capability::Read,
        }
    );
}

#[test]
fn maps_and_zips_without_losing_totality() {
    let grant = TotalMap::from_fn(|capability| match capability {
        Capability::Read => 1_u32,
        Capability::Write => 2,
        Capability::Execute => 3,
    });
    let doubled = grant.clone().map(|_, limit| limit * 2);
    let paired = grant.zip(doubled);

    assert_eq!(paired[Capability::Read], (1, 2));
    assert_eq!(paired[Capability::Write], (2, 4));
    assert_eq!(paired[Capability::Execute], (3, 6));
}

#[test]
fn compares_values_with_the_pointwise_product_order() {
    let low = TotalMap::try_new([
        (Capability::Read, 1_u32),
        (Capability::Write, 2),
        (Capability::Execute, 3),
    ])
    .unwrap();
    let high = TotalMap::try_new([
        (Capability::Read, 2_u32),
        (Capability::Write, 2),
        (Capability::Execute, 4),
    ])
    .unwrap();
    let mixed = TotalMap::try_new([
        (Capability::Read, 3_u32),
        (Capability::Write, 1),
        (Capability::Execute, 4),
    ])
    .unwrap();

    assert_eq!(low.partial_cmp(&high), Some(Ordering::Less));
    assert_eq!(high.partial_cmp(&low), Some(Ordering::Greater));
    assert_eq!(mixed.partial_cmp(&high), None);
}

#[test]
fn returns_none_when_a_pointwise_value_pair_is_incomparable() {
    let incomparable: TotalMap<Capability, f32> = TotalMap::from_fn(|_| f32::NAN);
    let finite: TotalMap<Capability, f32> = TotalMap::from_fn(|_| 0.0);

    assert_eq!(incomparable.partial_cmp(&finite), None);
    assert_eq!(finite.partial_cmp(&finite), Some(Ordering::Equal));
}

#[test]
fn formats_values_with_wire_keys_in_declaration_order() {
    let map = TotalMap::try_new([
        (Capability::Execute, 3_u32),
        (Capability::Read, 1),
        (Capability::Write, 2),
    ])
    .unwrap();

    assert_eq!(
        format!("{map:?}"),
        r#"{"read": 1, "write": 2, "execute": 3}"#,
    );
}
