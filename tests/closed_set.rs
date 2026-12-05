//! Closed-set enums via the `closed_set!` macro (`VS-PRIM-06`, `VS-API-03`,
//! `ARC-L3-02`, `ARC-MIG-01`).
//!
//! One declaration — variants paired with their wire strings — derives the
//! enum, `ClosedSet` (`members`, `member_at`, `index_of`, `as_str`),
//! `COUNT`, verified `parse`, `schema()`, `FromStr`, `TryFrom<&str>`,
//! `Display`, `AsRef<str>`, `Model`/`StableModel`/`VerifiedClone`/`VerifiedEq`/
//! `VerifiedOrd`, and declaration-time duplicate-wire rejection.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the public closed_set! API"
)]

use core::cmp::Ordering;
use core::error::Error;

use vs::{
    ClosedSet, Model, Schema, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd, closed_set,
    parse_closed_set, verify_table,
};

closed_set! {
    /// Account activity status as reported by the provider.
    pub enum ActivityStatus {
        /// The account is in active use.
        Active = "active",
        /// The account is dormant.
        Inactive = "inactive",
    }
}

closed_set! {
    /// Multi-variant status with shared prefixes and >8 members to exercise
    /// bounded `ClosedSetError` display formatting.
    enum PipelineStage {
        Stage0 = "stage_0",
        Stage1 = "stage_1",
        Stage2 = "stage_2",
        Stage3 = "stage_3",
        Stage4 = "stage_4",
        Stage5 = "stage_5",
        Stage6 = "stage_6",
        Stage7 = "stage_7",
        Stage8 = "stage_8",
        Stage9 = "stage_9",
    }
}

closed_set! {
    /// Single-member closed set.
    pub(crate) enum SingletonToken {
        /// The sole valid wire token.
        Default = "default",
    }
}

const fn assert_model_stable<T: Model + StableModel>() {}

#[test]
fn parses_members_and_displays_the_wire_form() {
    assert_model_stable::<ActivityStatus>();
    assert_eq!(ActivityStatus::COUNT, 2);
    assert_eq!(verify_table::<ActivityStatus>(), Ok(()));

    // Admit: `FromStr` is the boundary morphism.
    let status: ActivityStatus = "active".parse().unwrap();
    assert_eq!(status, ActivityStatus::Active);

    // `TryFrom<&str>` and inherent `parse` are the same morphism.
    let inactive = ActivityStatus::try_from("inactive").unwrap();
    assert_eq!(inactive, ActivityStatus::Inactive);
    assert_eq!(ActivityStatus::parse("active").unwrap(), status);

    // `Display`, `AsRef<str>`, and `ClosedSet::as_str` reconstruct the wire form losslessly.
    assert_eq!(status.to_string(), "active");
    assert_eq!(inactive.to_string(), "inactive");
    assert_eq!(status.as_ref(), "active");
    assert_eq!(inactive.as_str(), "inactive");
    assert_eq!(status.index_of(), 0);
    assert_eq!(inactive.index_of(), 1);
}

#[test]
fn rejects_non_members_with_bounded_value_and_expected_set() {
    let err = "actve".parse::<ActivityStatus>().unwrap_err();
    let _: &dyn Error = &err;
    assert_eq!(err.value(), "actve");
    assert_eq!(err.expected(), ActivityStatus::members());
    assert_eq!(
        err.to_string(),
        r#"invalid value "actve": expected one of "active", "inactive""#,
    );

    // >8 members truncates the expected list with an overflow count.
    let stage_err = PipelineStage::parse("stage_99").unwrap_err();
    assert!(stage_err.to_string().contains("(10 total)"));
}

#[test]
fn round_trips_through_parse_closed_set_and_exposes_schema() {
    let wire = ActivityStatus::Inactive.as_str();
    assert_eq!(wire, "inactive");
    let back: ActivityStatus = parse_closed_set(wire).unwrap();
    assert_eq!(back, ActivityStatus::Inactive);

    assert_eq!(
        ActivityStatus::schema(),
        Schema::try_enumerated_strs(&["active", "inactive"]).unwrap(),
    );
    assert_eq!(
        SingletonToken::schema(),
        Schema::try_enumerated_strs(&["default"]).unwrap(),
    );
}

#[test]
fn supports_verified_traits_ordering_and_member_at() {
    assert_eq!(
        ActivityStatus::member_at(0),
        Some(("active", ActivityStatus::Active))
    );
    assert_eq!(
        ActivityStatus::member_at(1),
        Some(("inactive", ActivityStatus::Inactive))
    );
    assert_eq!(ActivityStatus::member_at(2), None);

    assert_eq!(
        ActivityStatus::Active.verified_clone(),
        ActivityStatus::Active
    );
    assert!(ActivityStatus::Active.verified_eq(&ActivityStatus::Active));
    assert!(!ActivityStatus::Active.verified_eq(&ActivityStatus::Inactive));
    assert_eq!(
        ActivityStatus::Active.verified_cmp(&ActivityStatus::Inactive),
        Ordering::Less,
    );
    assert!(ActivityStatus::Active < ActivityStatus::Inactive);

    assert_eq!(PipelineStage::COUNT, 10);
    assert_eq!(verify_table::<PipelineStage>(), Ok(()));
    assert_eq!(PipelineStage::Stage9.index_of(), 9);
    assert_eq!(
        PipelineStage::parse("stage_9").unwrap(),
        PipelineStage::Stage9
    );

    assert_eq!(SingletonToken::COUNT, 1);
    assert_eq!(verify_table::<SingletonToken>(), Ok(()));
    assert_eq!(
        SingletonToken::parse("default").unwrap(),
        SingletonToken::Default
    );
}
