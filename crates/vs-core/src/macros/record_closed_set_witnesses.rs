//! Layer 3 Verus proof and runtime execution witnesses for [`crate::record!`],
//! [`crate::closed_set!`], `deserialize_rule!`, and `serialize_flat!`
//! (`L3-02`, `ARC-L3-02`, `ARC-MIG-01`, `VS-VERUS-03`, `VS-VERUS-04`,
//! `VS-PRIM-06`, `VS-API-03`).
//!
//! Compiled ONLY under `cfg(any(test, verus_only))` so `scripts/verify`
//! discharges every generated record invariant, split `exec_rule`/`spec_rule`/
//! `proof_equiv` equivalence, closed-set `lemma_table_wf`/`lemma_bijection`,
//! `schema()` denotational exactness, and `TotalMap` integration with Z3, while
//! unit tests exercise every runtime and serde branch for 100% 4-axis coverage.

#![expect(
    clippy::redundant_pub_crate,
    reason = "witness module deliberately exercises `pub(crate)` visibility inside Layer 3 macros"
)]

use crate::algebra::{ClosedSetError, Schema, TotalMap};
#[cfg(verus_only)]
use crate::algebra::{SpecSchemaValue, spec_closed_set_parse};
#[cfg(verus_only)]
use crate::kernel::Model;
use crate::kernel::{Filter, Refined};
#[cfg(verus_only)]
use crate::primitive::ClosedSet;
use alloc::vec::Vec;
use vstd::prelude::*;

// ─── Witness 1: `record!` pure single-source form ────────────────────────────
crate::record! {
    /// Ordered closed integer range (`lo <= hi`) exercising pure `record!`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub(crate) struct WitnessRecordRange {
        /// Inclusive lower bound.
        lo: u32,
        /// Inclusive upper bound.
        hi: u32,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(WitnessRecordRangeError::Inverted)
        }
    }

    verified(Clone, Eq, Ord)

    /// Error returned by [`WitnessRecordRange::try_new`].
    #[derive(Clone, Copy)]
    error WitnessRecordRangeError {
        /// Lower bound exceeds upper bound.
        Inverted => "lo must be <= hi",
    }
}

// ─── Witness 2: `record!` split `exec_rule` / `spec_rule` / `proof_equiv` ───
verus! {

/// Recursive specification sum of a `Seq<int>`.
pub open spec fn spec_sum_u16(xs: Seq<int>) -> int
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        spec_sum_u16(xs.drop_last()) + xs.last()
    }
}

/// Verified exec loop summing `u16` elements into `u64` (requires exec loop
/// proved equivalent to `spec_sum_u16`, motivating `exec_rule`/`spec_rule`/
/// `proof_equiv`).
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::as_conversions,
    clippy::cast_lossless,
    clippy::ptr_arg,
    reason = "Verus loop invariant proves index in bounds and `u64` sum overflow-free for `len <= 1000`, using `&Vec` for `items.model()`"
)]
fn sum_u16_bounded(items: &Vec<u16>) -> (total: u64)
    requires
        items@.len() <= 1000,
    ensures
        total as int == spec_sum_u16(items.model()),
{
    let mut total: u64 = 0;
    let mut i: usize = 0;
    while i < items.len()
        invariant
            items@.len() <= 1000,
            0 <= i <= items@.len(),
            total as int == spec_sum_u16(items.model().subrange(0, i as int)),
            total as int <= (i as int) * (u16::MAX as int),
        decreases items@.len() - i,
    {
        let elem = items[i];
        proof {
            let sub_next = items.model().subrange(0, i as int + 1);
            assert(sub_next.drop_last() =~= items.model().subrange(0, i as int));
            assert(sub_next.last() == elem as int);
        }
        total += elem as u64;
        i += 1;
    }
    proof {
        assert(items.model().subrange(0, items@.len() as int) =~= items.model());
    }
    total
}

} // verus!

crate::record! {
    /// Budget allocation whose exec validation loops over `items` to verify
    /// `items.len() <= 1000` and `sum(items) <= cap`, proved equivalent to
    /// `spec_sum_u16(items)` via `proof_equiv`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) struct WitnessBudgetRecord {
        /// Individual line-item amounts.
        items: Vec<u16>,
        /// Maximum permitted total across all items.
        cap: u64,
    }

    exec_rule(items, cap) {
        if items.len() > 1000 {
            Err(WitnessBudgetRecordError::TooManyItems { count: items.len() })
        } else {
            let total = sum_u16_bounded(items);
            if total > *cap {
                Err(WitnessBudgetRecordError::ExceedsCap { total, cap: *cap })
            } else {
                Ok(())
            }
        }
    }

    spec_rule(items, cap) {
        if items.len() > 1000 {
            Err(WitnessBudgetRecordError::TooManyItems { count: items.len() as usize })
        } else {
            let total = spec_sum_u16(items);
            if total > cap {
                Err(WitnessBudgetRecordError::ExceedsCap {
                    total: total as u64,
                    cap: cap as u64,
                })
            } else {
                Ok(())
            }
        }
    }

    proof_equiv(items, cap) {
        let _ = (items, cap);
    }

    verified(Clone, Eq)

    /// Error returned by [`WitnessBudgetRecord::try_new`].
    #[derive(Clone, Copy)]
    error WitnessBudgetRecordError {
        /// Too many line items.
        TooManyItems {
            /// Observed item count.
            count: usize,
        } => "too many items: {count} exceeds 1000",
        /// Item sum exceeds the configured cap.
        ExceedsCap {
            /// Computed total across items.
            total: u64,
            /// Configured maximum cap.
            cap: u64,
        } => "total {total} exceeds cap {cap}",
    }
}

// ─── Witness 3: `closed_set!` shared-prefix, singleton, and non-pub forms ───
crate::closed_set! {
    /// Multi-variant closed set with shared wire-string prefixes (`"status_*"`)
    /// proving Z3 discharges `lemma_table_wf` beyond first-character checks.
    pub(crate) enum WitnessAccountStatus {
        /// Account is active.
        Active = "status_active",
        /// Account is archived (shares `"status_a"` prefix with `Active`).
        Archived = "status_archived",
        /// Account is closed.
        Closed = "status_closed",
    }
}

crate::closed_set! {
    /// Single-variant private closed set proving 1-member edge case.
    enum WitnessSingleton {
        /// Sole valid wire token.
        Only = "only",
    }
}

// ─── Verus Proof Witnesses ───────────────────────────────────────────────────
verus! {

/// Proves `WitnessRecordRange` carrier bridges (`from_refined`, `as_inner`,
/// `into_inner`, `into_parts`, `lemma_wf`) preserve exact `lo <= hi`.
fn witness_record_range_roundtrip(lo: u32, hi: u32) -> (res: Result<
    (u32, u32),
    WitnessRecordRangeError,
>)
    ensures
        res.is_ok() <==> lo <= hi,
        match res {
            Ok((out_lo, out_hi)) => out_lo == lo && out_hi == hi && out_lo <= out_hi,
            Err(e) => e == WitnessRecordRangeError::Inverted,
        },
{
    let refined = Refined::<(u32, u32), Filter<WitnessRecordRangeError>>::try_new((lo, hi))?;
    let rec = WitnessRecordRange::from_refined(refined);
    proof {
        rec.lemma_wf();
    }
    let _inner_ref = rec.as_inner();
    let (a, b) = rec.into_inner();
    Ok((a, b))
}

/// Proves `WitnessBudgetRecord`'s split loop `exec_rule` matches `spec_sum_u16`
/// and preserves exact short-circuit error precedence.
fn witness_budget_record_check(items: Vec<u16>, cap: u64) -> (res: Result<
    WitnessBudgetRecord,
    WitnessBudgetRecordError,
>)
    ensures
        items@.len() > 1000 ==> res == Err(
            WitnessBudgetRecordError::TooManyItems { count: items@.len() as usize },
        ),
        (items@.len() <= 1000 && spec_sum_u16(items.model()) > cap as int) ==> res == Err(
            WitnessBudgetRecordError::ExceedsCap { total: spec_sum_u16(items.model()) as u64, cap },
        ),
        (items@.len() <= 1000 && spec_sum_u16(items.model()) <= cap as int) ==> res.is_ok(),
{
    WitnessBudgetRecord::try_new(items, cap)
}

/// Proves `WitnessAccountStatus::parse(v.as_str()) == Ok(v)` and `schema()`
/// denotes `spec_closed_set_parse::<WitnessAccountStatus>(chars) is Some`.
fn witness_closed_set_roundtrip_and_schema(v: WitnessAccountStatus) -> (out: (
    Result<WitnessAccountStatus, ClosedSetError<WitnessAccountStatus>>,
    Schema,
))
    ensures
        out.0 == Ok(v),
        forall|sv: SpecSchemaValue| #[trigger]
            out.1.model().denotes(sv) <==> match sv {
                SpecSchemaValue::Str(chars) => spec_closed_set_parse::<WitnessAccountStatus>(
                    chars,
                ) is Some,
                _ => false,
            },
{
    let wire = v.as_str();
    let parsed = WitnessAccountStatus::parse(wire);
    let schema = WitnessAccountStatus::schema();
    proof {
        WitnessAccountStatus::lemma_table_wf();
        WitnessAccountStatus::lemma_bijection(v);
        let vi = WitnessAccountStatus::spec_index(v);
        assert(WitnessAccountStatus::spec_members()[vi].0 == wire@);
        assert(exists|i: int|
            0 <= i < WitnessAccountStatus::spec_members().len() && (
            #[trigger] WitnessAccountStatus::spec_members()[i]).0 == wire@);
        match parsed {
            Ok(back) => {
                WitnessAccountStatus::lemma_bijection(back);
                let bi = WitnessAccountStatus::spec_index(back);
                if bi != vi {
                    if bi < vi {
                        assert(WitnessAccountStatus::spec_members()[bi].0
                            != WitnessAccountStatus::spec_members()[vi].0);
                    } else {
                        assert(WitnessAccountStatus::spec_members()[vi].0
                            != WitnessAccountStatus::spec_members()[bi].0);
                    }
                    assert(false);
                }
                assert(back == v);
            },
            Err(_) => {
                assert(false);
            },
        }
    }
    (parsed, schema)
}

/// Proves `TotalMap<WitnessAccountStatus, u32>` total lookup directly over a
/// macro-generated `closed_set!` enum with zero panics.
fn witness_closed_set_total_map(k: WitnessAccountStatus) -> (val: u32)
    ensures
        val == match k {
            WitnessAccountStatus::Active => 10u32,
            WitnessAccountStatus::Archived => 20u32,
            WitnessAccountStatus::Closed => 30u32,
        },
{
    let map = TotalMap::<WitnessAccountStatus, u32>::from_fn(
        |status: WitnessAccountStatus| -> (out: u32)
            ensures
                out == match status {
                    WitnessAccountStatus::Active => 10u32,
                    WitnessAccountStatus::Archived => 20u32,
                    WitnessAccountStatus::Closed => 30u32,
                },
            {
                match status {
                    WitnessAccountStatus::Active => 10,
                    WitnessAccountStatus::Archived => 20,
                    WitnessAccountStatus::Closed => 30,
                }
            },
    );
    *map.get(k)
}

} // verus!

#[cfg(test)]
mod tests {
    #[cfg(feature = "serde")]
    extern crate std;

    use alloc::string::ToString;
    use alloc::vec;
    use core::cmp::Ordering;
    use core::str::FromStr;

    use super::{
        WitnessAccountStatus, WitnessBudgetRecord, WitnessBudgetRecordError, WitnessRecordRange,
        WitnessRecordRangeError, WitnessSingleton, witness_budget_record_check,
        witness_closed_set_roundtrip_and_schema, witness_closed_set_total_map,
        witness_record_range_roundtrip,
    };
    use crate::algebra::Schema;
    use crate::kernel::{
        Filter, Model, Refined, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
    };
    use crate::macros::record_closed_set::__closed_set_wires_unique;
    use crate::primitive::{ClosedSet, verify_table};

    fn assert_stable<T: Model + StableModel>() {}

    #[test]
    fn const_wires_unique_covers_all_branches() {
        assert!(!__closed_set_wires_unique(&[]));
        assert!(__closed_set_wires_unique(&["only"]));
        assert!(__closed_set_wires_unique(&["a", "ab", "b", "ba"]));
        assert!(__closed_set_wires_unique(&["abc", "abd"]));
        assert!(!__closed_set_wires_unique(&["same", "same"]));
        assert!(!__closed_set_wires_unique(&["a", "b", "a"]));
    }

    #[test]
    fn record_witnesses_cover_core_and_layer3_methods() {
        assert_stable::<WitnessRecordRange>();
        assert_stable::<WitnessBudgetRecord>();

        assert_eq!(witness_record_range_roundtrip(2, 5), Ok((2, 5)));
        assert_eq!(
            witness_record_range_roundtrip(5, 2),
            Err(WitnessRecordRangeError::Inverted)
        );
        assert_eq!(
            WitnessRecordRangeError::Inverted.to_string(),
            "lo must be <= hi"
        );

        let r1 = WitnessRecordRange::try_new(1, 4).expect("1 <= 4");
        let r2 = WitnessRecordRange::try_new(2, 4).expect("2 <= 4");
        assert_eq!((*r1.lo(), *r1.hi()), (1, 4));
        assert_eq!(*r1.as_inner(), (1, 4));
        assert_eq!(r1.verified_clone(), r1);
        assert!(r1.verified_eq(&r1));
        assert!(!r1.verified_eq(&r2));
        assert_eq!(r1.verified_cmp(&r2), Ordering::Less);
        assert_eq!(r2.verified_cmp(&r1), Ordering::Greater);
        assert_eq!(r1.verified_cmp(&r1), Ordering::Equal);
        assert_eq!(r1.into_parts(), (1, 4));

        // Budget record (split exec_rule/spec_rule/proof_equiv).
        let ok_budget = witness_budget_record_check(vec![10, 20], 30).expect("sum 30 <= 30");
        assert_eq!(ok_budget.items().as_slice(), &[10, 20]);
        assert_eq!(*ok_budget.cap(), 30);
        assert_eq!(ok_budget.as_inner().1, 30);
        let cloned_budget = ok_budget.verified_clone();
        assert!(ok_budget.verified_eq(&cloned_budget));
        let other_budget = WitnessBudgetRecord::try_new(vec![1], 30).expect("1 <= 30");
        assert!(!ok_budget.verified_eq(&other_budget));
        let (items, cap) = ok_budget.into_parts();
        assert_eq!((items, cap), (vec![10, 20], 30));

        let refined_budget =
            Refined::<(alloc::vec::Vec<u16>, u64), Filter<WitnessBudgetRecordError>>::try_new((
                vec![5],
                10,
            ))
            .expect("valid refined budget");
        let rebuilt = WitnessBudgetRecord::from_refined(refined_budget);
        assert_eq!(rebuilt.into_inner(), (vec![5], 10));

        let over = witness_budget_record_check(vec![20, 15], 30).expect_err("35 > 30");
        assert_eq!(
            over,
            WitnessBudgetRecordError::ExceedsCap { total: 35, cap: 30 }
        );
        assert_eq!(over.to_string(), "total 35 exceeds cap 30");

        let too_many = witness_budget_record_check(vec![0; 1001], 100).expect_err("1001 > 1000");
        assert_eq!(
            too_many,
            WitnessBudgetRecordError::TooManyItems { count: 1001 }
        );
        assert_eq!(too_many.to_string(), "too many items: 1001 exceeds 1000");
    }

    #[test]
    fn closed_set_account_status_witness() {
        assert_stable::<WitnessAccountStatus>();
        assert_eq!(verify_table::<WitnessAccountStatus>(), Ok(()));
        assert_eq!(WitnessAccountStatus::COUNT, 3);

        let expected_schema =
            Schema::try_enumerated_strs(&["status_active", "status_archived", "status_closed"])
                .expect("non-empty");

        for (idx, &(wire, variant)) in WitnessAccountStatus::members().iter().enumerate() {
            assert_eq!(WitnessAccountStatus::member_at(idx), Some((wire, variant)));
            assert_eq!(variant.index_of(), idx);
            assert_eq!(variant.as_str(), wire);
            assert_eq!(variant.as_ref(), wire);
            assert_eq!(variant.to_string(), wire);
            assert_eq!(WitnessAccountStatus::from_str(wire), Ok(variant));
            assert_eq!(WitnessAccountStatus::try_from(wire), Ok(variant));
            assert_eq!(variant.verified_clone(), variant);
            assert!(variant.verified_eq(&variant));
            let (parsed, schema) = witness_closed_set_roundtrip_and_schema(variant);
            assert_eq!(parsed, Ok(variant));
            assert_eq!(schema, expected_schema);
        }
        assert_eq!(WitnessAccountStatus::member_at(3), None);
        let err = WitnessAccountStatus::parse("status_unknown").expect_err("unknown wire");
        assert_eq!(err.value(), "status_unknown");

        assert!(!WitnessAccountStatus::Active.verified_eq(&WitnessAccountStatus::Closed));
        assert_eq!(
            WitnessAccountStatus::Active.verified_cmp(&WitnessAccountStatus::Archived),
            Ordering::Less
        );
        assert_eq!(
            WitnessAccountStatus::Closed.verified_cmp(&WitnessAccountStatus::Active),
            Ordering::Greater
        );
        assert_eq!(
            WitnessAccountStatus::Archived.verified_cmp(&WitnessAccountStatus::Archived),
            Ordering::Equal
        );

        assert_eq!(
            witness_closed_set_total_map(WitnessAccountStatus::Active),
            10
        );
        assert_eq!(
            witness_closed_set_total_map(WitnessAccountStatus::Archived),
            20
        );
        assert_eq!(
            witness_closed_set_total_map(WitnessAccountStatus::Closed),
            30
        );
    }

    #[test]
    fn closed_set_singleton_witness() {
        assert_stable::<WitnessSingleton>();
        assert_eq!(verify_table::<WitnessSingleton>(), Ok(()));
        assert_eq!(WitnessSingleton::COUNT, 1);

        assert_eq!(
            WitnessSingleton::members(),
            &[("only", WitnessSingleton::Only)]
        );
        assert_eq!(WitnessSingleton::Only.index_of(), 0);
        assert_eq!(WitnessSingleton::Only.as_str(), "only");
        assert_eq!(WitnessSingleton::Only.as_ref(), "only");
        assert_eq!(WitnessSingleton::Only.to_string(), "only");
        assert_eq!(WitnessSingleton::parse("only"), Ok(WitnessSingleton::Only));
        assert_eq!(
            WitnessSingleton::from_str("only"),
            Ok(WitnessSingleton::Only)
        );
        assert_eq!(
            WitnessSingleton::try_from("only"),
            Ok(WitnessSingleton::Only)
        );
        let err = WitnessSingleton::parse("nope").expect_err("unknown singleton wire");
        assert_eq!(err.value(), "nope");
        assert_eq!(
            WitnessSingleton::Only.verified_clone(),
            WitnessSingleton::Only
        );
        assert!(WitnessSingleton::Only.verified_eq(&WitnessSingleton::Only));
        assert_eq!(
            WitnessSingleton::Only.verified_cmp(&WitnessSingleton::Only),
            Ordering::Equal
        );
        assert_eq!(
            WitnessSingleton::schema(),
            Schema::try_enumerated_strs(&["only"]).expect("non-empty")
        );
    }

    #[cfg(feature = "serde")]
    #[test]
    fn record_and_closed_set_witness_serde_round_trip() {
        // Record serde round-trip + rejections.
        let r = WitnessRecordRange::try_new(2, 9).expect("2 <= 9");
        let json = serde_json::to_string(&r).expect("serialize range");
        assert_eq!(json, r#"{"lo":2,"hi":9}"#);
        let back: WitnessRecordRange = serde_json::from_str(&json).expect("deserialize range");
        assert_eq!(back, r);
        let from_seq: WitnessRecordRange = serde_json::from_str("[2,9]").expect("seq range");
        assert_eq!(from_seq, r);
        let inv_err = serde_json::from_str::<WitnessRecordRange>(r#"{"lo":9,"hi":2}"#)
            .expect_err("reject inverted range");
        assert!(inv_err.to_string().contains("lo must be <= hi"));

        let b = WitnessBudgetRecord::try_new(vec![1, 2], 5).expect("valid budget");
        let b_json = serde_json::to_string(&b).expect("serialize budget");
        assert_eq!(b_json, r#"{"items":[1,2],"cap":5}"#);
        let b_back: WitnessBudgetRecord = serde_json::from_str(&b_json).expect("deser budget");
        assert_eq!(b_back, b);
        let cap_err = serde_json::from_str::<WitnessBudgetRecord>(r#"{"items":[4,5],"cap":5}"#)
            .expect_err("reject over-cap budget");
        assert!(cap_err.to_string().contains("total 9 exceeds cap 5"));

        // Closed-set serde round-trip + rejection.
        let s_json = serde_json::to_string(&WitnessAccountStatus::Archived).expect("ser status");
        assert_eq!(s_json, r#""status_archived""#);
        let s_back: WitnessAccountStatus =
            serde_json::from_str(r#""status_closed""#).expect("deser status");
        assert_eq!(s_back, WitnessAccountStatus::Closed);
        let bad_status = serde_json::from_str::<WitnessAccountStatus>(r#""bad""#)
            .expect_err("reject unknown status");
        assert!(bad_status.to_string().contains("invalid value \"bad\""));

        let one_json = serde_json::to_string(&WitnessSingleton::Only).expect("ser singleton");
        assert_eq!(one_json, r#""only""#);
        let one_back: WitnessSingleton =
            serde_json::from_str(r#""only""#).expect("deser singleton");
        assert_eq!(one_back, WitnessSingleton::Only);
    }

    #[cfg(feature = "serde")]
    #[test]
    fn deserialize_rule_owned_and_borrowed_macros_work() {
        use crate::kernel::{Rule, SpecRule};
        use core::fmt::{self, Display, Formatter};

        struct MultipleOf<const N: i64>;

        #[derive(Debug, PartialEq, Eq)]
        struct NotMultiple;

        impl Model for NotMultiple {
            type M = Self;
        }

        impl StableModel for NotMultiple {}

        impl Display for NotMultiple {
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                f.write_str("not a multiple")
            }
        }

        impl<const N: i64> SpecRule<i64> for MultipleOf<N> {
            type Error = NotMultiple;
        }

        impl<const N: i64> Rule<i64> for MultipleOf<N> {
            fn refine(raw: i64) -> Result<i64, Self::Error> {
                if raw.checked_rem(N) == Some(0) {
                    Ok(raw)
                } else {
                    Err(NotMultiple)
                }
            }
        }

        crate::deserialize_rule! {
            impl[const N: i64] DeserializeRule<i64> for MultipleOf<N>
        }

        struct StartsWithAt;

        #[derive(Debug, PartialEq, Eq)]
        struct MissingAt;

        impl Model for MissingAt {
            type M = Self;
        }

        impl StableModel for MissingAt {}

        impl Display for MissingAt {
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                f.write_str("must start with '@'")
            }
        }

        impl SpecRule<&str> for StartsWithAt {
            type Error = MissingAt;
        }

        impl Rule<&str> for StartsWithAt {
            fn refine(raw: &str) -> Result<&str, Self::Error> {
                if raw.starts_with('@') {
                    Ok(raw)
                } else {
                    Err(MissingAt)
                }
            }
        }

        crate::deserialize_rule! {
            impl[] DeserializeRule<&'de str> for StartsWithAt
        }

        let mult: Refined<i64, MultipleOf<3>> = serde_json::from_str("9").expect("9 % 3 == 0");
        assert_eq!(*mult.as_inner(), 9);
        let mult_err =
            serde_json::from_str::<Refined<i64, MultipleOf<3>>>("10").expect_err("10 % 3 != 0");
        assert!(mult_err.to_string().contains("not a multiple"));

        let handle: Refined<&str, StartsWithAt> =
            serde_json::from_str(r#""@alice""#).expect("valid handle");
        assert_eq!(*handle.as_inner(), "@alice");
        let bad_handle =
            serde_json::from_str::<Refined<&str, StartsWithAt>>(r#""alice""#).expect_err("no @");
        assert!(bad_handle.to_string().contains("must start with '@'"));
    }

    #[cfg(feature = "serde")]
    #[test]
    fn serialize_flat_macro_works() {
        struct FlatToken {
            fields: (u64, Option<&'static str>),
        }

        crate::serialize_flat! {
            impl Serialize for FlatToken as |token| {
                "created_at" => token.fields.0,
                "refresh_token" => token.fields.1,
            }
        }

        struct FailAfterWrites {
            remaining: usize,
        }

        impl std::io::Write for FailAfterWrites {
            fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                if let Some(next) = self.remaining.checked_sub(1) {
                    self.remaining = next;
                    Ok(buf.len())
                } else {
                    Err(std::io::Error::other("write fail"))
                }
            }

            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }

        let token = FlatToken {
            fields: (1_700_000_000, None),
        };
        serde_test::assert_ser_tokens(
            &token,
            &[
                serde_test::Token::Struct {
                    name: "FlatToken",
                    len: 2,
                },
                serde_test::Token::Str("created_at"),
                serde_test::Token::U64(1_700_000_000),
                serde_test::Token::Str("refresh_token"),
                serde_test::Token::None,
                serde_test::Token::StructEnd,
            ],
        );

        let mut errs = 0_usize;
        let mut oks = 0_usize;
        for limit in 0..30_usize {
            let mut w = FailAfterWrites { remaining: limit };
            match serde_json::to_writer(&mut w, &token) {
                Ok(()) => {
                    oks = oks.checked_add(1).expect("bounded");
                    std::io::Write::flush(&mut w).expect("flush");
                }
                Err(err) => {
                    assert!(err.to_string().contains("write fail"));
                    errs = errs.checked_add(1).expect("bounded");
                }
            }
        }
        assert!(errs > 0);
        assert!(oks > 0);
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn emitted_record_and_closed_set_proptest_strategies_generate_valid_witnesses() {
        use proptest::arbitrary::any;
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        let mut runner = TestRunner::default();

        let range = any::<WitnessRecordRange>()
            .new_tree(&mut runner)
            .expect("WitnessRecordRange arbitrary")
            .current();
        assert!(range.lo() <= range.hi());

        let budget = any::<WitnessBudgetRecord>()
            .new_tree(&mut runner)
            .expect("WitnessBudgetRecord arbitrary")
            .current();
        assert!(budget.items().len() <= 1000);
        let sum: u64 = budget.items().iter().map(|&v| u64::from(v)).sum();
        assert!(sum <= *budget.cap());

        let status = any::<WitnessAccountStatus>()
            .new_tree(&mut runner)
            .expect("WitnessAccountStatus arbitrary")
            .current();
        assert_eq!(WitnessAccountStatus::parse(status.as_str()), Ok(status));

        let single = any::<WitnessSingleton>()
            .new_tree(&mut runner)
            .expect("WitnessSingleton arbitrary")
            .current();
        assert_eq!(single, WitnessSingleton::Only);
    }
}
