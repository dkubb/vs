//! Layer 3 dual-target declarative macros: [`record!`], [`closed_set!`],
//! `deserialize_rule!`, and `serialize_flat!` (`ARC-L3-02`, `ARC-MIG-01`,
//! `VS-CORE-06`, `VS-VERUS-03`, `VS-VERUS-04`, `VS-PRIM-06`, `VS-API-03`).
//!
//! - [`record!`] extends Layer 1 [`crate::record_core!`] (`Check` +
//!   `Filter<Error>` + `Model` + `StableModel`, pure single-source `rule(...)`
//!   and split `exec_rule(...)` / `spec_rule(...)` / `proof_equiv(...)`, plus
//!   optional `verified(Clone, Eq, Ord)`) with `from_refined` / `as_inner` /
//!   `into_inner` carrier bridges and feature-selected `serde` (flat
//!   struct/map/seq codec rejecting unknown, duplicate, and missing fields)
//!   and `proptest` dispatch via [`crate::__vs_emit_serde!`] and
//!   [`crate::__vs_emit_proptest!`].
//! - [`closed_set!`] generates a closed unit-variant enum, `Model` /
//!   `StableModel` / `VerifiedClone` / `VerifiedEq` / `VerifiedOrd`,
//!   [`crate::primitive::ClosedSet`] with Z3-discharged `lemma_table_wf` and
//!   `lemma_bijection` (zero `assume`/`admit`/`external_body`), declaration-time
//!   `const _: () = assert!(...)` duplicate-wire rejection (without any `Gate`
//!   axiom), verified `parse` and `schema()` returning Layer 2
//!   [`crate::algebra::Schema`], `FromStr`, `TryFrom<&str>`, `Display`,
//!   `AsRef<str>`, and feature-selected `serde` / `proptest` dispatch.
//! - `deserialize_rule!` (under `feature = "serde"`) stamps default
//!   `parse_then_refine` `DeserializeRule` impls for custom rules without
//!   requiring `T: 'static` (`VS-CORE-04`).
//! - `serialize_flat!` (under `feature = "serde"`) is preserved verbatim for
//!   hand-written wrapper types needing flat `serde::Serialize` delegation
//!   (`ARC-MIG-01`).

#[cfg(verus_only)]
use crate::algebra::schema::spec_str_slice_model;
#[cfg(verus_only)]
use crate::algebra::{SpecSchema, SpecSchemaValue, spec_closed_set_parse, spec_labels_contains};
#[cfg(verus_only)]
use crate::primitive::ClosedSet;
#[cfg(verus_only)]
use vstd::prelude::*;

/// Compile-time byte equality between two `&str` values using structural slice
/// decomposition (zero indexing, zero arithmetic, zero `unsafe`).
const fn const_bytes_eq(mut a: &[u8], mut b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    while let (Some((ah, at)), Some((bh, bt))) = (a.split_first(), b.split_first()) {
        if *ah != *bh {
            return false;
        }
        a = at;
        b = bt;
    }
    true
}

/// Compile-time uniqueness check over a closed-set wire-string table
/// (`ARC-L3-02`, `VS-PRIM-06`).
///
/// Called from `closed_set!`'s declaration-time `const _: () = assert!(...)`
/// check in ordinary Rust builds (without any `Gate` axiom), while Verus
/// independently discharges `ClosedSet::lemma_table_wf` via Z3.
#[doc(hidden)]
#[must_use]
pub const fn __closed_set_wires_unique(mut wires: &[&str]) -> bool {
    if wires.is_empty() {
        return false;
    }
    while let Some((first, rest)) = wires.split_first() {
        let mut cursor = rest;
        while let Some((other, tail)) = cursor.split_first() {
            if const_bytes_eq(first.as_bytes(), other.as_bytes()) {
                return false;
            }
            cursor = tail;
        }
        wires = rest;
    }
    true
}

#[cfg(verus_only)]
verus! {

/// Proves that an enumerated [`crate::algebra::Schema`] built from `E`'s exact
/// wire-string slice denotes `spec_closed_set_parse::<E>(chars) is Some`.
#[doc(hidden)]
pub proof fn lemma_closed_set_schema_exact<E: ClosedSet>(labels: Seq<&str>, schema: SpecSchema)
    requires
        labels.len() == E::spec_members().len(),
        forall|i: int| 0 <= i < labels.len() ==> (#[trigger] labels[i])@ == E::spec_members()[i].0,
        forall|v: SpecSchemaValue| #[trigger]
            schema.denotes(v) <==> match v {
                SpecSchemaValue::Str(chars) => spec_labels_contains(
                    spec_str_slice_model(labels),
                    chars,
                ),
                _ => false,
            },
    ensures
        forall|v: SpecSchemaValue| #[trigger]
            schema.denotes(v) <==> match v {
                SpecSchemaValue::Str(chars) => spec_closed_set_parse::<E>(chars) is Some,
                _ => false,
            },
{
    assert forall|v: SpecSchemaValue| #[trigger]
        schema.denotes(v) <==> match v {
            SpecSchemaValue::Str(chars) => spec_closed_set_parse::<E>(chars) is Some,
            _ => false,
        } by {
        match v {
            SpecSchemaValue::Str(chars) => {
                let slice_m = spec_str_slice_model(labels);
                if spec_labels_contains(slice_m, chars) {
                    let i = choose|i: int|
                        0 <= i < slice_m.len() && (#[trigger] slice_m[i]) == chars;
                    assert(0 <= i < labels.len());
                    assert(labels[i]@ == E::spec_members()[i].0);
                    assert(E::spec_members()[i].0 == chars);
                }
                if spec_closed_set_parse::<E>(chars) is Some {
                    let i = choose|i: int|
                        0 <= i < E::spec_members().len() && (#[trigger] E::spec_members()[i]).0
                            == chars;
                    assert(0 <= i < slice_m.len());
                    assert(slice_m[i] == labels[i]@);
                    assert(slice_m[i] == chars);
                }
            },
            _ => {},
        }
    };
}

} // verus!

/// Define a dual-target verified record carrier enforcing a cross-field
/// invariant (`ARC-L3-02`, `VS-API-03`, `VS-VERUS-03`, `VS-CORE-06`).
///
/// Extends Layer 1 [`crate::record_core!`] (`Check` + `Filter<Error>` +
/// `Model` + `StableModel`, pure single-source `rule(...)` and split
/// `exec_rule(...)` / `spec_rule(...)` / `proof_equiv(...)`, plus optional
/// `verified(Clone, Eq, Ord)`) with:
///
/// - carrier bridge methods (`from_refined`, `as_inner`, `into_inner`) in
///   addition to `try_new`, `into_parts`, and per-field `const fn` getters;
/// - feature-selected flat `serde` `Serialize` / `Deserialize` object and
///   sequence codecs (rejecting unknown, duplicate, and missing fields) via
///   [`crate::__vs_emit_serde!`];
/// - feature-selected `proptest` dispatch via [`crate::__vs_emit_proptest!`].
///
/// Supports 2 to 8 named fields and all Rust visibilities (`pub`, `pub(...)`,
/// and private).
///
/// # Examples
///
/// Pure single-source form:
///
/// ```
/// use vs_core::record;
///
/// record! {
///     /// Inclusive integer range where `lo <= hi`.
///     #[derive(Debug, Clone, Copy, PartialEq, Eq)]
///     pub struct IntRange {
///         /// Lower bound (inclusive).
///         lo: usize,
///         /// Upper bound (inclusive).
///         hi: usize,
///     }
///
///     rule(lo, hi) {
///         if *lo <= *hi {
///             Ok(())
///         } else {
///             Err(IntRangeError::Inverted)
///         }
///     }
///
///     verified(Clone, Eq, Ord)
///
///     /// Error returned by [`IntRange::try_new`].
///     #[derive(Clone, Copy)]
///     error IntRangeError {
///         /// Lower bound exceeds upper bound.
///         Inverted => "lo must be <= hi",
///     }
/// }
///
/// let range = IntRange::try_new(2, 8).unwrap();
/// assert_eq!((*range.lo(), *range.hi()), (2, 8));
/// assert_eq!(*range.as_inner(), (2, 8));
/// assert_eq!(range.into_inner(), (2, 8));
/// assert_eq!(IntRange::try_new(9, 2), Err(IntRangeError::Inverted));
/// ```
///
/// Split `exec_rule` / `spec_rule` / `proof_equiv` escape hatch:
///
/// ```
/// use vs_core::record;
///
/// record! {
///     /// Bounded budget where `spent <= limit`.
///     #[derive(Debug, Clone, Copy, PartialEq, Eq)]
///     pub struct Budget {
///         /// Amount spent so far.
///         spent: u32,
///         /// Maximum allowed budget.
///         limit: u32,
///     }
///
///     exec_rule(spent, limit) {
///         if *spent <= *limit {
///             Ok(())
///         } else {
///             Err(BudgetError::OverBudget {
///                 spent: *spent,
///                 limit: *limit,
///             })
///         }
///     }
///
///     spec_rule(spent, limit) {
///         if spent <= limit {
///             Ok(())
///         } else {
///             Err(BudgetError::OverBudget {
///                 spent: spent as u32,
///                 limit: limit as u32,
///             })
///         }
///     }
///
///     proof_equiv(spent, limit) {
///         let _ = (spent, limit);
///     }
///
///     /// Error returned by [`Budget::try_new`].
///     error BudgetError {
///         /// Spent exceeds limit.
///         OverBudget {
///             /// Observed spent amount.
///             spent: u32,
///             /// Configured maximum limit.
///             limit: u32,
///         } => "spent {spent} exceeds limit {limit}",
///     }
/// }
///
/// let b = Budget::try_new(10, 25).unwrap();
/// assert_eq!(b.into_parts(), (10, 25));
/// let err = Budget::try_new(30, 25).unwrap_err();
/// assert_eq!(err.to_string(), "spent 30 exceeds limit 25");
/// ```
///
/// The carrier is sealed outside its declaring module:
///
/// ```compile_fail
/// mod inner {
///     vs_core::record! {
///         /// Ordered pair.
///         #[derive(Debug)]
///         pub struct Pair {
///             /// Left value.
///             a: u32,
///             /// Right value.
///             b: u32,
///         }
///
///         rule(a, b) {
///             if *a <= *b { Ok(()) } else { Err(PairError::Inverted) }
///         }
///
///         /// Error.
///         error PairError {
///             /// Inverted endpoints.
///             Inverted => "a must be <= b",
///         }
///     }
/// }
///
/// let _bypass = inner::Pair(todo!());
/// ```
///
/// Unrecognized internal `@dispatch_l3` invocations fail closed instead of
/// silently expanding to empty:
///
/// ```compile_fail
/// vs_core::record! { @dispatch_l3 unrecognized_tokens }
/// ```
#[macro_export]
macro_rules! record {
    // ─── Public entry: private / pub(...) / pub ───────────────────────────────
    (
        $(#[$attr:meta])*
        struct $name:ident {
            $($(#[$fattr:meta])* $field:ident : $fty:ty),+ $(,)?
        }
        $($rest:tt)+
    ) => {
        $crate::record_core! {
            $(#[$attr])*
            struct $name {
                $($(#[$fattr])* $field: $fty),+
            }
            $($rest)+
        }
        $crate::record! {
            @parse_l3
            vis = [],
            name = [$name],
            fields = [$(($field: $fty)),+],
            $($rest)+
        }
    };

    (
        $(#[$attr:meta])*
        pub($($vpath:tt)*) struct $name:ident {
            $($(#[$fattr:meta])* $field:ident : $fty:ty),+ $(,)?
        }
        $($rest:tt)+
    ) => {
        $crate::record_core! {
            $(#[$attr])*
            pub($($vpath)*) struct $name {
                $($(#[$fattr])* $field: $fty),+
            }
            $($rest)+
        }
        $crate::record! {
            @parse_l3
            vis = [pub($($vpath)*)],
            name = [$name],
            fields = [$(($field: $fty)),+],
            $($rest)+
        }
    };

    (
        $(#[$attr:meta])*
        pub struct $name:ident {
            $($(#[$fattr:meta])* $field:ident : $fty:ty),+ $(,)?
        }
        $($rest:tt)+
    ) => {
        $crate::record_core! {
            $(#[$attr])*
            pub struct $name {
                $($(#[$fattr])* $field: $fty),+
            }
            $($rest)+
        }
        $crate::record! {
            @parse_l3
            vis = [pub],
            name = [$name],
            fields = [$(($field: $fty)),+],
            $($rest)+
        }
    };

    // ─── Extract error ident across pure and split predicate forms ────────────
    (
        @parse_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [$($fields:tt)+],
        rule($($rfield:ident),+ $(,)?) $rule:block
        $(verified($($vtrait:ident),+ $(,)?))?
        $(#[$eattr:meta])*
        error $error:ident {
            $($ebody:tt)+
        }
    ) => {
        $crate::record! {
            @dispatch_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [$($fields)+],
            error = [$error],
        }
    };

    (
        @parse_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [$($fields:tt)+],
        exec_rule($($efield:ident),+ $(,)?) $exec_rule:block
        spec_rule($($sfield:ident),+ $(,)?) $spec_rule:block
        $(proof_equiv($($pfield:ident),+ $(,)?) $proof_equiv:block)?
        $(verified($($vtrait:ident),+ $(,)?))?
        $(#[$eattr:meta])*
        error $error:ident {
            $($ebody:tt)+
        }
    ) => {
        $crate::record! {
            @dispatch_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [$($fields)+],
            error = [$error],
        }
    };

    // ─── Arity dispatch (2..=8) for field variants & indices ──────────────────
    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [($f0:ident: $t0:ty), ($f1:ident: $t1:ty)],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [($f0: $t0, Field0, 0), ($f1: $t1, Field1, 1)],
            error = [$error],
        }
    };

    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [($f0:ident: $t0:ty), ($f1:ident: $t1:ty), ($f2:ident: $t2:ty)],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [
                ($f0: $t0, Field0, 0),
                ($f1: $t1, Field1, 1),
                ($f2: $t2, Field2, 2)
            ],
            error = [$error],
        }
    };

    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [
            ($f0:ident: $t0:ty),
            ($f1:ident: $t1:ty),
            ($f2:ident: $t2:ty),
            ($f3:ident: $t3:ty)
        ],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [
                ($f0: $t0, Field0, 0),
                ($f1: $t1, Field1, 1),
                ($f2: $t2, Field2, 2),
                ($f3: $t3, Field3, 3)
            ],
            error = [$error],
        }
    };

    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [
            ($f0:ident: $t0:ty),
            ($f1:ident: $t1:ty),
            ($f2:ident: $t2:ty),
            ($f3:ident: $t3:ty),
            ($f4:ident: $t4:ty)
        ],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [
                ($f0: $t0, Field0, 0),
                ($f1: $t1, Field1, 1),
                ($f2: $t2, Field2, 2),
                ($f3: $t3, Field3, 3),
                ($f4: $t4, Field4, 4)
            ],
            error = [$error],
        }
    };

    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [
            ($f0:ident: $t0:ty),
            ($f1:ident: $t1:ty),
            ($f2:ident: $t2:ty),
            ($f3:ident: $t3:ty),
            ($f4:ident: $t4:ty),
            ($f5:ident: $t5:ty)
        ],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [
                ($f0: $t0, Field0, 0),
                ($f1: $t1, Field1, 1),
                ($f2: $t2, Field2, 2),
                ($f3: $t3, Field3, 3),
                ($f4: $t4, Field4, 4),
                ($f5: $t5, Field5, 5)
            ],
            error = [$error],
        }
    };

    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [
            ($f0:ident: $t0:ty),
            ($f1:ident: $t1:ty),
            ($f2:ident: $t2:ty),
            ($f3:ident: $t3:ty),
            ($f4:ident: $t4:ty),
            ($f5:ident: $t5:ty),
            ($f6:ident: $t6:ty)
        ],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [
                ($f0: $t0, Field0, 0),
                ($f1: $t1, Field1, 1),
                ($f2: $t2, Field2, 2),
                ($f3: $t3, Field3, 3),
                ($f4: $t4, Field4, 4),
                ($f5: $t5, Field5, 5),
                ($f6: $t6, Field6, 6)
            ],
            error = [$error],
        }
    };

    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [
            ($f0:ident: $t0:ty),
            ($f1:ident: $t1:ty),
            ($f2:ident: $t2:ty),
            ($f3:ident: $t3:ty),
            ($f4:ident: $t4:ty),
            ($f5:ident: $t5:ty),
            ($f6:ident: $t6:ty),
            ($f7:ident: $t7:ty)
        ],
        error = [$error:ident],
    ) => {
        $crate::record! {
            @emit_l3
            vis = [$($vis)*],
            name = [$name],
            fields = [
                ($f0: $t0, Field0, 0),
                ($f1: $t1, Field1, 1),
                ($f2: $t2, Field2, 2),
                ($f3: $t3, Field3, 3),
                ($f4: $t4, Field4, 4),
                ($f5: $t5, Field5, 5),
                ($f6: $t6, Field6, 6),
                ($f7: $t7, Field7, 7)
            ],
            error = [$error],
        }
    };

    // Fail closed on unsupported arities or unrecognized `@dispatch_l3` tokens
    // so Layer-3 bridge emission can never silently drop on drift or misuse.
    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [($f0:ident: $t0:ty)],
        error = [$error:ident],
    ) => {
        ::core::compile_error!("record!: requires between 2 and 8 fields (1 field given)");
    };
    (
        @dispatch_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [
            ($f0:ident: $t0:ty),
            ($f1:ident: $t1:ty),
            ($f2:ident: $t2:ty),
            ($f3:ident: $t3:ty),
            ($f4:ident: $t4:ty),
            ($f5:ident: $t5:ty),
            ($f6:ident: $t6:ty),
            ($f7:ident: $t7:ty),
            ($f8:ident: $t8:ty)
            $(, ($fextra:ident: $textra:ty))*
        ],
        error = [$error:ident],
    ) => {
        ::core::compile_error!("record!: supports at most 8 fields");
    };
    (@dispatch_l3 $($rest:tt)*) => {
        ::core::compile_error!("record!: unrecognized `@dispatch_l3` invocation");
    };

    // ─── Emit Layer 3 carrier bridges + feature-selected serde / proptest ────
    (
        @emit_l3
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [$(($field:ident: $fty:ty, $field_variant:ident, $idx:tt)),+],
        error = [$error:ident],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Wrap an already verified `Refined` record tuple without
                /// re-running the cross-field check (`ARC-L3-02`).
                #[inline]
                #[must_use]
                $($vis)* const fn from_refined(
                    refined: $crate::kernel::Refined<($($fty,)+), $crate::kernel::Filter<$error>>,
                ) -> (out: Self)
                    ensures
                        $crate::kernel::Model::model(&out)
                            == $crate::kernel::Model::model(&refined),
                        Self::spec_admits($crate::kernel::Model::model(&out)),
                {
                    proof {
                        refined.lemma_carried();
                    }
                    Self(refined)
                }

                /// Const-compatible shared borrow of the underlying field tuple.
                #[inline]
                #[must_use]
                $($vis)* const fn as_inner(&self) -> (ret: &($($fty,)+))
                    ensures
                        $crate::kernel::Model::model(ret)
                            == $crate::kernel::Model::model(self),
                        Self::spec_admits($crate::kernel::Model::model(ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    self.0.as_inner()
                }

                /// Consume the record and return its raw field tuple.
                ///
                /// Alias for `into_parts` matching `refinement!`'s carrier
                /// projection API; in Verus the postcondition retains
                /// `Self::spec_admits(ret.model())`.
                #[inline]
                #[must_use]
                $($vis)* fn into_inner(self) -> (ret: ($($fty,)+))
                    ensures
                        $crate::kernel::Model::model(&ret)
                            == $crate::kernel::Model::model(&self),
                        Self::spec_admits($crate::kernel::Model::model(&ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    self.0.into_inner()
                }
            }
        }

        $crate::__vs_emit_serde!(
            record_fields
            $name,
            [$(($field, $idx)),+],
            [$($fty),+],
            [$($field_variant),+]
        );
        $crate::__vs_emit_proptest!(
            record $name,
            ($($fty,)+),
            $crate::kernel::Filter<$error>
        );
    };
}

/// Define a dual-target closed-set enum from a single authoritative
/// variant-to-wire declaration list (`ARC-L3-02`, `VS-PRIM-06`, `VS-API-03`,
/// `VS-VERUS-04`).
///
/// Generates:
///
/// - the unit-variant enum with
///   `#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]`;
/// - `Model`, `StableModel`, `VerifiedClone`, `VerifiedEq`, and `VerifiedOrd`
///   (total order matching declaration order);
/// - [`crate::primitive::ClosedSet`] (`members`, `member_at`, O(1) `index_of`
///   and `as_str`, plus Z3-discharged `lemma_table_wf` and `lemma_bijection`
///   with zero `assume`/`admit`/`external_body`);
/// - declaration-time `const _: () = assert!(...)` duplicate-wire validation
///   for ordinary Rust builds (without any `Gate` axiom);
/// - inherent `COUNT`, verified `parse(&str) -> Result<Self, ClosedSetError<Self>>`,
///   and verified `schema() -> Schema` returning Layer 2 `Schema::Enumerated`;
/// - `FromStr`, `TryFrom<&str>`, `Display`, and `AsRef<str>`;
/// - feature-selected `serde` and `proptest` impls via
///   [`crate::__vs_emit_serde!`] and [`crate::__vs_emit_proptest!`].
///
/// # Examples
///
/// ```
/// use vs_core::{ClosedSet, Schema, closed_set};
///
/// closed_set! {
///     /// Account activity status.
///     pub enum ActivityStatus {
///         /// The account is in active use.
///         Active = "active",
///         /// The account is dormant.
///         Inactive = "inactive",
///     }
/// }
///
/// assert_eq!(ActivityStatus::COUNT, 2);
/// let status: ActivityStatus = "active".parse().unwrap();
/// assert_eq!(status, ActivityStatus::Active);
/// assert_eq!(status.as_str(), "active");
/// assert_eq!(status.as_ref(), "active");
/// assert_eq!(status.to_string(), "active");
/// assert_eq!(ActivityStatus::try_from("inactive").unwrap(), ActivityStatus::Inactive);
/// assert_eq!(
///     ActivityStatus::schema(),
///     Schema::try_enumerated_strs(&["active", "inactive"]).unwrap(),
/// );
///
/// let err = ActivityStatus::parse("actve").unwrap_err();
/// assert_eq!(err.value(), "actve");
/// assert_eq!(
///     err.to_string(),
///     r#"invalid value "actve": expected one of "active", "inactive""#,
/// );
/// ```
///
/// Duplicate wire strings fail at compile time at declaration:
///
/// ```compile_fail
/// vs_core::closed_set! {
///     /// Duplicate wire string is rejected.
///     pub enum DupWire {
///         /// First variant.
///         A = "same",
///         /// Second variant sharing `"same"`.
///         B = "same",
///     }
/// }
/// ```
///
/// Duplicate variant names fail at compile time:
///
/// ```compile_fail
/// vs_core::closed_set! {
///     /// Duplicate variant is rejected.
///     pub enum DupVariant {
///         /// First declaration.
///         A = "first",
///         /// Duplicate declaration.
///         A = "second",
///     }
/// }
/// ```
///
/// Empty closed sets are rejected at compile time:
///
/// ```compile_fail
/// vs_core::closed_set! {
///     /// Empty closed set is rejected.
///     pub enum Empty {}
/// }
/// ```
#[macro_export]
macro_rules! closed_set {
    // ─── Public entry: private / pub(...) / pub ───────────────────────────────
    (
        $(#[$attr:meta])*
        enum $name:ident {
            $(
                $(#[$vattr:meta])*
                $variant:ident = $wire:literal
            ),+ $(,)?
        }
    ) => {
        $crate::closed_set! {
            @assign_indices
            attrs = [$(#[$attr])*],
            vis = [],
            trait_vis = [closed],
            name = [$name],
            idx = 0,
            acc = [],
            rest = [$(($(#[$vattr])* $variant = $wire)),+],
        }
    };

    (
        $(#[$attr:meta])*
        pub($($vpath:tt)*) enum $name:ident {
            $(
                $(#[$vattr:meta])*
                $variant:ident = $wire:literal
            ),+ $(,)?
        }
    ) => {
        $crate::closed_set! {
            @assign_indices
            attrs = [$(#[$attr])*],
            vis = [pub($($vpath)*)],
            trait_vis = [closed],
            name = [$name],
            idx = 0,
            acc = [],
            rest = [$(($(#[$vattr])* $variant = $wire)),+],
        }
    };

    (
        $(#[$attr:meta])*
        pub enum $name:ident {
            $(
                $(#[$vattr:meta])*
                $variant:ident = $wire:literal
            ),+ $(,)?
        }
    ) => {
        $crate::closed_set! {
            @assign_indices
            attrs = [$(#[$attr])*],
            vis = [pub],
            trait_vis = [open],
            name = [$name],
            idx = 0,
            acc = [],
            rest = [$(($(#[$vattr])* $variant = $wire)),+],
        }
    };

    // ─── Internal: assign dense literal indices 0, 1, 2, ... ─────────────────
    (
        @assign_indices
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        idx = $count:expr,
        acc = [$($acc:tt)*],
        rest = [],
    ) => {
        $crate::closed_set! {
            @emit
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            count = [$count],
            items = [$($acc)*],
        }
    };

    (
        @assign_indices
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        idx = $idx:tt,
        acc = [$($acc:tt)*],
        rest = [($(#[$vattr:meta])* $variant:ident = $wire:literal) $(, $($rest:tt)+)?],
    ) => {
        $crate::closed_set! {
            @inc_and_continue
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            cur = $idx,
            acc = [$($acc)* ($(#[$vattr])* $variant = $wire, $idx),],
            rest = [$($($rest)+)?],
        }
    };

    // Macro-level CPS continuation that evaluates the literal successor for 0..=31
    // and falls back to `const` expression addition for >32 variants.
    (
        @inc_and_continue
        attrs = $attrs:tt,
        vis = $vis:tt,
        trait_vis = $trait_vis:tt,
        name = $name:tt,
        cur = 0,
        acc = $acc:tt,
        rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 1, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 1, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 2, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 2, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 3, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 3, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 4, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 4, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 5, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 5, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 6, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 6, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 7, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 7, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 8, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 8, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 9, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 9, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 10, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 10, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 11, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 11, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 12, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 12, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 13, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 13, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 14, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 14, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 15, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 15, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 16, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 16, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 17, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 17, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 18, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 18, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 19, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 19, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 20, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 20, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 21, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 21, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 22, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 22, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 23, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 23, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 24, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 24, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 25, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 25, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 26, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 26, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 27, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 27, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 28, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 28, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 29, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 29, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 30, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 30, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 31, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = 31, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = 32, acc = $acc, rest = $rest, } };
    (
        @inc_and_continue attrs = $attrs:tt, vis = $vis:tt, trait_vis = $trait_vis:tt, name = $name:tt, cur = $cur:tt, acc = $acc:tt, rest = $rest:tt,
    ) => { $crate::closed_set! { @assign_indices attrs = $attrs, vis = $vis, trait_vis = $trait_vis, name = $name, idx = ($cur + 1), acc = $acc, rest = $rest, } };

    // ─── Emit all dual-target closed-set items ────────────────────────────────
    (
        @emit
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        count = [$count:expr],
        items = [$(($(#[$vattr:meta])* $variant:ident = $wire:literal, $idx:tt),)+],
    ) => {
        // Declaration-time well-formedness check for ordinary Rust builds
        // (non-empty and pairwise unique wire strings, without any `Gate` axiom).
        const _: () = ::core::assert!(
            $crate::macros::record_closed_set::__closed_set_wires_unique(&[$($wire),+]),
            "closed_set!: duplicate wire string",
        );

        $crate::__vstd::prelude::verus! {
            $(#[$attr])*
            #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
            $($vis)* enum $name {
                $(
                    $(#[$vattr])*
                    $variant
                ),+
            }

            impl $crate::kernel::Model for $name {
                type M = Self;

                open spec fn model(&self) -> Self {
                    *self
                }
            }

            impl $crate::kernel::StableModel for $name {}

            impl $crate::kernel::VerifiedClone for $name {
                #[inline]
                fn verified_clone(&self) -> (out: Self) {
                    *self
                }
            }

            impl $crate::kernel::VerifiedEq for $name {
                #[inline]
                fn verified_eq(&self, other: &Self) -> (eq: bool) {
                    proof {
                        $crate::primitive::closed_set_core::lemma_closed_set_index_injective(*self, *other);
                    }
                    <Self as $crate::primitive::ClosedSet>::index_of(*self)
                        == <Self as $crate::primitive::ClosedSet>::index_of(*other)
                }
            }

            impl $crate::kernel::VerifiedOrd for $name {
                $trait_vis spec fn spec_lt(a: Self, b: Self) -> bool {
                    $crate::__vstd::prelude::SpecOrd::spec_lt(
                        <Self as $crate::primitive::ClosedSet>::spec_index(a),
                        <Self as $crate::primitive::ClosedSet>::spec_index(b),
                    )
                }

                proof fn lemma_ord_irreflexive(_a: Self) {}

                proof fn lemma_ord_transitive(_a: Self, _b: Self, _c: Self) {}

                proof fn lemma_ord_total(a: Self, b: Self) {
                    $crate::primitive::closed_set_core::lemma_closed_set_index_injective(a, b);
                }

                #[inline]
                fn verified_cmp(&self, other: &Self) -> (ord: ::core::cmp::Ordering) {
                    let a = <Self as $crate::primitive::ClosedSet>::index_of(*self);
                    let b = <Self as $crate::primitive::ClosedSet>::index_of(*other);
                    proof {
                        $crate::primitive::closed_set_core::lemma_closed_set_index_injective(*self, *other);
                    }
                    if a < b {
                        ::core::cmp::Ordering::Less
                    } else if a > b {
                        ::core::cmp::Ordering::Greater
                    } else {
                        ::core::cmp::Ordering::Equal
                    }
                }
            }

            impl $crate::primitive::ClosedSet for $name {
                $trait_vis spec fn spec_members() -> $crate::__vstd::seq::Seq<($crate::__vstd::seq::Seq<char>, Self)> {
                    $crate::__vstd::seq![
                        $(
                            (<str as $crate::__vstd::view::View>::view($wire), Self::$variant)
                        ),+
                    ]
                }

                $trait_vis spec fn spec_index(self) -> $crate::__vstd::prelude::int {
                    match self {
                        $(Self::$variant => $idx as $crate::__vstd::prelude::int,)+
                    }
                }

                #[inline]
                fn members() -> (table: &'static [(&'static str, Self)]) {
                    #[allow(
                        clippy::allow_attributes,
                        clippy::redundant_static_lifetimes,
                        reason = "Verus lowers `const` items into functions requiring explicit `'static` lifetimes"
                    )]
                    const MEMBERS: [(&'static str, $name); $count] = [
                        $(($wire, $name::$variant)),+
                    ];
                    &MEMBERS
                }

                proof fn lemma_table_wf() {
                    broadcast use $crate::__vstd::string::axiom_new_strlit_view_id;
                }

                proof fn lemma_bijection(_v: Self) {}

                #[inline]
                #[allow(
                    clippy::allow_attributes,
                    clippy::arithmetic_side_effects,
                    reason = "const index literals (>64 fallback) are statically bounded by variant count"
                )]
                fn index_of(self) -> (idx: usize) {
                    match self {
                        $(Self::$variant => $idx,)+
                    }
                }

                #[inline]
                fn as_str(self) -> (s: &'static str) {
                    Self::as_str(self)
                }
            }

            impl $name {
                /// Number of declared members in this closed set.
                $($vis)* const COUNT: usize = $count;

                /// Canonical wire string for this member (`ARC-L3-02`, `VS-PRIM-06`).
                #[inline]
                #[must_use]
                #[allow(
                    clippy::allow_attributes,
                    clippy::same_name_method,
                    reason = "inherent const as_str mirrors ClosedSet::as_str so callers do not need the trait in scope"
                )]
                $($vis)* const fn as_str(self) -> (s: &'static str)
                    ensures
                        <str as $crate::__vstd::view::View>::view(s)
                            == <Self as $crate::primitive::ClosedSet>::spec_members()[
                                <Self as $crate::primitive::ClosedSet>::spec_index(self)
                            ].0,
                {
                    match self {
                        $(Self::$variant => $wire,)+
                    }
                }

                /// Parse a wire string against the declared closed-set table
                /// (`ARC-L3-02`, `VS-PRIM-06`).
                ///
                /// # Errors
                ///
                /// Returns [`ClosedSetError`] carrying a bounded preview of
                /// `raw` when `raw` does not match any declared wire string.
                #[inline]
                $($vis)* fn parse(
                    raw: &str,
                ) -> (res: ::core::result::Result<Self, $crate::algebra::ClosedSetError<Self>>)
                    ensures
                        match res {
                            ::core::result::Result::Ok(v) => {
                                &&& $crate::algebra::spec_closed_set_parse::<Self>(
                                    <str as $crate::__vstd::view::View>::view(raw),
                                ) == ::core::option::Option::Some(v)
                                &&& <Self as $crate::primitive::ClosedSet>::spec_members()[
                                    <Self as $crate::primitive::ClosedSet>::spec_index(v)
                                ].0 == <str as $crate::__vstd::view::View>::view(raw)
                            },
                            ::core::result::Result::Err(e) => {
                                &&& $crate::algebra::spec_closed_set_parse::<Self>(
                                    <str as $crate::__vstd::view::View>::view(raw),
                                ) is None
                                &&& $crate::kernel::Model::model(&e)
                                    == $crate::algebra::spec_truncate_chars(
                                        <str as $crate::__vstd::view::View>::view(raw),
                                        $crate::algebra::CLOSED_SET_ERROR_MAX_CHARS
                                            as $crate::__vstd::prelude::int,
                                    )
                                &&& $crate::__vstd::prelude::SpecOrd::spec_le(
                                    $crate::kernel::Model::model(&e).len(),
                                    $crate::algebra::CLOSED_SET_ERROR_MAX_CHARS
                                        as $crate::__vstd::prelude::int,
                                )
                            },
                        },
                {
                    $crate::algebra::parse_closed_set::<Self>(raw)
                }

                /// Constructive Layer 2 [`Schema`] denoting the exact declared
                /// wire-string set (`ARC-L3-02`, `VS-PRIM-06`, `VS-SCH-01`).
                #[inline]
                #[must_use]
                $($vis)* fn schema() -> (s: $crate::algebra::Schema)
                    ensures
                        forall|v: $crate::algebra::SpecSchemaValue| #[trigger]
                            $crate::kernel::Model::model(&s).denotes(v) <==> match v {
                                $crate::algebra::SpecSchemaValue::Str(chars) =>
                                    $crate::algebra::spec_closed_set_parse::<Self>(chars) is Some,
                                _ => false,
                            },
                {
                    let labels: [&str; $count] = [$($wire),+];
                    let res = $crate::algebra::Schema::try_enumerated_strs(&labels);
                    let s = $crate::kernel::unwrap_proved_some(res.ok());
                    proof {
                        $crate::macros::record_closed_set::lemma_closed_set_schema_exact::<Self>(
                            <[&str; $count] as $crate::__vstd::view::View>::view(&labels),
                            $crate::kernel::Model::model(&s),
                        );
                    }
                    s
                }
            }
        }

        impl ::core::str::FromStr for $name {
            type Err = $crate::algebra::ClosedSetError<Self>;

            #[inline]
            fn from_str(raw: &str) -> ::core::result::Result<Self, Self::Err> {
                $crate::algebra::parse_closed_set::<Self>(raw)
            }
        }

        impl ::core::convert::TryFrom<&str> for $name {
            type Error = $crate::algebra::ClosedSetError<Self>;

            #[inline]
            fn try_from(raw: &str) -> ::core::result::Result<Self, Self::Error> {
                $crate::algebra::parse_closed_set::<Self>(raw)
            }
        }

        impl ::core::fmt::Display for $name {
            #[inline]
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                f.write_str(<Self as $crate::primitive::ClosedSet>::as_str(*self))
            }
        }

        impl ::core::convert::AsRef<str> for $name {
            #[inline]
            fn as_ref(&self) -> &str {
                <Self as $crate::primitive::ClosedSet>::as_str(*self)
            }
        }

        $crate::__vs_emit_serde!(closed_set $name);
        $crate::__vs_emit_proptest!(closed_set $name);
    };
}

/// Implement [`crate::DeserializeRule`] for a custom rule via the default
/// [`crate::parse_then_refine`] path (`ARC-L3-02`, `VS-CORE-04`, `VS-CORE-06`,
/// `VS-API-03`).
///
/// Stamps a `DeserializeRule<'de, Carrier>` implementation without requiring
/// `Carrier: 'static`, so both owned (`i64`, `String`) and borrowed
/// (`&'de str`) custom rules participate cleanly in `Refined<Carrier, Rule>`
/// deserialization.
///
/// # Syntax
///
/// ```text
/// deserialize_rule! {
///     impl[<generics>] DeserializeRule<Carrier> for Rule
///     where [<extra bounds>]   // optional
/// }
/// ```
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "serde")] {
/// use vs_core::{Model, Refined, Rule, SpecRule, StableModel, deserialize_rule};
///
/// /// Accepts only multiples of `N`.
/// struct MultipleOf<const N: i64>;
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct NotMultiple;
///
/// impl Model for NotMultiple {
///     type M = Self;
/// }
///
/// impl StableModel for NotMultiple {}
///
/// impl core::fmt::Display for NotMultiple {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         f.write_str("not a multiple")
///     }
/// }
///
/// impl<const N: i64> SpecRule<i64> for MultipleOf<N> {
///     type Error = NotMultiple;
/// }
///
/// impl<const N: i64> Rule<i64> for MultipleOf<N> {
///     fn refine(raw: i64) -> Result<i64, Self::Error> {
///         if N != 0 && raw % N == 0 {
///             Ok(raw)
///         } else {
///             Err(NotMultiple)
///         }
///     }
/// }
///
/// deserialize_rule! {
///     impl[const N: i64] DeserializeRule<i64> for MultipleOf<N>
/// }
///
/// let ok: Refined<i64, MultipleOf<3>> = serde_json::from_str("9").unwrap();
/// assert_eq!(*ok.as_inner(), 9);
/// let err = serde_json::from_str::<Refined<i64, MultipleOf<3>>>("10").unwrap_err();
/// assert!(err.to_string().contains("not a multiple"));
/// # }
/// ```
#[cfg(feature = "serde")]
#[macro_export]
macro_rules! deserialize_rule {
    (
        impl[$($generics:tt)*] DeserializeRule<$carrier:ty> for $rule:ty
        $(where [$($bounds:tt)*])?
        $(;)?
    ) => {
        impl<'de, $($generics)*> $crate::DeserializeRule<'de, $carrier> for $rule
        where
            $carrier: $crate::kernel::StableModel + $crate::__serde::Deserialize<'de>,
            <Self as $crate::kernel::SpecRule<$carrier>>::Error: ::core::fmt::Display,
            $($($bounds)*)?
        {
            #[inline]
            fn deserialize_refined<D>(
                deserializer: D,
            ) -> ::core::result::Result<$crate::kernel::Refined<$carrier, Self>, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                $crate::parse_then_refine::<$carrier, Self, D>(deserializer)
            }
        }
    };
}

/// Implement flat struct `serde::Serialize` delegation for a hand-written
/// wrapper type (`ARC-L3-02`, `ARC-MIG-01`, `VS-CORE-06`, `VS-API-03`).
///
/// Preserved verbatim from legacy `whittle` for types wrapping refined tuples
/// or domain carriers that serialize as a flat object of named fields.
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "serde")] {
/// use vs_core::serialize_flat;
///
/// struct FlatToken {
///     fields: (u64, u64, Option<String>),
/// }
///
/// serialize_flat! {
///     impl Serialize for FlatToken as |token| {
///         "created_at" => token.fields.0,
///         "expires_in" => token.fields.1,
///         "refresh_token" => token.fields.2.as_ref(),
///     }
/// }
///
/// let token = FlatToken {
///     fields: (1_700_000_000, 3_600, None),
/// };
/// let json = serde_json::to_string(&token).unwrap();
/// assert_eq!(
///     json,
///     r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":null}"#,
/// );
/// # }
/// ```
#[cfg(feature = "serde")]
#[macro_export]
macro_rules! serialize_flat {
    (
        impl Serialize for $ty:ty as |$receiver:ident| {
            $($field:literal => $value:expr),* $(,)?
        }
    ) => {
        impl $crate::__serde::Serialize for $ty {
            #[inline]
            fn serialize<S>(&self, serializer: S) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                let $receiver = self;
                let field_count = $crate::__serialize_flat_field_count!($($field),*);
                let mut state = serializer.serialize_struct(stringify!($ty), field_count)?;

                $(
                    $crate::__serde::ser::SerializeStruct::serialize_field(
                        &mut state,
                        $field,
                        &$value,
                    )?;
                )*

                $crate::__serde::ser::SerializeStruct::end(state)
            }
        }
    };
}

/// Internal `serialize_flat!` helper: count field literals without evaluating
/// projection expressions.
#[cfg(feature = "serde")]
#[doc(hidden)]
#[macro_export]
macro_rules! __serialize_flat_field_count {
    ($($field:literal),* $(,)?) => {
        <[()]>::len(&[$($crate::__serialize_flat_field_count!(@unit $field)),*])
    };
    (@unit $field:literal) => {
        ()
    };
}

pub use crate::closed_set;
#[cfg(feature = "serde")]
pub use crate::deserialize_rule;
pub use crate::record;
#[cfg(feature = "serde")]
pub use crate::serialize_flat;
