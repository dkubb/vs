//! `vs-core` — `#![no_std]` + `alloc` Verus-verified refinement kernel.
//!
//! Refer to `docs/IDEA.md` and `docs/ARCHITECTURE.md` in the repository
//! root for the authoritative specification and stratified architecture.
#![no_std]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
// Verus's `verus!` macro synthesizes undocumented `pub spec fn is_<Variant>`
// helper methods on `pub enum`s in separate `impl` blocks. Ordinary `cargo`,
// `clippy`, and `cargo doc` still enforce `#![deny(missing_docs)]` strictly.
#![cfg_attr(verus_only, allow(missing_docs))]

extern crate alloc;

pub mod algebra;
pub mod composition;
#[cfg(any(test, verus_only))]
mod composition_witnesses;
pub mod kernel;
pub mod macros;
pub mod macros_core;
pub mod primitive;
#[cfg(any(test, verus_only))]
mod spike02_witnesses;
#[cfg(any(test, verus_only))]
mod spike03_witnesses;
pub mod trusted_std;

/// Internal `vstd` re-export used by declarative macros so callers in ordinary
/// Rust crates do not need a direct `vstd` dependency (`ARC-L1-06`, `ARC-L3-01`).
#[doc(hidden)]
pub use vstd as __vstd;

pub use algebra::{CharRange, CharRangeError, LenBound, LenBoundError, SizeProfile, char_succ};
pub use composition::{
    All, AllLift, And, AndLift, Any, ErrorLift, IdLift, LiftErr, MapErr, Not, Or, OrCompatible,
    PipelineCompatible, Xor,
};
pub use kernel::{
    Check, Filter, Implies, Model, Opaque, PureFilter, Refined, Rejected, Rule, SpecRule,
    StableModel, VerifiedClone, VerifiedEq, VerifiedErrorMapper, VerifiedOrd, unwrap_proved_some,
};
pub use primitive::{
    AllKeys, AllMap, AllValues, AtLeast, AtMost, ClosedSet, ClosedSetTableError,
    DURATION_MAX_NANOS, DurationAtLeast, DurationAtMost, DurationError, DurationInRange, EqualTo,
    GreaterThan, HostPort, IndexBelow, IndexError, LenEntries, LessThan, MapError, MapKeyLift,
    MapLenLift, MapValLift, NANOS_PER_SEC, Negative, NetError, NetErrorModel, NonLoopback,
    NonMulticast, NonUnspecified, NonZero, NotEqualTo, Numeric, NumericError, PathError,
    PathErrorModel, Positive, RelativePath, VerifiedBTreeKey, Within, checked_duration_from_nanos,
    nanos_to_secs_subsec, verify_table,
};
pub use trusted_std::Gate;

/// Placeholder kernel crate name constant.
pub const CRATE_NAME: &str = "vs-core";
