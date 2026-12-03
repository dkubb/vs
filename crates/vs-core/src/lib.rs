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

pub mod kernel;
pub mod trusted_std;

pub use kernel::{
    Check, Filter, Implies, Model, Opaque, PureFilter, Rejected, Rule, SpecRule, StableModel,
    VerifiedClone, VerifiedEq, VerifiedErrorMapper, VerifiedOrd,
};
pub use trusted_std::Gate;

use vstd::prelude::*;

/// Placeholder kernel crate name constant.
pub const CRATE_NAME: &str = "vs-core";

verus! {

/// Sentinel proof body verifying that the `vs-core` Verus gate executes
/// non-vacuously before Layer 0 carrier proofs land in `L0-03`.
#[must_use]
pub const fn sentinel_non_negative_increment(value: u32) -> (result: Option<u32>)
    ensures
        match result {
            Some(next) => value < u32::MAX && next == value + 1,
            None => value == u32::MAX,
        },
{
    if value < u32::MAX {
        Some(value.wrapping_add(1))
    } else {
        None
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::sentinel_non_negative_increment;

    #[test]
    fn sentinel_increments_and_stops_at_max() {
        assert_eq!(sentinel_non_negative_increment(0), Some(1));
        assert_eq!(sentinel_non_negative_increment(u32::MAX), None);
    }
}
