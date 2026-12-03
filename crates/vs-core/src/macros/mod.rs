//! Layer 3 dual-target declarative macros and feature-selected dispatch helpers
//! (`ARC-L3-01`, `ARC-L3-02`, `ARC-L3-03`).

pub mod feature_dispatch;
pub mod record_closed_set;
#[cfg(any(test, verus_only))]
mod record_closed_set_witnesses;
pub mod refinement;
#[cfg(any(test, verus_only))]
mod refinement_witnesses;
