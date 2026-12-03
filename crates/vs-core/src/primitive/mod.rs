//! Layer 1 verified primitives (`ARC-L1-01`–`ARC-L1-06`).

pub mod closed_set_core;
#[cfg(any(test, verus_only))]
mod closed_set_witnesses;

pub use closed_set_core::{ClosedSet, ClosedSetTableError, verify_table};
