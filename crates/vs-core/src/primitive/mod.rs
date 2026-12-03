//! Layer 1 verified primitives and unconditional pure verification engines
//! (`ARC-L1-01`–`ARC-L1-06`, `ARC-STRAT-01`).

pub mod closed_set_core;
#[cfg(any(test, verus_only))]
mod closed_set_witnesses;
pub mod float_bits;
pub mod pure_engines;

pub use closed_set_core::{ClosedSet, ClosedSetTableError, verify_table};
