//! Layer 1 verified primitives and unconditional pure verification engines
//! (`ARC-L1-01`–`ARC-L1-06`, `ARC-STRAT-01`).

pub mod closed_set_core;
#[cfg(any(test, verus_only))]
mod closed_set_witnesses;
pub mod float_bits;
pub mod index;
#[cfg(any(test, verus_only))]
mod index_witnesses;
pub mod numeric;
#[cfg(any(test, verus_only))]
mod numeric_witnesses;
pub mod pure_engines;

pub use closed_set_core::{ClosedSet, ClosedSetTableError, verify_table};
pub use index::{IndexBelow, IndexError};
pub use numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, Not, NotEqualTo, Numeric,
    NumericError, Positive, Within, Xor,
};
