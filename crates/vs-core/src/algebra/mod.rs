//! Layer 2 self-hosted algebra (`ARC-L2-01`, `ARC-L2-03`, `VS-SELF-01`,
//! `VS-SELF-03`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Imports strictly from Foundation TCB (`trusted_std`), Layer 0 (`kernel`),
//! and Layer 1 (`macros_core`, primitives) with zero references to Layer 3–4.

pub mod char_range;
pub mod char_set;
pub mod len_bound;
pub mod size_profile;

pub use char_range::{CharRange, CharRangeError, char_pred, char_succ};
#[cfg(verus_only)]
pub use char_range::{spec_char_pred, spec_char_succ};
pub use char_set::{
    CharSet, CharSetError, MAX_CHAR_SET_RANGES, NotStrictlySeparatedError, StrictlySeparatedRanges,
    is_strictly_separated,
};
#[cfg(verus_only)]
pub use char_set::{
    SpecCharSetError, SpecNotStrictlySeparatedError, spec_canonical_ranges, spec_ranges_contains,
    spec_ranges_lt, spec_scalar_ordinal, spec_strictly_separated, spec_strictly_separated_ranges,
};
pub use len_bound::{LenBound, LenBoundError};
pub use size_profile::SizeProfile;
