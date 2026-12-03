//! Layer 2 self-hosted algebra (`ARC-L2-01`, `ARC-L2-03`, `VS-SELF-01`,
//! `VS-SELF-03`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Imports strictly from Foundation TCB (`trusted_std`), Layer 0 (`kernel`),
//! and Layer 1 (`macros_core`, primitives) with zero references to Layer 3–4.

pub mod char_range;
pub mod len_bound;
pub mod size_profile;

#[cfg(verus_only)]
pub use char_range::spec_char_succ;
pub use char_range::{CharRange, CharRangeError, char_succ};
pub use len_bound::{LenBound, LenBoundError};
pub use size_profile::SizeProfile;
