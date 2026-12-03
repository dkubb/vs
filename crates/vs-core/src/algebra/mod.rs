//! Layer 2 self-hosted algebra (`ARC-L2-01`, `ARC-L2-03`, `VS-SELF-01`,
//! `VS-SELF-03`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Imports strictly from Foundation TCB (`trusted_std`), Layer 0 (`kernel`),
//! and Layer 1 (`macros_core`, primitives) with zero references to Layer 3–4.

pub mod char_range;
pub mod char_set;
pub mod closed_set_error;
pub mod len_bound;
pub mod size_profile;
pub mod total_map;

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
pub use closed_set_error::{
    CLOSED_SET_ERROR_MAX_CHARS, ClosedSetError, parse_closed_set, truncate_char_prefix,
};
#[cfg(verus_only)]
pub use closed_set_error::{spec_closed_set_parse, spec_truncate_chars};
pub use len_bound::{LenBound, LenBoundError};
pub use size_profile::SizeProfile;
pub use total_map::{TotalMap, TotalMapError, TotalMapIter};
#[cfg(verus_only)]
pub use total_map::{
    spec_combine_ordering, spec_covers_all_keys, spec_has_key, spec_is_first_dup_index,
    spec_no_dup_keys, spec_partial_cmp_prefix, spec_pointwise_lt,
};
