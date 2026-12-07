//! Layer 2 self-hosted algebra (`ARC-L2-01`, `ARC-L2-02`, `ARC-L2-03`,
//! `VS-SELF-01`, `VS-SELF-02`, `VS-SELF-03`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Imports strictly from Foundation TCB (`trusted_std`), Layer 0 (`kernel`),
//! and Layer 1 (`macros_core`, primitives) with zero references to Layer 3–4.
pub mod char_range;
pub mod char_set;
pub mod closed_set_error;
pub mod len_bound;
pub mod schema;
pub mod schema_rules;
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
pub use schema::{
    AdmittedSet, BranchKind, BranchList, DATETIME_TICKS_PER_SECOND, DecimalBound, DecimalInterval,
    DescribeAdmitted, DescribeOpaque, FloatInterval, IntInterval, IntScalarKind, LabelSet, LenUnit,
    Morphism, ScalarInterval, Schema, SchemaChar, SchemaError, SchemaInterval, SchemaRule,
    SchemaValue, SchemaView, integer_interval_from_bounds,
};
#[cfg(verus_only)]
pub use schema::{
    SpecDecimalBound, SpecDecimalInterval, SpecFloatInterval, SpecIntInterval, SpecScalarInterval,
    SpecSchema, SpecSchemaFuseOutcome, SpecSchemaValue, lemma_canonical_decimal_bound_unique,
    lemma_decimal_interval_intersect_assoc, lemma_decimal_interval_intersect_comm,
    lemma_decimal_interval_intersect_self, lemma_pow10_add, lemma_pow10_pos,
    lemma_reduce_decimal_bound_canonical_idempotent, lemma_reduce_decimal_bound_props,
    lemma_spec_canonicalized_canonical, lemma_spec_collection_canonical,
    lemma_spec_decimal_interval_canonical, lemma_spec_decimal_interval_intersect_denotes,
    lemma_spec_decimal_interval_intersect_valid, lemma_spec_int_interval_canonical,
    lemma_spec_schema_intersect_canonical, lemma_spec_schema_intersect_denotes,
    lemma_spec_schema_intersect_idempotent, lemma_spec_schema_intersect_nonempty_canonical,
    lemma_spec_schema_intersect_nonempty_denotes, lemma_spec_schema_union_canonical,
    lemma_spec_schema_union_denotes, lemma_spec_schema_union_idempotent,
    lemma_spec_string_canonical, spec_branch_child_allowed, spec_branch_list_lt,
    spec_branch_models_valid, spec_charset_intersect, spec_charset_is_ascii, spec_collection_depth,
    spec_cross_unit_str_disjoint, spec_decimal_bound_canonical, spec_decimal_bound_lt,
    spec_decimal_interval_denotes, spec_decimal_interval_intersect, spec_decimal_interval_lt,
    spec_decimal_interval_valid, spec_decimal_le, spec_decimal_val_eq, spec_decimal_val_le,
    spec_decimal_val_lt, spec_float_interval_denotes, spec_float_interval_intersect,
    spec_float_interval_lt, spec_float_interval_valid, spec_fuse_str_schemas,
    spec_int_interval_denotes, spec_int_interval_intersect, spec_int_interval_intersect_same_kind,
    spec_int_interval_lt, spec_int_interval_valid, spec_label_seq_lt, spec_label_set_valid,
    spec_labels_contains, spec_labelset_intersect, spec_max_opt_decimal_bound,
    spec_min_opt_decimal_bound, spec_morphism_fixed_point, spec_opt_decimal_bound_lt,
    spec_opt_decimal_bound_model, spec_opt_f64_model, spec_opt_i128_model, spec_pow10,
    spec_reduce_decimal_bound, spec_regex_denotes, spec_scalar_interval_denotes,
    spec_scalar_interval_lt, spec_scalar_interval_rank, spec_scalar_interval_valid,
    spec_schema_intersect, spec_schema_intersect_many, spec_schema_intersect_nonempty,
    spec_schema_lt, spec_schema_rank, spec_schema_seq_lt, spec_schema_union, spec_schema_val_lt,
    spec_schemas_incompatible, spec_str_schema_denotes,
};
pub use schema_rules::{IntSchemaValue, SchemaEqValue, SchemaOrdValue, StrSchemaValue};
#[cfg(verus_only)]
pub use schema_rules::{
    spec_charset_complement, spec_charset_difference, spec_charset_union, spec_complement_left,
    spec_complement_right, spec_interval_complement, spec_interval_xor,
};
pub use size_profile::SizeProfile;
pub use total_map::{TotalMap, TotalMapError, TotalMapIter};
#[cfg(verus_only)]
pub use total_map::{
    spec_combine_ordering, spec_covers_all_keys, spec_has_key, spec_is_first_dup_index,
    spec_no_dup_keys, spec_partial_cmp_prefix, spec_pointwise_lt,
};
