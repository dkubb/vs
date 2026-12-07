//! Unit tests for `boundary::testing` covering `prop_total`,
//! `prop_image_refines`, `schema_denotes`, schema boundary matrices, and
//! runtime-vs-schema cross-check oracles (including negative failure witnesses).

use super::*;
use crate::algebra::len_bound::LenBound;
use crate::algebra::schema::{IntScalarKind, Morphism, Schema, SchemaRule};
use crate::boundary::proptest::ArbitraryRule;
use crate::composition::{All, And, Or};
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel};
use crate::primitive::collection::{
    AllItems, AndCollection, Distinct, IdentityKey, LenItems, Sorted,
};
use crate::primitive::duration::{DurationAtLeast, DurationInRange};
use crate::primitive::float_bits::NonNanCanonicalF64;
use crate::primitive::numeric::{AtLeast, AtMost, EqualTo, Not, NumericError, Within, Xor};
use crate::primitive::string::{
    AsciiAlphanumeric, AsciiLowercase as AsciiLowerChar, BoundedLine, CharExcept, EachChar,
    FirstChar, IdentDashChar, IdentStart, LenBytes, LenChars, NonEmpty,
};
use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::time::Duration;
use proptest::arbitrary::any;
use proptest::strategy::{BoxedStrategy, Just};

#[test]
fn prop_total_and_prop_image_refines_accept_sound_functions() {
    prop_total(any::<Refined<i32, Within<-50, 50>>>(), |r| {
        i64::from(*r.as_inner()).checked_mul(2)
    });

    prop_image_refines::<_, i32, Within<0, 100>, _>(any::<Refined<i32, Within<0, 50>>>(), |r| {
        r.into_inner().checked_mul(2).expect("0..=50 * 2 fits i32")
    });
}

#[test]
#[should_panic(expected = "prop_total failed")]
#[expect(
    clippy::panic,
    reason = "negative-control test deliberately panics inside prop_total"
)]
fn prop_total_catches_panicking_function() {
    prop_total(Just(0_i32), |_| -> i32 {
        panic!("intentional partial function panic");
    });
}

#[test]
#[should_panic(expected = "prop_image_refines failed")]
fn prop_image_refines_catches_invalid_image() {
    prop_image_refines::<_, i32, Within<0, 10>, _>(Just(42_i32), |x| x);
}

#[test]
fn schema_probe_derived_traits_and_rank_order_cover_all_variants() {
    let all_probes = [
        SchemaProbe::int(5),
        SchemaProbe::duration_nanos(5),
        SchemaProbe::Int {
            kind: IntScalarKind::Date,
            value: 5,
        },
        SchemaProbe::Int {
            kind: IntScalarKind::DateTime,
            value: 5,
        },
        SchemaProbe::decimal(5, 0),
        SchemaProbe::Float(NonNanCanonicalF64::try_new(1.5).expect("finite")),
        SchemaProbe::Str(String::from("ab")),
        SchemaProbe::Collection(vec![SchemaProbe::int(1), SchemaProbe::int(2)]),
    ];
    for (i, a) in all_probes.iter().enumerate() {
        assert_ne!(format!("{a:?}"), "");
        assert_eq!(a, &a.clone());
        assert!(!schema_probe_lt(a, a));
        for (j, b) in all_probes.iter().enumerate() {
            assert_eq!(a == b, i == j);
            assert_eq!(schema_probe_lt(a, b), i < j);
        }
    }
}

#[test]
fn schema_probe_lt_covers_same_variant_and_nested_collections() {
    assert!(schema_probe_lt(&SchemaProbe::int(1), &SchemaProbe::int(2)));
    assert!(!schema_probe_lt(&SchemaProbe::int(2), &SchemaProbe::int(2)));
    assert!(!schema_probe_lt(&SchemaProbe::int(2), &SchemaProbe::int(1)));

    let f_neg_zero = SchemaProbe::Float(NonNanCanonicalF64::try_new(-0.0).expect("finite"));
    let f_pos_zero = SchemaProbe::Float(NonNanCanonicalF64::try_new(0.0).expect("finite"));
    let f_one = SchemaProbe::Float(NonNanCanonicalF64::try_new(1.0).expect("finite"));
    let f_two = SchemaProbe::Float(NonNanCanonicalF64::try_new(2.0).expect("finite"));
    assert_eq!(f_neg_zero, f_pos_zero);
    assert!(!schema_probe_lt(&f_neg_zero, &f_pos_zero));
    assert!(!schema_probe_lt(&f_pos_zero, &f_neg_zero));
    assert!(schema_probe_lt(&f_one, &f_two));
    assert!(!schema_probe_lt(&f_two, &f_two));
    assert!(!schema_probe_lt(&f_two, &f_one));

    let s_a = SchemaProbe::Str(String::from("a"));
    let s_b = SchemaProbe::Str(String::from("b"));
    assert!(schema_probe_lt(&s_a, &s_b));
    assert!(!schema_probe_lt(&s_a, &s_a));
    assert!(!schema_probe_lt(&s_b, &s_a));

    let c_empty = SchemaProbe::Collection(vec![]);
    let c_one = SchemaProbe::Collection(vec![SchemaProbe::int(1)]);
    let c_one_two = SchemaProbe::Collection(vec![SchemaProbe::int(1), SchemaProbe::int(2)]);
    let c_one_three = SchemaProbe::Collection(vec![SchemaProbe::int(1), SchemaProbe::int(3)]);
    let c_two = SchemaProbe::Collection(vec![SchemaProbe::int(2)]);
    assert!(schema_probe_lt(&c_empty, &c_one));
    assert!(!schema_probe_lt(&c_one, &c_empty));
    assert!(!schema_probe_lt(&c_empty, &c_empty));
    assert!(schema_probe_lt(&c_one, &c_one_two));
    assert!(!schema_probe_lt(&c_one_two, &c_one));
    assert!(schema_probe_lt(&c_one_two, &c_one_three));
    assert!(!schema_probe_lt(&c_one_three, &c_one_two));
    assert!(!schema_probe_lt(&c_one_two, &c_one_two));
    assert!(schema_probe_lt(&c_one, &c_two));
    assert!(!schema_probe_lt(&c_two, &c_one));
}

#[test]
fn schema_denotes_covers_scalar_string_and_enum_views() {
    let int_probe = SchemaProbe::int(5);
    let dur_probe = SchemaProbe::duration_nanos(5);
    let float_probe = SchemaProbe::Float(NonNanCanonicalF64::try_new(1.5).expect("finite"));
    let str_probe = SchemaProbe::Str(String::from("ab"));
    let coll_probe = SchemaProbe::Collection(vec![SchemaProbe::int(1), SchemaProbe::int(2)]);

    // Empty always denotes false; Regex evaluates via Layer 4 anchored matcher under `feature = "regex"`.
    assert!(!schema_denotes(&Schema::empty(), &int_probe));
    #[cfg(feature = "regex")]
    assert!(schema_denotes(&Schema::regex("ab"), &str_probe));
    #[cfg(feature = "regex")]
    assert!(!schema_denotes(
        &Schema::regex("ab"),
        &SchemaProbe::Str(String::from("abc")),
    ));
    #[cfg(feature = "regex")]
    assert!(!schema_denotes(&Schema::regex("ab"), &int_probe));
    #[cfg(not(feature = "regex"))]
    assert!(!schema_denotes(&Schema::regex("ab"), &str_probe));

    // Int interval: matching kind, wrong kind, wrong probe variant.
    let int_iv = Schema::try_interval(IntScalarKind::Integer, Some(1), Some(10)).expect("valid");
    assert!(schema_denotes(&int_iv, &int_probe));
    assert!(!schema_denotes(&int_iv, &SchemaProbe::int(0)));
    assert!(!schema_denotes(&int_iv, &dur_probe));
    assert!(!schema_denotes(&int_iv, &float_probe));
    assert!(!schema_denotes(&int_iv, &str_probe));
    assert!(!schema_denotes(&int_iv, &coll_probe));

    // Float interval: match, miss, wrong probe variants.
    let flt_iv = Schema::try_float_interval(Some(1.0), Some(2.0)).expect("valid");
    assert!(schema_denotes(&flt_iv, &float_probe));
    assert!(!schema_denotes(
        &flt_iv,
        &SchemaProbe::Float(NonNanCanonicalF64::try_new(3.0).expect("finite")),
    ));
    assert!(!schema_denotes(&flt_iv, &int_probe));
    assert!(!schema_denotes(&flt_iv, &str_probe));
    assert!(!schema_denotes(&flt_iv, &coll_probe));

    // String (chars & bytes) + mismatch probe variants.
    let str_schema = <And<LenBytes<1, 4>, FirstChar<IdentStart>> as SchemaRule<String>>::schema();
    assert!(schema_denotes(&str_schema, &str_probe));
    assert!(!schema_denotes(&str_schema, &int_probe));
    assert!(!schema_denotes(&str_schema, &float_probe));
    assert!(!schema_denotes(&str_schema, &coll_probe));

    // Enumerated + mismatch probe variants.
    let enum_schema = Schema::try_enumerated_strs(&["ab", "cd"]).expect("non-empty");
    assert!(schema_denotes(&enum_schema, &str_probe));
    assert!(!schema_denotes(
        &enum_schema,
        &SchemaProbe::Str(String::from("ef"))
    ));
    assert!(!schema_denotes(&enum_schema, &int_probe));
    assert!(!schema_denotes(&enum_schema, &float_probe));
    assert!(!schema_denotes(&enum_schema, &coll_probe));
}

#[test]
fn schema_denotes_covers_cross_scale_decimal_intervals() {
    let int_probe = SchemaProbe::int(5);
    let dec_closed = Schema::try_decimal_interval_scaled(2, Some(0), Some(10_000)).expect("valid");
    assert!(schema_denotes(&dec_closed, &SchemaProbe::decimal(5_050, 2)));
    assert!(schema_denotes(&dec_closed, &SchemaProbe::decimal(0, 0)));
    assert!(schema_denotes(&dec_closed, &SchemaProbe::decimal(100, 0)));
    assert!(!schema_denotes(&dec_closed, &SchemaProbe::decimal(-1, 2)));
    assert!(!schema_denotes(
        &dec_closed,
        &SchemaProbe::decimal(10_001, 2)
    ));
    assert!(!schema_denotes(&dec_closed, &int_probe));

    let dec_lower_only = Schema::try_decimal_interval_scaled(28, Some(1), None).expect("valid");
    assert!(schema_denotes(&dec_lower_only, &SchemaProbe::decimal(1, 0)));
    assert!(schema_denotes(
        &dec_lower_only,
        &SchemaProbe::decimal(1, 28)
    ));
    assert!(!schema_denotes(
        &dec_lower_only,
        &SchemaProbe::decimal(0, 2)
    ));

    let dec_upper_only = Schema::try_decimal_interval_scaled(1, None, Some(25)).expect("valid");
    assert!(schema_denotes(
        &dec_upper_only,
        &SchemaProbe::decimal(250, 2)
    ));
    assert!(!schema_denotes(
        &dec_upper_only,
        &SchemaProbe::decimal(251, 2)
    ));
}

#[test]
fn schema_denotes_sorted_collection_uses_decimal_rational_order() {
    let sorted_coll =
        Schema::collection(LenBound::try_new(0, 8).expect("valid"), None, true, false);
    let sorted_unique_coll =
        Schema::collection(LenBound::try_new(0, 8).expect("valid"), None, true, true);

    // Equal rational value across scales (`1.00` vs `1.0`) is non-decreasing in either order
    // while remaining structurally distinct under `unique: true` (matching `SpecSchema::denotes`).
    let dec_1_00 = SchemaProbe::decimal(100, 2);
    let dec_1_0 = SchemaProbe::decimal(10, 1);
    let dec_1_1 = SchemaProbe::decimal(11, 1);
    assert_ne!(dec_1_00, dec_1_0);
    assert!(!schema_probe_lt(&dec_1_00, &dec_1_0));
    assert!(!schema_probe_lt(&dec_1_0, &dec_1_00));
    assert!(schema_probe_lt(&dec_1_00, &dec_1_1));
    assert!(!schema_probe_lt(&dec_1_1, &dec_1_00));

    assert!(schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![dec_1_00.clone(), dec_1_0.clone()]),
    ));
    assert!(schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![dec_1_0.clone(), dec_1_00.clone()]),
    ));
    assert!(schema_denotes(
        &sorted_unique_coll,
        &SchemaProbe::Collection(vec![dec_1_00.clone(), dec_1_0.clone()]),
    ));
    assert!(!schema_denotes(
        &sorted_unique_coll,
        &SchemaProbe::Collection(vec![dec_1_0.clone(), dec_1_0]),
    ));
    assert!(!schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![dec_1_1.clone(), dec_1_00.clone()]),
    ));
    assert!(schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![dec_1_00, dec_1_1]),
    ));

    // Overflow-free cross-scale extremes (scale 0 vs scale 200, negative decimals, zeros).
    let neg_two = SchemaProbe::decimal(-20, 1);
    let neg_one_s2 = SchemaProbe::decimal(-100, 2);
    let neg_one_s0 = SchemaProbe::decimal(-1, 0);
    let zero_s2 = SchemaProbe::decimal(0, 2);
    let zero_s0 = SchemaProbe::decimal(0, 0);
    let tiny_s200 = SchemaProbe::decimal(1, 200);
    let one_s0 = SchemaProbe::decimal(1, 0);
    assert!(schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![
            neg_two,
            neg_one_s2,
            neg_one_s0,
            zero_s2,
            zero_s0,
            tiny_s200.clone(),
            one_s0.clone(),
        ]),
    ));
    assert!(!schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![one_s0, tiny_s200]),
    ));

    // Nested collections compare elements recursively with rational decimal order.
    let nested_a = SchemaProbe::Collection(vec![SchemaProbe::decimal(100, 2)]);
    let nested_b = SchemaProbe::Collection(vec![SchemaProbe::decimal(10, 1)]);
    let nested_c = SchemaProbe::Collection(vec![SchemaProbe::decimal(11, 1)]);
    assert!(schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![nested_a.clone(), nested_b, nested_c.clone()]),
    ));
    assert!(!schema_denotes(
        &sorted_coll,
        &SchemaProbe::Collection(vec![nested_c, nested_a]),
    ));
}

#[test]
fn schema_denotes_covers_collection_compound_and_canonicalized_views() {
    let int_probe = SchemaProbe::int(5);
    let float_probe = SchemaProbe::Float(NonNanCanonicalF64::try_new(1.5).expect("finite"));
    let str_probe = SchemaProbe::Str(String::from("ab"));
    let coll_probe = SchemaProbe::Collection(vec![SchemaProbe::int(1), SchemaProbe::int(2)]);
    let int_iv = Schema::try_interval(IntScalarKind::Integer, Some(1), Some(10)).expect("valid");
    let str_schema = <And<LenBytes<1, 4>, FirstChar<IdentStart>> as SchemaRule<String>>::schema();

    // Collection: length, element, sorted, unique, and mismatch probe variants.
    let coll_schema = Schema::collection(
        LenBound::try_new(1, 3).expect("valid"),
        Some(int_iv.clone()),
        true,
        true,
    );
    assert!(schema_denotes(&coll_schema, &coll_probe));
    assert!(!schema_denotes(
        &coll_schema,
        &SchemaProbe::Collection(vec![])
    ));
    assert!(!schema_denotes(
        &coll_schema,
        &SchemaProbe::Collection(vec![SchemaProbe::int(99)]),
    ));
    assert!(!schema_denotes(
        &coll_schema,
        &SchemaProbe::Collection(vec![SchemaProbe::int(3), SchemaProbe::int(1)]),
    ));
    assert!(!schema_denotes(
        &coll_schema,
        &SchemaProbe::Collection(vec![SchemaProbe::int(2), SchemaProbe::int(2)]),
    ));
    assert!(!schema_denotes(&coll_schema, &int_probe));
    assert!(!schema_denotes(&coll_schema, &float_probe));
    assert!(!schema_denotes(&coll_schema, &str_probe));

    // Union & Intersection (non-fusible distinct families).
    let union_schema = Schema::union_pair(int_iv, str_schema.clone());
    assert!(schema_denotes(&union_schema, &int_probe));
    assert!(schema_denotes(&union_schema, &str_probe));
    assert!(!schema_denotes(&union_schema, &float_probe));

    let inter_schema =
        Schema::try_intersection_branches(vec![Schema::regex("ab"), Schema::regex("cd")])
            .expect("two distinct regex branches");
    assert!(!schema_denotes(&inter_schema, &str_probe));
    #[cfg(feature = "regex")]
    assert!(schema_denotes(
        &Schema::try_intersection_branches(vec![Schema::regex("[a-z]+"), Schema::regex("a.")])
            .expect("two distinct matching regex branches"),
        &str_probe,
    ));

    // Canonicalized (Trim, AsciiLowercase, AsciiUppercase) + mismatch probe variants.
    let canon_trim = Schema::canonicalized(Morphism::Trim, str_schema.clone());
    assert!(schema_denotes(&canon_trim, &str_probe));
    assert!(!schema_denotes(
        &canon_trim,
        &SchemaProbe::Str(String::from(" ab "))
    ));
    assert!(!schema_denotes(&canon_trim, &int_probe));
    assert!(!schema_denotes(&canon_trim, &float_probe));
    assert!(!schema_denotes(&canon_trim, &coll_probe));

    let canon_lower = Schema::canonicalized(Morphism::AsciiLowercase, str_schema.clone());
    assert!(schema_denotes(&canon_lower, &str_probe));
    assert!(!schema_denotes(
        &canon_lower,
        &SchemaProbe::Str(String::from("Ab"))
    ));

    let canon_upper = Schema::canonicalized(Morphism::AsciiUppercase, str_schema);
    assert!(schema_denotes(
        &canon_upper,
        &SchemaProbe::Str(String::from("AB"))
    ));
    assert!(!schema_denotes(&canon_upper, &str_probe));
}

#[test]
fn boundary_matrices_cover_numeric_duration_string_and_collection_rules() {
    // Integer boundary matrices (simple, extreme, Not, Xor, Or, And).
    assert_int_boundary_matrix::<i32, Within<-10, 10>>();
    assert_int_boundary_matrix::<u8, Within<0, 255>>();
    assert_int_boundary_matrix::<i128, AtLeast<{ i128::MIN }>>();
    assert_int_boundary_matrix::<i128, AtMost<{ i128::MAX }>>();
    assert_int_boundary_matrix::<i32, Not<EqualTo<0>>>();
    assert_int_boundary_matrix::<i32, Xor<AtLeast<0>, AtMost<10>>>();
    assert_int_boundary_matrix::<i32, Or<EqualTo<1>, EqualTo<5>>>();

    // Duration boundary matrix via general assert_schema_boundary_matrix.
    let project_duration = |probe: &SchemaProbe| {
        if let SchemaProbe::Int {
            kind: IntScalarKind::Duration,
            value,
        } = probe
        {
            u128::try_from(*value)
                .ok()
                .and_then(crate::primitive::duration::checked_duration_from_nanos)
        } else {
            None
        }
    };
    assert_schema_boundary_matrix::<Duration, DurationInRange<1_000, 5_000>, _, _>(
        |d| SchemaProbe::duration_nanos(i128::try_from(d.as_nanos()).expect("fits i128")),
        project_duration,
    );
    assert_schema_boundary_matrix::<Duration, DurationAtLeast<100>, _, _>(
        |d| SchemaProbe::duration_nanos(i128::try_from(d.as_nanos()).expect("fits i128")),
        project_duration,
    );

    // String boundary matrices: LenChars, LenBytes, FirstChar, BoundedLine,
    // transformers (Trim, AsciiLowercase, AsciiUppercase), Or, Empty.
    assert_string_boundary_matrix::<LenChars<0, 0>>();
    assert_string_boundary_matrix::<LenChars<2, 8>>();
    assert_string_boundary_matrix::<LenChars<1, { usize::MAX }>>();
    assert_string_boundary_matrix::<LenBytes<0, 8>>();
    assert_string_boundary_matrix::<LenBytes<3, 10>>();
    assert_string_boundary_matrix::<And<LenBytes<2, 4>, EachChar<crate::char_literal!('é')>>>();
    assert_string_boundary_matrix::<And<LenBytes<1, 4>, FirstChar<crate::char_literal!('é')>>>();
    assert_string_boundary_matrix::<BoundedLine<80>>();
    assert_string_boundary_matrix::<
        All<(
            LenChars<2, 8>,
            FirstChar<IdentStart>,
            EachChar<IdentDashChar>,
        )>,
    >();
    assert_string_boundary_matrix::<And<LenChars<1, 8>, FirstChar<IdentStart>>>();
    assert_string_boundary_matrix::<Trim<NonEmpty>>();
    assert_string_boundary_matrix::<AsciiLowercase<And<LenChars<1, 8>, EachChar<AsciiAlphanumeric>>>>(
    );
    assert_string_boundary_matrix::<AsciiUppercase<And<LenChars<1, 8>, EachChar<AsciiAlphanumeric>>>>(
    );
    assert_string_boundary_matrix::<Or<LenChars<1, 2>, LenChars<5, 6>>>();
    assert_string_boundary_matrix::<And<LenChars<1, 2>, LenChars<5, 6>>>();
    assert_string_boundary_matrix::<EachChar<CharExcept<AsciiLowerChar, AsciiLowerChar>>>();
}

#[test]
fn boundary_matrices_cover_collection_and_direct_probe_collectors() {
    // Collection boundary matrices: LenItems, AllItems, Distinct, Sorted, combined, Or.
    let make_i32 = |i: usize| {
        i32::try_from(i)
            .expect("small")
            .checked_add(1)
            .expect("small")
    };
    let embed_i32 = |v: &i32| SchemaProbe::int(i128::from(*v));
    assert_collection_boundary_matrix::<i32, LenItems<0, 4>, _, _>(make_i32, embed_i32);
    assert_collection_boundary_matrix::<i32, LenItems<2, 2>, _, _>(make_i32, embed_i32);
    assert_collection_boundary_matrix::<i32, LenItems<2, 5>, _, _>(make_i32, embed_i32);
    assert_collection_boundary_matrix::<i32, LenItems<1, { usize::MAX }>, _, _>(
        make_i32, embed_i32,
    );
    assert_collection_boundary_matrix::<i32, Distinct, _, _>(make_i32, embed_i32);
    assert_collection_boundary_matrix::<i32, Sorted<IdentityKey>, _, _>(make_i32, embed_i32);
    assert_collection_boundary_matrix::<
        i32,
        AndCollection<LenItems<2, 5>, AllItems<Within<1, 100>>, NumericError>,
        _,
        _,
    >(make_i32, embed_i32);
    assert_collection_boundary_matrix::<i32, Or<LenItems<1, 2>, LenItems<4, 5>>, _, _>(
        make_i32, embed_i32,
    );

    // Direct probe collection on Float (including f64::MIN/MAX overflow neighbors),
    // Enumerated, full-first / zero-lo Str, and non-matching nodes.
    let mut scalar_probes = Vec::new();
    collect_scalar_probes(
        &Schema::try_float_interval(Some(1.0), Some(2.0)).expect("valid"),
        &mut scalar_probes,
    );
    collect_scalar_probes(
        &Schema::try_float_interval(Some(f64::MIN), Some(f64::MAX)).expect("valid"),
        &mut scalar_probes,
    );
    collect_scalar_probes(
        &Schema::try_decimal_interval_scaled(0, Some(i128::MIN), Some(i128::MAX)).expect("valid"),
        &mut scalar_probes,
    );
    let two_regex_inter =
        Schema::try_intersection_branches(vec![Schema::regex("a"), Schema::regex("b")])
            .expect("two distinct regexes");
    collect_scalar_probes(&two_regex_inter, &mut scalar_probes);
    assert!(scalar_probes.len() >= 6);
    assert_eq!(
        project_int_probe::<i32>(&SchemaProbe::Collection(vec![])),
        None
    );
    let mut scalar_empty = Vec::new();
    collect_scalar_probes(&Schema::empty(), &mut scalar_empty);
    assert_eq!(scalar_empty, Vec::new());

    let mut str_full_first_probes = Vec::new();
    collect_string_probes(
        &Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Chars,
            CharSet::full(),
            Some(CharSet::full()),
        ),
        &mut str_full_first_probes,
    );
    collect_string_probes(
        &Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Chars,
            CharSet::full(),
            Some(CharSet::single('a')),
        ),
        &mut str_full_first_probes,
    );
    collect_string_probes(
        &Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Bytes,
            CharSet::full(),
            Some(CharSet::single('é')),
        ),
        &mut str_full_first_probes,
    );
    assert!(str_full_first_probes.len() >= 2);

    let mut str_enum_probes = Vec::new();
    collect_string_probes(
        &Schema::try_enumerated_strs(&["open", "closed"]).expect("non-empty"),
        &mut str_enum_probes,
    );
    assert!(str_enum_probes.contains(&String::from("open")));
    assert!(str_enum_probes.contains(&String::from("closed_miss")));
    let mut str_non_match = Vec::new();
    collect_string_probes(
        &Schema::try_interval(IntScalarKind::Integer, Some(0), Some(1)).expect("valid"),
        &mut str_non_match,
    );
    assert_eq!(str_non_match, Vec::<String>::new());

    let mut coll_non_match: Vec<Vec<i32>> = Vec::new();
    collect_collection_probes(&Schema::empty(), &make_i32, &mut coll_non_match);
    collect_collection_probes(&two_regex_inter, &make_i32, &mut coll_non_match);
    assert_eq!(coll_non_match, Vec::<Vec<i32>>::new());
}

#[test]
fn probe_builders_cover_exact_length_and_cap_boundaries() {
    // Bytes mode: good_head pushed iff its UTF-8 byte length <= target.
    assert_eq!(build_str_of_len(1, LenUnit::Bytes, 'é', 'a'), "a");
    assert_eq!(build_str_of_len(2, LenUnit::Bytes, 'é', 'a'), "é");
    assert_eq!(build_str_of_len(3, LenUnit::Bytes, 'é', 'a'), "éa");

    // collect_str_node_probes: lo < hi emits lo-1, lo, lo+1, hi, and hi+1 (when hi < CAP).
    let mut str_lt = Vec::new();
    collect_str_node_probes(
        LenBound::try_new(2, 5).expect("valid"),
        LenUnit::Chars,
        &CharSet::single('a'),
        None,
        &mut str_lt,
    );
    let str_lt_lens: Vec<usize> = str_lt.iter().map(|s| s.chars().count()).collect();
    assert_eq!(str_lt_lens, vec![1, 2, 3, 5, 6, 2]);

    // collect_str_node_probes: lo == hi emits lo-1, lo, and hi+1 (no spurious lo+1 duplicate before hi).
    let mut str_eq = Vec::new();
    collect_str_node_probes(
        LenBound::try_new(3, 3).expect("valid"),
        LenUnit::Chars,
        &CharSet::single('a'),
        None,
        &mut str_eq,
    );
    let str_eq_lens: Vec<usize> = str_eq.iter().map(|s| s.chars().count()).collect();
    assert_eq!(str_eq_lens, vec![2, 3, 4, 3]);

    // collect_str_node_probes: hi == MATRIX_STR_LEN_CAP does NOT emit CAP + 1.
    let mut str_at_cap = Vec::new();
    collect_str_node_probes(
        LenBound::try_new(MATRIX_STR_LEN_CAP, MATRIX_STR_LEN_CAP).expect("valid"),
        LenUnit::Chars,
        &CharSet::single('a'),
        None,
        &mut str_at_cap,
    );
    assert!(
        str_at_cap
            .iter()
            .all(|s| s.chars().count() <= MATRIX_STR_LEN_CAP)
    );
    assert!(
        str_at_cap
            .iter()
            .any(|s| s.chars().count() == MATRIX_STR_LEN_CAP)
    );

    // collect_collection_probes: lo < hi and hi < MATRIX_COLL_LEN_CAP emits lo-1, lo, lo+1, hi, hi+1.
    let make_i32 = |i: usize| i32::try_from(i).expect("small");
    let mut coll_lt: Vec<Vec<i32>> = Vec::new();
    collect_collection_probes(
        &Schema::collection(LenBound::try_new(2, 5).expect("valid"), None, false, false),
        &make_i32,
        &mut coll_lt,
    );
    let coll_lt_lens: Vec<usize> = coll_lt.iter().map(Vec::len).collect();
    assert_eq!(coll_lt_lens, vec![1, 2, 3, 5, 6]);

    // collect_collection_probes: lo == hi emits only lo-1, lo, hi+1 (no lo+1/hi duplicates).
    let mut coll_eq: Vec<Vec<i32>> = Vec::new();
    collect_collection_probes(
        &Schema::collection(LenBound::try_new(3, 3).expect("valid"), None, false, false),
        &make_i32,
        &mut coll_eq,
    );
    let coll_eq_lens: Vec<usize> = coll_eq.iter().map(Vec::len).collect();
    assert_eq!(coll_eq_lens, vec![2, 3, 4]);

    // collect_collection_probes: hi == MATRIX_COLL_LEN_CAP omits CAP + 1.
    let mut coll_at_cap: Vec<Vec<i32>> = Vec::new();
    collect_collection_probes(
        &Schema::collection(
            LenBound::try_new(MATRIX_COLL_LEN_CAP, MATRIX_COLL_LEN_CAP).expect("valid"),
            None,
            false,
            false,
        ),
        &make_i32,
        &mut coll_at_cap,
    );
    let coll_cap_lens: Vec<usize> = coll_at_cap.iter().map(Vec::len).collect();
    assert_eq!(
        coll_cap_lens,
        vec![
            MATRIX_COLL_LEN_CAP.checked_sub(1).expect("cap > 0"),
            MATRIX_COLL_LEN_CAP
        ]
    );
}

#[test]
fn property_schema_cross_check_oracles_pass_on_sound_rules() {
    prop_rule_schema_cross_check::<i32, Within<-20, 20>, _, _>(any::<i32>(), |v| {
        SchemaProbe::int(i128::from(*v))
    });
    prop_schema_cross_check::<String, Trim<NonEmpty>, _, _>(any::<String>(), |s| {
        SchemaProbe::Str(s.clone())
    });
    prop_string_schema_cross_check::<BoundedLine<32>>();
    prop_string_schema_cross_check::<
        AsciiLowercase<And<LenChars<1, 12>, EachChar<AsciiAlphanumeric>>>,
    >();
}

// ─── Negative Oracle Tests (Prove Oracles Catch Real Bugs!) ─────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DummyErr;

impl Model for DummyErr {
    type M = Self;
}

impl StableModel for DummyErr {}

struct DisagreeingIntRule;

impl SpecRule<i32> for DisagreeingIntRule {
    type Error = DummyErr;
}

impl Rule<i32> for DisagreeingIntRule {
    fn refine(raw: i32) -> Result<i32, DummyErr> {
        // Claims 0..=10 in schema, but rejects 10 at runtime!
        if (0..10).contains(&raw) {
            Ok(raw)
        } else {
            Err(DummyErr)
        }
    }
}

impl SchemaRule<i32> for DisagreeingIntRule {
    fn schema() -> Schema {
        Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).expect("valid")
    }
}

impl ArbitraryRule<i32> for DisagreeingIntRule {
    type Strategy = BoxedStrategy<i32>;

    fn arbitrary_strategy() -> Self::Strategy {
        Just(10).boxed()
    }
}

struct NonIdempotentRule;

impl SpecRule<i32> for NonIdempotentRule {
    type Error = DummyErr;
}

impl Rule<i32> for NonIdempotentRule {
    fn refine(raw: i32) -> Result<i32, DummyErr> {
        // Canonicalises 5 -> 6, then 6 -> 7 (not idempotent!), while schema denotes {6, 7}.
        match raw {
            5 => Ok(6),
            6 | 7 => Ok(7),
            _ => Err(DummyErr),
        }
    }
}

impl SchemaRule<i32> for NonIdempotentRule {
    fn schema() -> Schema {
        Schema::try_interval(IntScalarKind::Integer, Some(6), Some(7)).expect("valid")
    }
}

struct CanonOutsideSchemaRule;

impl SpecRule<i32> for CanonOutsideSchemaRule {
    type Error = DummyErr;
}

impl Rule<i32> for CanonOutsideSchemaRule {
    fn refine(raw: i32) -> Result<i32, DummyErr> {
        // Canonicalises 5 -> 99 (outside schema 1..=2!).
        if raw == 5 { Ok(99) } else { Err(DummyErr) }
    }
}

impl SchemaRule<i32> for CanonOutsideSchemaRule {
    fn schema() -> Schema {
        Schema::try_interval(IntScalarKind::Integer, Some(1), Some(2)).expect("valid")
    }
}

struct GeneratorOutsideSchemaRule;

impl SpecRule<i32> for GeneratorOutsideSchemaRule {
    type Error = DummyErr;
}

impl Rule<i32> for GeneratorOutsideSchemaRule {
    fn refine(raw: i32) -> Result<i32, DummyErr> {
        Ok(raw)
    }
}

impl SchemaRule<i32> for GeneratorOutsideSchemaRule {
    fn schema() -> Schema {
        Schema::try_interval(IntScalarKind::Integer, Some(1), Some(2)).expect("valid")
    }
}

impl ArbitraryRule<i32> for GeneratorOutsideSchemaRule {
    type Strategy = BoxedStrategy<i32>;

    fn arbitrary_strategy() -> Self::Strategy {
        Just(99).boxed()
    }
}

#[test]
#[should_panic(expected = "schema boundary mismatch")]
fn boundary_matrix_catches_runtime_vs_schema_disagreement() {
    assert_int_boundary_matrix::<i32, DisagreeingIntRule>();
}

#[test]
#[should_panic(expected = "assert_schema_boundary_matrix was vacuous")]
fn boundary_matrix_rejects_vacuous_extractor() {
    assert_schema_boundary_matrix::<i32, Within<1, 5>, _, _>(
        |v| SchemaProbe::int(i128::from(*v)),
        |_| None,
    );
}

#[test]
#[should_panic(expected = "prop_schema_cross_check failed")]
fn schema_cross_check_catches_mismatch() {
    prop_schema_cross_check::<i32, DisagreeingIntRule, _, _>(Just(10), |v| {
        SchemaProbe::int(i128::from(*v))
    });
}

#[test]
#[should_panic(expected = "prop_schema_cross_check failed")]
fn schema_cross_check_catches_non_idempotent_canon() {
    prop_schema_cross_check::<i32, NonIdempotentRule, _, _>(Just(5), |v| {
        SchemaProbe::int(i128::from(*v))
    });
}

#[test]
#[should_panic(expected = "prop_schema_cross_check failed")]
fn schema_cross_check_catches_canon_outside_schema() {
    prop_schema_cross_check::<i32, CanonOutsideSchemaRule, _, _>(Just(5), |v| {
        SchemaProbe::int(i128::from(*v))
    });
}

#[test]
#[should_panic(expected = "prop_rule_schema_cross_check generator check failed")]
fn rule_schema_cross_check_catches_rejected_generator_sample() {
    prop_rule_schema_cross_check::<i32, DisagreeingIntRule, _, _>(Just(1), |v| {
        SchemaProbe::int(i128::from(*v))
    });
}

#[test]
#[should_panic(expected = "prop_rule_schema_cross_check generator check failed")]
fn rule_schema_cross_check_catches_generator_outside_schema() {
    prop_rule_schema_cross_check::<i32, GeneratorOutsideSchemaRule, _, _>(Just(1), |v| {
        SchemaProbe::int(i128::from(*v))
    });
}

struct VacuousIntervalStrRule;

impl SpecRule<String> for VacuousIntervalStrRule {
    type Error = DummyErr;
}

impl Rule<String> for VacuousIntervalStrRule {
    fn refine(raw: String) -> Result<String, DummyErr> {
        Ok(raw)
    }
}

impl SchemaRule<String> for VacuousIntervalStrRule {
    fn schema() -> Schema {
        Schema::try_interval(IntScalarKind::Integer, Some(0), Some(1)).expect("valid")
    }
}

struct DisagreeingStrRule;

impl SpecRule<String> for DisagreeingStrRule {
    type Error = DummyErr;
}

impl Rule<String> for DisagreeingStrRule {
    fn refine(_raw: String) -> Result<String, DummyErr> {
        Err(DummyErr)
    }
}

impl SchemaRule<String> for DisagreeingStrRule {
    fn schema() -> Schema {
        <LenChars<1, 4> as SchemaRule<String>>::schema()
    }
}

impl ArbitraryRule<String> for DisagreeingStrRule {
    type Strategy = BoxedStrategy<String>;

    fn arbitrary_strategy() -> Self::Strategy {
        Just(String::from("a")).boxed()
    }
}

struct VacuousRegexCollRule;

impl SpecRule<Vec<i32>> for VacuousRegexCollRule {
    type Error = DummyErr;
}

impl Rule<Vec<i32>> for VacuousRegexCollRule {
    fn refine(raw: Vec<i32>) -> Result<Vec<i32>, DummyErr> {
        Ok(raw)
    }
}

impl SchemaRule<Vec<i32>> for VacuousRegexCollRule {
    fn schema() -> Schema {
        Schema::regex("opaque")
    }
}

struct DisagreeingCollRule;

impl SpecRule<Vec<i32>> for DisagreeingCollRule {
    type Error = DummyErr;
}

impl Rule<Vec<i32>> for DisagreeingCollRule {
    fn refine(_raw: Vec<i32>) -> Result<Vec<i32>, DummyErr> {
        Err(DummyErr)
    }
}

impl SchemaRule<Vec<i32>> for DisagreeingCollRule {
    fn schema() -> Schema {
        <LenItems<1, 4> as SchemaRule<Vec<i32>>>::schema()
    }
}

#[test]
#[should_panic(expected = "assert_string_boundary_matrix was vacuous")]
fn string_boundary_matrix_rejects_vacuous_schema() {
    assert_string_boundary_matrix::<VacuousIntervalStrRule>();
}

#[test]
#[should_panic(expected = "string boundary mismatch")]
fn string_boundary_matrix_catches_runtime_vs_schema_disagreement() {
    assert_string_boundary_matrix::<DisagreeingStrRule>();
}

#[test]
#[should_panic(expected = "string boundary mismatch")]
fn prop_string_schema_cross_check_catches_failing_rule() {
    prop_string_schema_cross_check::<DisagreeingStrRule>();
}

#[test]
#[should_panic(expected = "assert_collection_boundary_matrix was vacuous")]
fn collection_boundary_matrix_rejects_vacuous_schema() {
    assert_collection_boundary_matrix::<i32, VacuousRegexCollRule, _, _>(
        |i| i32::try_from(i).expect("small"),
        |v| SchemaProbe::int(i128::from(*v)),
    );
}

#[test]
#[should_panic(expected = "collection boundary mismatch")]
fn collection_boundary_matrix_catches_runtime_vs_schema_disagreement() {
    assert_collection_boundary_matrix::<i32, DisagreeingCollRule, _, _>(
        |i| i32::try_from(i).expect("small"),
        |v| SchemaProbe::int(i128::from(*v)),
    );
}

#[cfg(feature = "regex")]
#[expect(
    clippy::needless_raw_strings,
    reason = "regex patterns stay raw strings so adding a backslash escape never silently changes meaning"
)]
mod regex_oracle_tests {
    use super::*;
    use crate::boundary::pattern::{Pattern, PatternError, RegexPattern};
    use crate::composition::{AndLift, ErrorLift};
    use crate::define_pattern;
    use crate::primitive::string::StringError;

    define_pattern!(Digits = r"[0-9]+");
    define_pattern!(UpperLetters = r"^[A-Z]+$");
    define_pattern!(UninhabitedWordBoundary = r"\b\B");

    struct MalformedUnclosed;
    impl RegexPattern for MalformedUnclosed {
        const PATTERN: &'static str = "(";
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum DigitsLenError {
        Pattern(PatternError),
        Len(StringError),
    }

    impl Model for DigitsLenError {
        type M = Self;
    }

    impl StableModel for DigitsLenError {}

    struct LiftPattern;
    impl ErrorLift<PatternError, DigitsLenError> for LiftPattern {
        fn lift(err: PatternError) -> DigitsLenError {
            DigitsLenError::Pattern(err)
        }
    }

    struct LiftLen;
    impl ErrorLift<StringError, DigitsLenError> for LiftLen {
        fn lift(err: StringError) -> DigitsLenError {
            DigitsLenError::Len(err)
        }
    }

    type Digits3To8 = AndLift<Digits, LiftPattern, LenChars<3, 8>, LiftLen, DigitsLenError>;

    #[test]
    fn regex_schema_denotes_and_oracles_agree_with_pattern() {
        let digits_schema = <Digits as SchemaRule<String>>::schema();
        assert!(schema_denotes(
            &digits_schema,
            &SchemaProbe::Str(String::from("12345")),
        ));
        assert!(!schema_denotes(
            &digits_schema,
            &SchemaProbe::Str(String::from("12a45")),
        ));
        assert!(!schema_denotes(
            &digits_schema,
            &SchemaProbe::Str(String::from("123\n456")),
        ));
        assert!(!schema_denotes(&digits_schema, &SchemaProbe::int(123)));
        assert!(!schema_denotes(
            &digits_schema,
            &SchemaProbe::decimal(123, 0),
        ));
        assert!(!schema_denotes(
            &digits_schema,
            &SchemaProbe::Float(NonNanCanonicalF64::try_new(1.5).expect("finite")),
        ));
        assert!(!schema_denotes(
            &digits_schema,
            &SchemaProbe::Collection(vec![SchemaProbe::Str(String::from("123"))]),
        ));

        assert_string_boundary_matrix::<Digits>();
        assert_string_boundary_matrix::<UpperLetters>();
        assert_string_boundary_matrix::<UninhabitedWordBoundary>();
        assert_string_boundary_matrix::<Pattern<MalformedUnclosed>>();
        assert_string_boundary_matrix::<Trim<Digits>>();
        prop_string_schema_cross_check::<Digits>();
        prop_string_schema_cross_check::<Digits3To8>();
        prop_schema_cross_check::<String, Trim<Digits>, _, _>(any::<String>(), |s| {
            SchemaProbe::Str(s.clone())
        });

        let mut upper_probes = Vec::new();
        collect_string_probes(
            &<UpperLetters as SchemaRule<String>>::schema(),
            &mut upper_probes,
        );
        assert!(upper_probes.contains(&String::new()));
        assert!(upper_probes.contains(&String::from("a")));
        assert!(upper_probes.contains(&String::from("0")));
        assert!(upper_probes.contains(&String::from("a\nb")));
        assert!(
            upper_probes.iter().any(|s| schema_denotes(
                &<UpperLetters as SchemaRule<String>>::schema(),
                &SchemaProbe::Str(s.clone()),
            )),
            "collect_string_probes must include a matching witness for generatable regexes",
        );
    }
}
