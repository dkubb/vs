//! Layer 4 property-testing harness, boundary matrices, and schema cross-check
//! oracles (`ARC-TEST-01`, `VS-SCH-02`, `VS-TEST-01`, `VS-TCB-01`).
//!
//! Re-exported as `vs_core::testing` (and `vs::testing`) under
//! `#[cfg(feature = "proptest")]`.
//!
//! Provides:
//!
//! - [`prop_total`]: asserts a function never panics across generated inputs;
//! - [`prop_image_refines`]: asserts every image `f(x)` lands in `R`'s
//!   admissible set via [`Refined::try_new`];
//! - [`SchemaProbe`] and [`schema_denotes`]: runtime evaluator matching Layer 2
//!   `SpecSchema::denotes` over [`SchemaView`];
//! - [`assert_schema_boundary_matrix`], [`assert_int_boundary_matrix`],
//!   [`assert_string_boundary_matrix`], and
//!   [`assert_collection_boundary_matrix`]: schema-derived boundary probes
//!   verifying runtime `Rule::refine` agrees with [`schema_denotes`] at every
//!   representable edge;
//! - [`prop_schema_cross_check`], [`prop_rule_schema_cross_check`], and
//!   [`prop_string_schema_cross_check`]: property-level runtime-vs-schema
//!   cross-check oracles verifying carried-set equivalence and idempotence.

use crate::algebra::char_set::CharSet;
use crate::algebra::len_bound::LenBound;
use crate::algebra::schema::{
    IntScalarKind, LenUnit, Morphism, ScalarInterval, Schema, SchemaRule, SchemaValue, SchemaView,
};
use crate::boundary::proptest::ArbitraryRule;
use crate::kernel::carrier::Refined;
use crate::kernel::traits::{Rule, StableModel};
use crate::primitive::float_bits::NonNanCanonicalF64;
use crate::primitive::numeric::Numeric;
use crate::primitive::pure_engines::ScaledDecimal;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;
use proptest::arbitrary::any;
use proptest::strategy::Strategy;
use proptest::test_runner::{TestCaseError, TestRunner};

/// Practical maximum string length materialized during boundary-matrix probing.
const MATRIX_STR_LEN_CAP: usize = 256;

/// Practical maximum collection length materialized during boundary-matrix
/// probing.
const MATRIX_COLL_LEN_CAP: usize = 64;

/// Runtime value probe evaluated against a canonical Layer 2 [`Schema`]
/// (`ARC-TEST-01`).
///
/// `PartialEq` and `Eq` compare structural representation (matching Layer 2
/// `SpecSchemaValue` equality used by `Collection { unique: true }`), whereas
/// `PartialOrd` and `Ord` are deliberately omitted because
/// [`SchemaProbe::Decimal`] follows cross-scale rational ordering (`1.00` and
/// `1.0` are equivalent in order despite being structurally distinct).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SchemaProbe {
    /// Integer-regime scalar tagged by its [`IntScalarKind`].
    Int {
        /// Regime tag (`Integer`, `Duration`, `Date`, `DateTime`).
        kind: IntScalarKind,
        /// Raw scalar value in `kind`'s units.
        value: i128,
    },
    /// Fixed-point decimal scalar (`mantissa * 10^(-scale)`).
    Decimal {
        /// Signed unscaled decimal mantissa.
        mantissa: i128,
        /// Fractional scale (digits after the decimal point).
        scale: u8,
    },
    /// Canonical non-NaN IEEE-754 `f64` value.
    Float(NonNanCanonicalF64),
    /// UTF-8 string value.
    Str(String),
    /// Homogeneous collection of nested probe values.
    Collection(Vec<Self>),
}

impl SchemaProbe {
    /// Construct an [`IntScalarKind::Integer`] scalar probe.
    #[inline]
    #[must_use]
    pub const fn int(value: i128) -> Self {
        Self::Int {
            kind: IntScalarKind::Integer,
            value,
        }
    }

    /// Construct an [`IntScalarKind::Duration`] nanosecond probe.
    #[inline]
    #[must_use]
    pub const fn duration_nanos(nanos: i128) -> Self {
        Self::Int {
            kind: IntScalarKind::Duration,
            value: nanos,
        }
    }

    /// Construct a [`SchemaProbe::Decimal`] probe (`mantissa * 10^(-scale)`).
    #[inline]
    #[must_use]
    pub const fn decimal(mantissa: i128, scale: u8) -> Self {
        Self::Decimal { mantissa, scale }
    }
}

/// Discriminant rank for [`SchemaProbe`] matching Layer 2 `spec_schema_val_rank`.
#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
const fn schema_probe_rank(probe: &SchemaProbe) -> u8 {
    match probe {
        SchemaProbe::Int {
            kind: IntScalarKind::Integer,
            value: _,
        } => 0,
        SchemaProbe::Int {
            kind: IntScalarKind::Duration,
            value: _,
        } => 1,
        SchemaProbe::Int {
            kind: IntScalarKind::Date,
            value: _,
        } => 2,
        SchemaProbe::Int {
            kind: IntScalarKind::DateTime,
            value: _,
        } => 3,
        SchemaProbe::Decimal {
            mantissa: _,
            scale: _,
        } => 4,
        SchemaProbe::Float(_) => 5,
        SchemaProbe::Str(_) => 6,
        SchemaProbe::Collection(_) => 7,
    }
}

/// Strict lexicographical ordering on probe slices mirroring Layer 2
/// `spec_schema_val_seq_lt`.
fn schema_probe_seq_lt(a: &[SchemaProbe], b: &[SchemaProbe]) -> bool {
    for (x, y) in a.iter().zip(b.iter()) {
        if x != y {
            return schema_probe_lt(x, y);
        }
    }
    a.len() < b.len()
}

/// Strict mathematical ordering on [`SchemaProbe`] mirroring Layer 2
/// `spec_schema_val_lt`: cross-variant rank order, signed scalar order per
/// [`IntScalarKind`], overflow-free cross-scale rational order on
/// [`SchemaProbe::Decimal`] via verified [`ScaledDecimal::cmp_value`],
/// canonical total order on [`SchemaProbe::Float`], UTF-8 lexicographical order
/// on [`SchemaProbe::Str`], and recursive elementwise order on
/// [`SchemaProbe::Collection`].
fn schema_probe_lt(a: &SchemaProbe, b: &SchemaProbe) -> bool {
    match (a, b) {
        (SchemaProbe::Int { kind: k1, value: x }, SchemaProbe::Int { kind: k2, value: y })
            if k1 == k2 =>
        {
            x < y
        }
        (
            SchemaProbe::Decimal {
                mantissa: m1,
                scale: s1,
            },
            SchemaProbe::Decimal {
                mantissa: m2,
                scale: s2,
            },
        ) => {
            ScaledDecimal::new(*m1, u32::from(*s1))
                .cmp_value(ScaledDecimal::new(*m2, u32::from(*s2)))
                == Ordering::Less
        }
        (SchemaProbe::Float(x), SchemaProbe::Float(y)) => x < y,
        (SchemaProbe::Str(x), SchemaProbe::Str(y)) => x < y,
        (SchemaProbe::Collection(xs), SchemaProbe::Collection(ys)) => schema_probe_seq_lt(xs, ys),
        _ => schema_probe_rank(a).cmp(&schema_probe_rank(b)) == Ordering::Less,
    }
}

fn is_morphism_fixed_point(morphism: Morphism, s: &str) -> bool {
    match morphism {
        Morphism::Trim => s.trim() == s,
        Morphism::AsciiLowercase => s.bytes().all(|b| !b.is_ascii_uppercase()),
        Morphism::AsciiUppercase => s.bytes().all(|b| !b.is_ascii_lowercase()),
    }
}

fn schema_denotes_interval(iv: ScalarInterval, probe: &SchemaProbe) -> bool {
    match (iv, probe) {
        (ScalarInterval::Int(iv), SchemaProbe::Int { kind, value }) => {
            iv.kind() == *kind && iv.contains_raw(*value)
        }
        (ScalarInterval::Decimal(dv), SchemaProbe::Decimal { mantissa, scale }) => {
            dv.contains_scaled(*mantissa, *scale)
        }
        (ScalarInterval::Float(fv), SchemaProbe::Float(value)) => fv.contains(*value),
        _ => false,
    }
}

#[cfg(feature = "regex")]
#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn schema_denotes_regex(pattern: &'static str, probe: &SchemaProbe) -> bool {
    match probe {
        SchemaProbe::Str(s) => crate::boundary::pattern::matches_anchored_pattern(pattern, s),
        SchemaProbe::Int { kind: _, value: _ }
        | SchemaProbe::Decimal {
            mantissa: _,
            scale: _,
        }
        | SchemaProbe::Float(_)
        | SchemaProbe::Collection(_) => false,
    }
}

#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn schema_denotes_collection(
    len: LenBound,
    element: Option<&Schema>,
    sorted: bool,
    unique: bool,
    probe: &SchemaProbe,
) -> bool {
    match probe {
        SchemaProbe::Collection(items) => {
            if !len.contains(items.len()) {
                return false;
            }
            if let Some(el_schema) = element
                && !items.iter().all(|item| schema_denotes(el_schema, item))
            {
                return false;
            }
            if sorted
                && items
                    .iter()
                    .zip(items.iter().skip(1))
                    .any(|(a, b)| schema_probe_lt(b, a))
            {
                return false;
            }
            if unique {
                for (idx, a) in items.iter().enumerate() {
                    let next_idx = idx.checked_add(1).unwrap_or(items.len());
                    if items.iter().skip(next_idx).any(|b| a == b) {
                        return false;
                    }
                }
            }
            true
        }
        SchemaProbe::Int { kind: _, value: _ }
        | SchemaProbe::Decimal {
            mantissa: _,
            scale: _,
        }
        | SchemaProbe::Float(_)
        | SchemaProbe::Str(_) => false,
    }
}

/// Evaluate whether `schema` denotes `probe` at runtime, mirroring Layer 2's
/// `SpecSchema::denotes` (`ARC-TEST-01`, `VS-SCH-01`).
///
/// Under `#[cfg(feature = "regex")]`, `SchemaView::Regex(pattern)` evaluates
/// `SchemaProbe::Str(s)` through Layer 4's exact standalone + anchored
/// `\A(?:pattern)\z` matcher (matching `Pattern::refine` 1:1) and returns
/// `false` for non-`Str` probes. Without the `regex` feature, `Pattern<P>` and
/// `Schema::try_regex` are not compiled and `SchemaView::Regex(_)` evaluates
/// to `false`.
#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
#[must_use]
pub fn schema_denotes(schema: &Schema, probe: &SchemaProbe) -> bool {
    match schema.view() {
        SchemaView::Empty => false,
        #[cfg(feature = "regex")]
        SchemaView::Regex(pattern) => schema_denotes_regex(pattern, probe),
        #[cfg(not(feature = "regex"))]
        SchemaView::Regex(_) => false,
        SchemaView::Interval(iv) => schema_denotes_interval(iv, probe),
        SchemaView::Str {
            len,
            unit,
            alphabet,
            first,
        } => match probe {
            SchemaProbe::Str(s) => {
                let measured = match unit {
                    LenUnit::Chars => s.chars().count(),
                    LenUnit::Bytes => s.len(),
                };
                len.contains(measured)
                    && s.chars().all(|c| alphabet.contains(c))
                    && first.is_none_or(|f| s.chars().next().is_none_or(|c| f.contains(c)))
            }
            SchemaProbe::Int { kind: _, value: _ }
            | SchemaProbe::Decimal {
                mantissa: _,
                scale: _,
            }
            | SchemaProbe::Float(_)
            | SchemaProbe::Collection(_) => false,
        },
        SchemaView::Enumerated(labels) => match probe {
            SchemaProbe::Str(s) => labels.contains(s),
            SchemaProbe::Int { kind: _, value: _ }
            | SchemaProbe::Decimal {
                mantissa: _,
                scale: _,
            }
            | SchemaProbe::Float(_)
            | SchemaProbe::Collection(_) => false,
        },
        SchemaView::Collection {
            len,
            element,
            sorted,
            unique,
        } => schema_denotes_collection(len, element, sorted, unique, probe),
        SchemaView::Union(branches) => branches
            .as_slice()
            .iter()
            .any(|branch| schema_denotes(branch, probe)),
        SchemaView::Intersection(branches) => branches
            .as_slice()
            .iter()
            .all(|branch| schema_denotes(branch, probe)),
        SchemaView::Canonicalized { morphism, inner } => match probe {
            SchemaProbe::Str(s) => {
                is_morphism_fixed_point(morphism, s) && schema_denotes(inner, probe)
            }
            SchemaProbe::Int { kind: _, value: _ }
            | SchemaProbe::Decimal {
                mantissa: _,
                scale: _,
            }
            | SchemaProbe::Float(_)
            | SchemaProbe::Collection(_) => false,
        },
    }
}

/// Assert that `f` is total (never panics) across generated samples from
/// `strategy` (`ARC-TEST-01`, `VS-TEST-01`).
///
/// # Panics
///
/// Panics if `proptest` observes a failure or panic while executing `f`.
pub fn prop_total<S, F, Out>(strategy: S, f: F)
where
    S: Strategy,
    S::Value: fmt::Debug,
    F: Fn(S::Value) -> Out,
{
    let mut runner = TestRunner::default();
    runner
        .run(&strategy, |input| {
            let _out = f(input);
            Ok(())
        })
        .expect("prop_total failed");
}

const fn as_debug<T: fmt::Debug>(val: &T) -> &dyn fmt::Debug {
    val
}

fn check_image_refines_outcome(err: Option<&dyn fmt::Debug>) -> Result<(), TestCaseError> {
    if let Some(err) = err {
        return Err(TestCaseError::fail(format!(
            "prop_image_refines rejected image: {err:?}",
        )));
    }
    Ok(())
}

/// Assert that `f(input)` always refines under `R` via [`Refined::try_new`]
/// across all samples drawn from `strategy` (`ARC-TEST-01`, `VS-TEST-01`).
///
/// # Panics
///
/// Panics with the shrunk counterexample if `f(input)` produces a value
/// rejected by `R`.
pub fn prop_image_refines<S, U, R, F>(strategy: S, f: F)
where
    S: Strategy,
    S::Value: fmt::Debug,
    U: StableModel + fmt::Debug,
    R: Rule<U>,
    R::Error: fmt::Debug,
    F: Fn(S::Value) -> U,
{
    let mut runner = TestRunner::default();
    runner
        .run(&strategy, |input| {
            let res = Refined::<U, R>::try_new(f(input));
            let err_ref = res.as_ref().err().map(as_debug);
            check_image_refines_outcome(err_ref)
        })
        .expect("prop_image_refines failed");
}

fn push_unique_probe(probes: &mut Vec<SchemaProbe>, probe: SchemaProbe) {
    if !probes.contains(&probe) {
        probes.push(probe);
    }
}

#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn collect_scalar_probes(schema: &Schema, out: &mut Vec<SchemaProbe>) {
    match schema.view() {
        SchemaView::Interval(ScalarInterval::Int(iv)) => {
            let kind = iv.kind();
            for bound in [iv.lo(), iv.hi()].into_iter().flatten() {
                if let Some(below) = bound.checked_sub(1) {
                    push_unique_probe(out, SchemaProbe::Int { kind, value: below });
                }
                push_unique_probe(out, SchemaProbe::Int { kind, value: bound });
                if let Some(above) = bound.checked_add(1) {
                    push_unique_probe(out, SchemaProbe::Int { kind, value: above });
                }
            }
            push_unique_probe(out, SchemaProbe::Int { kind, value: 0 });
        }
        SchemaView::Interval(ScalarInterval::Float(fv)) => {
            for bound in [fv.lo(), fv.hi()].into_iter().flatten() {
                let raw = bound.as_f64();
                let down = NonNanCanonicalF64::try_new(raw.next_down())
                    .expect("next_down of non-NaN f64 is non-NaN");
                let up = NonNanCanonicalF64::try_new(raw.next_up())
                    .expect("next_up of non-NaN f64 is non-NaN");
                push_unique_probe(out, SchemaProbe::Float(down));
                push_unique_probe(out, SchemaProbe::Float(bound));
                push_unique_probe(out, SchemaProbe::Float(up));
            }
            push_unique_probe(
                out,
                SchemaProbe::Float(NonNanCanonicalF64::try_new(0.0).expect("0.0 is finite")),
            );
        }
        SchemaView::Interval(ScalarInterval::Decimal(dv)) => {
            for bound in [dv.lo(), dv.hi()].into_iter().flatten() {
                let m = bound.mantissa();
                let s = bound.scale();
                if let Some(below) = m.checked_sub(1) {
                    push_unique_probe(out, SchemaProbe::decimal(below, s));
                }
                push_unique_probe(out, SchemaProbe::decimal(m, s));
                if let Some(above) = m.checked_add(1) {
                    push_unique_probe(out, SchemaProbe::decimal(above, s));
                }
            }
            push_unique_probe(out, SchemaProbe::decimal(0, 0));
        }
        SchemaView::Union(branches) | SchemaView::Intersection(branches) => {
            for branch in branches.as_slice() {
                collect_scalar_probes(branch, out);
            }
        }
        SchemaView::Empty
        | SchemaView::Str {
            len: _,
            unit: _,
            alphabet: _,
            first: _,
        }
        | SchemaView::Regex(_)
        | SchemaView::Enumerated(_)
        | SchemaView::Collection {
            len: _,
            element: _,
            sorted: _,
            unique: _,
        }
        | SchemaView::Canonicalized {
            morphism: _,
            inner: _,
        } => {}
    }
}

fn is_carried_by_rule<T, R>(candidate: &T) -> bool
where
    T: StableModel + Clone + PartialEq,
    R: Rule<T>,
{
    R::refine(candidate.clone()).is_ok_and(|out| out == *candidate)
}

/// Verify that `R::refine`'s carried set agrees with `R::schema()` across
/// every representable boundary probe derived from `R::schema()`
/// (`ARC-TEST-01`, `VS-SCH-01`).
///
/// `try_extract` maps a derived [`SchemaProbe`] into `Option<T>` (`None` when
/// the probe is not representable in `T`, such as `-1` for `u8`). Asserts at
/// least one boundary point was tested (non-vacuity).
///
/// # Panics
///
/// Panics if zero representable probes were tested or if any boundary probe
/// disagrees between `R::refine` and [`schema_denotes`].
pub fn assert_schema_boundary_matrix<T, R, Embed, Extract>(embed: Embed, try_extract: Extract)
where
    T: SchemaValue + Clone + PartialEq + fmt::Debug + 'static,
    R: Rule<T> + SchemaRule<T>,
    Embed: Fn(&T) -> SchemaProbe,
    Extract: Fn(&SchemaProbe) -> Option<T>,
{
    let schema = R::schema();
    let mut probes = Vec::new();
    collect_scalar_probes(&schema, &mut probes);

    let mut tested = false;
    for probe in &probes {
        if let Some(candidate) = try_extract(probe) {
            tested = true;
            let runtime_carried = is_carried_by_rule::<T, R>(&candidate);
            let schema_admits = schema_denotes(&schema, &embed(&candidate));
            assert_eq!(
                runtime_carried, schema_admits,
                "schema boundary mismatch for {candidate:?}: refine carried={runtime_carried}, schema={schema_admits} (schema={schema})",
            );
        }
    }
    assert!(
        tested,
        "assert_schema_boundary_matrix was vacuous for schema {schema}",
    );
}

/// Integer-carrier convenience wrapper around [`assert_schema_boundary_matrix`]
/// (`ARC-TEST-01`).
///
/// # Panics
///
/// Panics if the boundary matrix is vacuous or any boundary point disagrees.
#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn project_int_probe<T: Numeric>(probe: &SchemaProbe) -> Option<T> {
    match probe {
        SchemaProbe::Int {
            kind: IntScalarKind::Integer,
            value,
        } => T::from_i128(*value).ok(),
        SchemaProbe::Int { kind: _, value: _ }
        | SchemaProbe::Decimal {
            mantissa: _,
            scale: _,
        }
        | SchemaProbe::Float(_)
        | SchemaProbe::Str(_)
        | SchemaProbe::Collection(_) => None,
    }
}

/// Verify that a numeric rule's carried set agrees with `R::schema()` across
/// every derived integer interval boundary (`ARC-TEST-01`, `VS-SCH-01`).
///
/// # Panics
///
/// Panics if zero boundary probes were derived or if any probe disagrees
/// between `R::refine` and [`schema_denotes`].
pub fn assert_int_boundary_matrix<T, R>()
where
    T: Numeric + SchemaValue + Copy + PartialEq + fmt::Debug + 'static,
    R: Rule<T> + SchemaRule<T>,
{
    assert_schema_boundary_matrix::<T, R, _, _>(
        |v| SchemaProbe::int(v.to_i128()),
        project_int_probe::<T>,
    );
}

fn push_unique_str(out: &mut Vec<String>, candidate: String) {
    if !out.contains(&candidate) {
        out.push(candidate);
    }
}

fn build_str_of_len(target: usize, unit: LenUnit, good_head: char, good_body: char) -> String {
    if target == 0 {
        return String::new();
    }
    match unit {
        LenUnit::Chars => {
            let mut buf = String::with_capacity(target);
            buf.push(good_head);
            let rest = target.checked_sub(1).expect("target > 0");
            buf.extend(core::iter::repeat_n(good_body, rest));
            buf
        }
        LenUnit::Bytes => {
            let mut buf = String::with_capacity(target);
            if good_head.len_utf8() <= target {
                buf.push(good_head);
            }
            let rem = target.checked_sub(buf.len()).expect("buf.len() <= target");
            let count = rem
                .checked_div(good_body.len_utf8())
                .expect("UTF-8 char width >= 1");
            buf.extend(core::iter::repeat_n(good_body, count));
            buf
        }
    }
}

fn collect_str_node_probes(
    len: LenBound,
    unit: LenUnit,
    alphabet: &CharSet,
    first: Option<&CharSet>,
    out: &mut Vec<String>,
) {
    let good_body = *alphabet.first_range().lo();
    let good_head = first.map_or(good_body, |f| *f.first_range().lo());
    let lo = *len.lo();
    let hi = (*len.hi()).min(MATRIX_STR_LEN_CAP);
    let mut target_lens = Vec::new();
    if let Some(below) = lo.checked_sub(1) {
        target_lens.push(below);
    }
    target_lens.push(lo);
    if lo < hi {
        target_lens.push(lo.checked_add(1).expect("lo < MATRIX_STR_LEN_CAP"));
        target_lens.push(hi);
    }
    if *len.hi() < MATRIX_STR_LEN_CAP {
        target_lens.push((*len.hi()).checked_add(1).expect("hi < MATRIX_STR_LEN_CAP"));
    }
    for target in target_lens {
        push_unique_str(out, build_str_of_len(target, unit, good_head, good_body));
    }
    if let Some(bad_char) = alphabet.complement_sample() {
        let mut miss = String::new();
        if let Some(prefix_body) = lo.checked_sub(2) {
            miss.push(good_head);
            miss.extend(core::iter::repeat_n(good_body, prefix_body));
        }
        miss.push(bad_char);
        push_unique_str(out, miss);
    }
    if let Some(first_cs) = first {
        let bad_head = first_cs
            .complement_sample()
            .expect("canonical Str::first is a strict proper subset of alphabet");
        let mut miss = String::new();
        miss.push(bad_head);
        if let Some(tail) = lo.checked_sub(1) {
            miss.extend(core::iter::repeat_n(good_body, tail));
        }
        push_unique_str(out, miss);
    }
}

#[cfg(feature = "regex")]
fn collect_regex_probes(pattern: &'static str, out: &mut Vec<String>) {
    push_unique_str(out, String::new());
    push_unique_str(out, String::from("a"));
    push_unique_str(out, String::from("0"));
    push_unique_str(out, String::from("a\nb"));
    if let Some(sample) = crate::boundary::pattern::sample_regex_probe(pattern) {
        push_unique_str(out, sample);
    }
}

#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn collect_string_probes(schema: &Schema, out: &mut Vec<String>) {
    match schema.view() {
        SchemaView::Empty => {
            push_unique_str(out, String::new());
            push_unique_str(out, String::from("a"));
        }
        SchemaView::Str {
            len,
            unit,
            alphabet,
            first,
        } => {
            collect_str_node_probes(len, unit, alphabet, first, out);
        }
        #[cfg(feature = "regex")]
        SchemaView::Regex(pattern) => {
            collect_regex_probes(pattern, out);
        }
        SchemaView::Enumerated(labels) => {
            for label in labels.as_slice() {
                push_unique_str(out, label.clone());
            }
            let longest = labels
                .as_slice()
                .iter()
                .max_by_key(|s| s.len())
                .expect("Enumerated schema is non-empty");
            push_unique_str(out, format!("{longest}_miss"));
        }
        SchemaView::Canonicalized { morphism, inner } => {
            collect_string_probes(inner, out);
            match morphism {
                Morphism::Trim => {
                    push_unique_str(out, String::from(" a "));
                    push_unique_str(out, String::from("a "));
                    push_unique_str(out, String::from(" a"));
                }
                Morphism::AsciiLowercase => {
                    push_unique_str(out, String::from("A"));
                    push_unique_str(out, String::from("aB"));
                }
                Morphism::AsciiUppercase => {
                    push_unique_str(out, String::from("a"));
                    push_unique_str(out, String::from("Ab"));
                }
            }
        }
        SchemaView::Union(branches) | SchemaView::Intersection(branches) => {
            for branch in branches.as_slice() {
                collect_string_probes(branch, out);
            }
        }
        #[cfg(not(feature = "regex"))]
        SchemaView::Regex(_) => {}
        SchemaView::Interval(_)
        | SchemaView::Collection {
            len: _,
            element: _,
            sorted: _,
            unique: _,
        } => {}
    }
}

/// Verify that a `String` rule's carried set agrees with `R::schema()` across
/// derived length, alphabet, first-char, enumerated, and canonicaliser
/// boundaries (`ARC-TEST-01`, `VS-SCH-01`).
///
/// # Panics
///
/// Panics if zero boundary probes were derived or if any probe disagrees
/// between `R::refine` and [`schema_denotes`].
pub fn assert_string_boundary_matrix<R>()
where
    R: Rule<String> + SchemaRule<String>,
{
    let schema = R::schema();
    let mut probes = Vec::new();
    collect_string_probes(&schema, &mut probes);
    assert!(
        !probes.is_empty(),
        "assert_string_boundary_matrix was vacuous for schema {schema}",
    );
    for candidate in probes {
        let runtime_carried = is_carried_by_rule::<String, R>(&candidate);
        let schema_admits = schema_denotes(&schema, &SchemaProbe::Str(candidate.clone()));
        assert_eq!(
            runtime_carried, schema_admits,
            "string boundary mismatch for {candidate:?}: refine carried={runtime_carried}, schema={schema_admits} (schema={schema})",
        );
    }
}

#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn collect_collection_probes<T, Make>(schema: &Schema, make_element: &Make, out: &mut Vec<Vec<T>>)
where
    T: Clone,
    Make: Fn(usize) -> T,
{
    match schema.view() {
        SchemaView::Collection {
            len,
            element: _,
            sorted,
            unique,
        } => {
            let lo = *len.lo();
            let hi = (*len.hi()).min(MATRIX_COLL_LEN_CAP);
            let mut lens = Vec::new();
            if let Some(below) = lo.checked_sub(1) {
                lens.push(below);
            }
            lens.push(lo);
            if lo < hi {
                lens.push(lo.checked_add(1).expect("lo < MATRIX_COLL_LEN_CAP"));
                lens.push(hi);
            }
            if *len.hi() < MATRIX_COLL_LEN_CAP {
                lens.push(
                    (*len.hi())
                        .checked_add(1)
                        .expect("hi < MATRIX_COLL_LEN_CAP"),
                );
            }
            for target in lens {
                let items: Vec<T> = (0..target).map(make_element).collect();
                out.push(items);
            }
            if unique {
                let target = lo.clamp(2, MATRIX_COLL_LEN_CAP);
                let mut dup: Vec<T> = (0..target).map(make_element).collect();
                let first = dup.first().cloned().expect("target >= 2");
                *dup.get_mut(1).expect("target >= 2") = first;
                out.push(dup);
            }
            if sorted {
                let target = lo.clamp(2, MATRIX_COLL_LEN_CAP);
                let desc: Vec<T> = (0..target).rev().map(make_element).collect();
                out.push(desc);
            }
        }
        SchemaView::Union(branches) | SchemaView::Intersection(branches) => {
            for branch in branches.as_slice() {
                collect_collection_probes(branch, make_element, out);
            }
        }
        SchemaView::Empty
        | SchemaView::Interval(_)
        | SchemaView::Str {
            len: _,
            unit: _,
            alphabet: _,
            first: _,
        }
        | SchemaView::Regex(_)
        | SchemaView::Enumerated(_)
        | SchemaView::Canonicalized {
            morphism: _,
            inner: _,
        } => {}
    }
}

/// Verify that a `Vec<T>` rule's carried set agrees with `R::schema()` across
/// derived length, uniqueness, and ordering boundaries (`ARC-TEST-01`,
/// `VS-SCH-01`).
///
/// `make_element(i)` must produce strictly ascending, distinct elements valid
/// under any element rule carried by `R`.
///
/// # Panics
///
/// Panics if zero boundary probes were derived or if any probe disagrees
/// between `R::refine` and [`schema_denotes`].
pub fn assert_collection_boundary_matrix<T, R, Make, Embed>(
    make_element: Make,
    embed_element: Embed,
) where
    T: SchemaValue + Clone + PartialEq + fmt::Debug + 'static,
    R: Rule<Vec<T>> + SchemaRule<Vec<T>>,
    Make: Fn(usize) -> T,
    Embed: Fn(&T) -> SchemaProbe,
{
    let schema = R::schema();
    let mut probes = Vec::new();
    collect_collection_probes(&schema, &make_element, &mut probes);
    assert!(
        !probes.is_empty(),
        "assert_collection_boundary_matrix was vacuous for schema {schema}",
    );
    for candidate in probes {
        let runtime_carried = is_carried_by_rule::<Vec<T>, R>(&candidate);
        let probe = SchemaProbe::Collection(candidate.iter().map(&embed_element).collect());
        let schema_admits = schema_denotes(&schema, &probe);
        assert_eq!(
            runtime_carried, schema_admits,
            "collection boundary mismatch for {candidate:?}: refine carried={runtime_carried}, schema={schema_admits} (schema={schema})",
        );
    }
}

fn check_schema_cross_check_sample(
    schema: &Schema,
    raw_debug: &dyn fmt::Debug,
    runtime_carried: bool,
    schema_admits: bool,
    canon_check: Option<(&dyn fmt::Debug, bool, bool)>,
) -> Result<(), TestCaseError> {
    if runtime_carried != schema_admits {
        return Err(TestCaseError::fail(format!(
            "schema cross-check mismatch for {raw_debug:?}: refine carried={runtime_carried}, schema={schema_admits}",
        )));
    }
    if let Some((canon_debug, canon_denoted, canon_fixed)) = canon_check {
        if !canon_denoted {
            return Err(TestCaseError::fail(format!(
                "canonical output {canon_debug:?} not denoted by schema {schema}",
            )));
        }
        if !canon_fixed {
            return Err(TestCaseError::fail(format!(
                "canonical output {canon_debug:?} is not a fixed point of R::refine",
            )));
        }
    }
    Ok(())
}

/// Property-level cross-check oracle verifying runtime `R::refine` agrees with
/// [`schema_denotes`] across arbitrary raw inputs drawn from `strategy`
/// (`ARC-TEST-01`, `VS-SCH-01`).
///
/// For every generated `raw`:
/// 1. Carried-set membership (`R::refine(raw) == Ok(raw)`) equals
///    `schema_denotes(&R::schema(), &embed(&raw))`.
/// 2. Whenever `R::refine(raw)` returns `Ok(canon)`, `schema_denotes` accepts
///    `canon` AND `R::refine(canon) == Ok(canon)` (idempotence).
///
/// # Panics
///
/// Panics with the shrunk counterexample if runtime refinement and schema
/// denotation disagree.
pub fn prop_schema_cross_check<T, R, S, Embed>(strategy: S, embed: Embed)
where
    T: SchemaValue + Clone + PartialEq + fmt::Debug + 'static,
    R: Rule<T> + SchemaRule<T>,
    S: Strategy<Value = T>,
    Embed: Fn(&T) -> SchemaProbe,
{
    let schema = R::schema();
    let mut runner = TestRunner::default();
    runner
        .run(&strategy, |raw| {
            let outcome = R::refine(raw.clone());
            let runtime_carried = outcome.as_ref().is_ok_and(|out| *out == raw);
            let schema_admits = schema_denotes(&schema, &embed(&raw));
            let canon_check = outcome.as_ref().ok().map(|canon| {
                (
                    as_debug(canon),
                    schema_denotes(&schema, &embed(canon)),
                    is_carried_by_rule::<T, R>(canon),
                )
            });
            check_schema_cross_check_sample(
                &schema,
                &raw,
                runtime_carried,
                schema_admits,
                canon_check,
            )
        })
        .expect("prop_schema_cross_check failed");
}

fn check_rule_schema_sample(
    schema: &Schema,
    outcome: Result<(&dyn fmt::Debug, bool), &dyn fmt::Debug>,
) -> Result<(), TestCaseError> {
    match outcome {
        Err(err) => Err(TestCaseError::fail(format!(
            "ArbitraryRule sample rejected: {err:?}"
        ))),
        Ok((val, denoted)) => {
            if !denoted {
                return Err(TestCaseError::fail(format!(
                    "ArbitraryRule carried value {val:?} not denoted by schema {schema}",
                )));
            }
            Ok(())
        }
    }
}

/// Combined property-level cross-check oracle for rules implementing both
/// [`ArbitraryRule<T>`] and [`SchemaRule<T>`] (`ARC-TEST-01`).
///
/// Checks BOTH:
/// 1. Every sample from `R::arbitrary_strategy()` succeeds under
///    [`Refined::try_new`] and is denoted by `R::schema()`;
/// 2. Runtime `R::refine` agrees with `R::schema()` across `raw_strategy`.
///
/// # Panics
///
/// Panics if either generator soundness or runtime-vs-schema agreement fails.
pub fn prop_rule_schema_cross_check<T, R, S, Embed>(raw_strategy: S, embed: Embed)
where
    T: SchemaValue + Clone + PartialEq + fmt::Debug + 'static,
    R: ArbitraryRule<T> + SchemaRule<T> + 'static,
    R::Error: fmt::Debug,
    S: Strategy<Value = T>,
    Embed: Fn(&T) -> SchemaProbe,
{
    let schema = R::schema();
    let mut runner = TestRunner::default();
    runner
        .run(&R::arbitrary_strategy(), |sample| {
            let res = Refined::<T, R>::try_new(sample);
            let checked = res
                .as_ref()
                .map(|refined| {
                    (
                        as_debug(refined.as_inner()),
                        schema_denotes(&schema, &embed(refined.as_inner())),
                    )
                })
                .map_err(as_debug);
            check_rule_schema_sample(&schema, checked)
        })
        .expect("prop_rule_schema_cross_check generator check failed");

    prop_schema_cross_check::<T, R, S, Embed>(raw_strategy, embed);
}

/// String-rule convenience oracle combining [`assert_string_boundary_matrix`]
/// and [`prop_rule_schema_cross_check`] over `any::<String>()` (`ARC-TEST-01`).
///
/// # Panics
///
/// Panics if the boundary matrix, generator check, or raw-input cross-check
/// fails.
pub fn prop_string_schema_cross_check<R>()
where
    R: ArbitraryRule<String> + SchemaRule<String> + 'static,
    R::Error: fmt::Debug,
{
    assert_string_boundary_matrix::<R>();
    prop_rule_schema_cross_check::<String, R, _, _>(any::<String>(), |s| {
        SchemaProbe::Str(s.clone())
    });
}

#[cfg(test)]
#[path = "testing_tests.rs"]
mod tests;
