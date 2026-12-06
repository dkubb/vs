#![no_main]

use arbitrary::Unstructured;
use chrono::{DateTime, NaiveDate, Utc};
use core::time::Duration;
use libfuzzer_sys::fuzz_target;
use proptest::strategy::Strategy;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use rust_decimal::Decimal;
use vs_core::primitive::float_bits::NonNanCanonicalF64;
use vs_core::{
    AllItems, ArbitraryRule, CharRange, CharSet, DATETIME_MAX_SECS, DATETIME_MIN_SECS,
    DATETIME_TICKS_PER_SECOND, DECIMAL_MAX_MANTISSA, DECIMAL_MIN_MANTISSA, DURATION_MAX_NANOS,
    DateAtLeast, DateTimeAtLeast, DecimalPositive, Distinct, DurationAtLeast, Finite, IdentityKey,
    IntScalarKind, LenBound, LenItems, LenUnit, Morphism, NAIVE_DATE_MAX_DAYS, NAIVE_DATE_MIN_DAYS,
    NonEmpty, Refined, Schema, SchemaProbe, SchemaView, SizeProfile, Sorted, Within, char_pred,
    define_pattern, schema_denotes, strategy_from_char_set,
};

#[allow(dead_code, unused_imports, unused_variables, clippy::all)]
mod pattern_anchors {
    include!(concat!(env!("OUT_DIR"), "/pattern_anchors.rs"));
}

define_pattern!(PatAnchored = r"^[A-Za-z][A-Za-z0-9_]*$");
define_pattern!(PatExact = r"\A[a-z]+\z");
define_pattern!(PatEscapedDollar = r"[0-9]+\$");
define_pattern!(PatEvenDollar = r"a\\$");
define_pattern!(PatEscapedZ = r"foo\\z");
define_pattern!(PatEvenZ = r"foo\\\z");
define_pattern!(PatAlt = r"http|https");
define_pattern!(PatMultiline = r"(?m)^abc$");
define_pattern!(PatExtended = "(?x)x #tail\n");

fn gen_char(u: &mut Unstructured<'_>) -> Option<char> {
    // Mix boundary scalars (ASCII, whitespace, surrogate edges, multi-byte UTF-8, MAX)
    // with arbitrary valid Unicode scalars.
    let mode = u.int_in_range(0u8..=7).ok()?;
    match mode {
        0 => u
            .choose(&[
                '\0', '\t', '\n', '\r', ' ', '0', '9', 'A', 'Z', 'a', 'z', '~', '\x7f',
            ])
            .ok()
            .copied(),
        1 => u
            .choose(&[
                '\u{0080}',
                '\u{00A0}',
                '\u{07FF}',
                '\u{0800}',
                '\u{D7FF}',
                '\u{E000}',
                '\u{FFFF}',
                '\u{10000}',
                char::MAX,
            ])
            .ok()
            .copied(),
        2 => char::from_u32(u.int_in_range(0x20u32..=0x7Eu32).ok()?),
        _ => u.arbitrary::<char>().ok(),
    }
}

fn gen_char_set(u: &mut Unstructured<'_>) -> Option<CharSet> {
    let count = usize::from(u.int_in_range(1u8..=5).ok()?);
    let mut ranges = Vec::with_capacity(count);
    for _ in 0..count {
        let a = gen_char(u)?;
        let b = gen_char(u)?;
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        if let Ok(r) = CharRange::try_new(lo, hi) {
            ranges.push(r);
        }
    }
    CharSet::from_ranges(&ranges)
}

fn gen_len_bound(u: &mut Unstructured<'_>, small: bool) -> Option<LenBound> {
    if small {
        let a = usize::from(u.int_in_range(0u8..=12).ok()?);
        let b = usize::from(u.int_in_range(0u8..=16).ok()?);
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        LenBound::try_new(lo, hi).ok()
    } else {
        match u.int_in_range(0u8..=4).ok()? {
            0 => Some(LenBound::unbounded()),
            1 => Some(LenBound::exact(usize::from(u.int_in_range(0u8..=8).ok()?))),
            2 => Some(LenBound::up_to(usize::from(u.int_in_range(0u8..=12).ok()?))),
            _ => {
                let a = usize::from(u.int_in_range(0u8..=16).ok()?);
                let b = if u.ratio(1, 4).unwrap_or(false) {
                    usize::MAX
                } else {
                    usize::from(u.int_in_range(0u8..=24).ok()?)
                };
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                LenBound::try_new(lo, hi).ok()
            }
        }
    }
}

fn gen_size_profile(u: &mut Unstructured<'_>) -> Option<SizeProfile> {
    match u.int_in_range(0u8..=3).ok()? {
        0 => Some(SizeProfile::FULL_BOUNDARY),
        1 => Some(SizeProfile::small_valid(usize::from(
            u.int_in_range(0u8..=12).ok()?,
        ))),
        _ => {
            let a = usize::from(u.int_in_range(0u8..=8).ok()?);
            let b = usize::from(u.int_in_range(0u8..=12).ok()?);
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            SizeProfile::try_bounded(lo, hi).ok()
        }
    }
}

fn gen_int_scalar_kind(u: &mut Unstructured<'_>) -> Option<IntScalarKind> {
    match u.int_in_range(0u8..=4).ok()? {
        0 => Some(IntScalarKind::Integer),
        1 => Some(IntScalarKind::Duration),
        2 => Some(IntScalarKind::Date),
        3 => Some(IntScalarKind::DateTime),
        _ => Some(IntScalarKind::Decimal {
            scale: u.int_in_range(0u8..=6).ok()?,
        }),
    }
}

fn gen_int_bound_for_kind(
    u: &mut Unstructured<'_>,
    kind: IntScalarKind,
    inhabited: bool,
) -> Option<Option<i128>> {
    if !inhabited {
        return gen_int_bound(u);
    }
    let (dom_min, dom_max): (i128, i128) = match kind {
        IntScalarKind::Integer => (i128::from(i64::MIN), i128::from(i64::MAX)),
        IntScalarKind::Duration => (0, DURATION_MAX_NANOS as i128),
        IntScalarKind::Date => (
            i128::from(NAIVE_DATE_MIN_DAYS),
            i128::from(NAIVE_DATE_MAX_DAYS),
        ),
        IntScalarKind::DateTime => {
            let secs = match u.int_in_range(0u8..=4).ok()? {
                0 => return Some(None),
                1 => DATETIME_MIN_SECS,
                2 => DATETIME_MAX_SECS,
                3 => u.int_in_range(-1000i64..=1000i64).ok()?,
                _ => u.int_in_range(DATETIME_MIN_SECS..=DATETIME_MAX_SECS).ok()?,
            };
            return Some(Some(i128::from(secs) * DATETIME_TICKS_PER_SECOND));
        }
        IntScalarKind::Decimal { .. } => (DECIMAL_MIN_MANTISSA, DECIMAL_MAX_MANTISSA),
    };
    match u.int_in_range(0u8..=4).ok()? {
        0 => Some(None),
        1 => Some(Some(dom_min)),
        2 => Some(Some(dom_max)),
        3 => {
            let small_lo = dom_min.max(-1000);
            let small_hi = dom_max.min(1000);
            if small_lo <= small_hi {
                Some(Some(u.int_in_range(small_lo..=small_hi).ok()?))
            } else {
                Some(Some(u.int_in_range(dom_min..=dom_max).ok()?))
            }
        }
        _ => Some(Some(u.int_in_range(dom_min..=dom_max).ok()?)),
    }
}

fn gen_int_bound(u: &mut Unstructured<'_>) -> Option<Option<i128>> {
    match u.int_in_range(0u8..=5).ok()? {
        0 => Some(None),
        1 => Some(Some(i128::from(u.int_in_range(-20i16..=20).ok()?))),
        2 => Some(Some(i128::from(
            u.int_in_range(-100_000i32..=100_000).ok()?,
        ))),
        3 => u
            .choose(&[
                i128::MIN,
                i128::MAX,
                i64::MIN as i128,
                i64::MAX as i128,
                0,
                -1,
                1,
            ])
            .ok()
            .copied()
            .map(Some),
        _ => Some(Some(u.arbitrary::<i128>().ok()?)),
    }
}

fn gen_float_bound(u: &mut Unstructured<'_>) -> Option<Option<f64>> {
    match u.int_in_range(0u8..=5).ok()? {
        0 => Some(None),
        1 => u
            .choose(&[
                f64::NEG_INFINITY,
                -100.5,
                -1.0,
                -0.0,
                0.0,
                1.0,
                100.5,
                f64::INFINITY,
            ])
            .ok()
            .copied()
            .map(Some),
        2 => Some(Some(f64::from(u.int_in_range(-50i16..=50).ok()?) / 4.0)),
        _ => {
            let f = u.arbitrary::<f64>().ok()?;
            if f.is_nan() {
                Some(None)
            } else {
                Some(Some(f))
            }
        }
    }
}

fn gen_schema(u: &mut Unstructured<'_>, depth: u8, small: bool) -> Option<Schema> {
    let max_variant = if depth == 0 { 5u8 } else { 8u8 };
    match u.int_in_range(0u8..=max_variant).ok()? {
        0 => Some(Schema::empty()),
        1 => {
            let kind = gen_int_scalar_kind(u)?;
            let a = gen_int_bound_for_kind(u, kind, small)?;
            let b = gen_int_bound_for_kind(u, kind, small)?;
            let (lo, hi) = match (a, b) {
                (Some(x), Some(y)) if x > y => (Some(y), Some(x)),
                other => other,
            };
            Schema::try_interval(kind, lo, hi).ok()
        }
        2 => {
            let a = gen_float_bound(u)?;
            let b = gen_float_bound(u)?;
            let (lo, hi) = match (a, b) {
                (Some(x), Some(y)) if x > y => (Some(y), Some(x)),
                other => other,
            };
            Schema::try_float_interval(lo, hi).ok()
        }
        3 => {
            let len = gen_len_bound(u, small)?;
            let unit = if u.arbitrary::<bool>().ok()? {
                LenUnit::Chars
            } else {
                LenUnit::Bytes
            };
            let alphabet = gen_char_set(u)?;
            let first = if u.arbitrary::<bool>().ok()? {
                Some(gen_char_set(u)?)
            } else {
                None
            };
            Some(Schema::string(len, unit, alphabet, first))
        }
        4 => {
            let count = usize::from(u.int_in_range(1u8..=5).ok()?);
            let mut labels = Vec::with_capacity(count);
            for _ in 0..count {
                let s = *u
                    .choose(&["", "a", "ab", "b", "foo", "bar", "FOO", " a ", "α"])
                    .ok()?;
                labels.push(s.to_string());
            }
            Schema::try_enumerated(labels).ok()
        }
        5 => {
            let len = gen_len_bound(u, small)?;
            let element = if depth > 0 && u.arbitrary::<bool>().ok()? {
                Some(gen_schema(u, depth - 1, small)?)
            } else {
                None
            };
            let sorted = u.arbitrary::<bool>().ok()?;
            let unique = u.arbitrary::<bool>().ok()?;
            Some(Schema::collection(len, element, sorted, unique))
        }
        6 => {
            let morphism = match u.int_in_range(0u8..=2).ok()? {
                0 => Morphism::Trim,
                1 => Morphism::AsciiLowercase,
                _ => Morphism::AsciiUppercase,
            };
            let inner = gen_schema(u, depth - 1, small)?;
            Some(Schema::canonicalized(morphism, inner))
        }
        7 => {
            let a = gen_schema(u, depth - 1, small)?;
            let b = gen_schema(u, depth - 1, small)?;
            Some(Schema::union_pair(a, b))
        }
        _ => {
            let a = gen_schema(u, depth - 1, small)?;
            let b = gen_schema(u, depth - 1, small)?;
            Some(Schema::intersect(a, b))
        }
    }
}

fn make_runner(seed: [u8; 32]) -> TestRunner {
    TestRunner::new_with_rng(
        Config {
            max_local_rejects: 0,
            max_global_rejects: 0,
            failure_persistence: None,
            ..Config::default()
        },
        TestRng::from_seed(RngAlgorithm::ChaCha, &seed),
    )
}

fn check_charset_laws(u: &mut Unstructured<'_>, seed: [u8; 32]) {
    let Some(a) = gen_char_set(u) else { return };
    let Some(b) = gen_char_set(u) else { return };
    let Some(c) = gen_char_set(u) else { return };

    // Union laws: idempotence, commutativity, associativity, monotonicity.
    assert_eq!(a.union(&a), a, "CharSet::union not idempotent");
    let ab_u = a.union(&b);
    let ba_u = b.union(&a);
    assert_eq!(ab_u, ba_u, "CharSet::union not commutative");
    assert_eq!(
        ab_u.union(&c),
        a.union(&b.union(&c)),
        "CharSet::union not associative"
    );
    assert!(a.is_subset_of(&ab_u));
    assert!(b.is_subset_of(&ab_u));

    // Intersection laws: idempotence, commutativity, associativity, subset.
    assert_eq!(
        a.intersection(&a),
        Some(a.clone()),
        "CharSet::intersection not idempotent"
    );
    let ab_i = a.intersection(&b);
    let ba_i = b.intersection(&a);
    assert_eq!(ab_i, ba_i, "CharSet::intersection not commutative");
    let lhs_i = ab_i.as_ref().and_then(|s| s.intersection(&c));
    let rhs_i = b.intersection(&c).and_then(|s| a.intersection(&s));
    assert_eq!(lhs_i, rhs_i, "CharSet::intersection not associative");
    if let Some(inter) = &ab_i {
        assert!(inter.is_subset_of(&a));
        assert!(inter.is_subset_of(&b));
    }

    // Difference laws: self-diff empty, disjoint from b, partition (a \ b) U (a ∩ b) == a.
    assert_eq!(
        a.difference(&a),
        None,
        "CharSet::difference(a, a) must be None"
    );
    let diff = a.difference(&b);
    if let Some(d) = &diff {
        assert_eq!(d.intersection(&b), None, "(a \\ b) ∩ b must be empty");
        assert!(d.is_subset_of(&a));
    }
    let recon = match (&diff, &ab_i) {
        (Some(d), Some(i)) => Some(d.union(i)),
        (Some(d), None) => Some(d.clone()),
        (None, Some(i)) => Some(i.clone()),
        (None, None) => None,
    };
    assert_eq!(recon, Some(a.clone()), "(a \\ b) U (a ∩ b) != a");

    // Complement & complement_sample laws.
    match a.complement_sample() {
        Some(ch) => {
            assert!(!a.contains(ch), "complement_sample must not be in set");
            if let Some(prev) = char_pred(ch) {
                assert!(
                    a.contains(prev),
                    "complement_sample must be least non-member"
                );
            }
            let comp = a
                .complement()
                .expect("complement must be Some when sample exists");
            assert!(comp.contains(ch));
            assert_eq!(a.intersection(&comp), None);
            assert_eq!(a.union(&comp), CharSet::full());
            assert_eq!(comp.complement(), Some(a.clone()));
        }
        None => {
            assert_eq!(a, CharSet::full());
            assert_eq!(a.complement(), None);
        }
    }

    // Proptest strategy for CharSet: 0 local rejects, every sample contained in `a`.
    let strat = strategy_from_char_set(&a);
    let mut runner = make_runner(seed);
    for _ in 0..4 {
        let tree = strat
            .new_tree(&mut runner)
            .expect("strategy_from_char_set must hit 0 local rejects");
        let ch = tree.current();
        assert!(a.contains(ch), "generated char {ch:?} not in CharSet {a}");
    }
}

fn has_unrepresentable_decimal_pair(schema: &Schema) -> bool {
    match schema.view() {
        SchemaView::Intersection(branches) => {
            let mut dec_count = 0usize;
            for branch in branches.as_slice() {
                if matches!(
                    branch.view(),
                    SchemaView::Interval(vs_core::ScalarInterval::Int(iv))
                        if matches!(iv.kind(), IntScalarKind::Decimal { .. })
                ) {
                    dec_count += 1;
                }
                if has_unrepresentable_decimal_pair(branch) {
                    return true;
                }
            }
            dec_count >= 2
        }
        SchemaView::Union(branches) => branches
            .as_slice()
            .iter()
            .any(has_unrepresentable_decimal_pair),
        SchemaView::Collection {
            element: Some(el), ..
        } => has_unrepresentable_decimal_pair(el),
        SchemaView::Canonicalized { inner, .. } => has_unrepresentable_decimal_pair(inner),
        _ => false,
    }
}

fn collect_decimal_probes(schema: &Schema, probes: &mut Vec<SchemaProbe>) {
    match schema.view() {
        SchemaView::Interval(vs_core::ScalarInterval::Int(iv)) => {
            if let IntScalarKind::Decimal { scale } = iv.kind() {
                if let Some(lo) = iv.lo() {
                    probes.push(SchemaProbe::decimal(lo, scale));
                    if let Some(m) = lo.checked_sub(1) {
                        probes.push(SchemaProbe::decimal(m, scale));
                    }
                    if let Some(p) = lo.checked_add(1) {
                        probes.push(SchemaProbe::decimal(p, scale));
                    }
                }
                if let Some(hi) = iv.hi() {
                    probes.push(SchemaProbe::decimal(hi, scale));
                    if let Some(m) = hi.checked_sub(1) {
                        probes.push(SchemaProbe::decimal(m, scale));
                    }
                    if let Some(p) = hi.checked_add(1) {
                        probes.push(SchemaProbe::decimal(p, scale));
                    }
                }
            }
        }
        SchemaView::Intersection(branches) | SchemaView::Union(branches) => {
            for b in branches.as_slice() {
                collect_decimal_probes(b, probes);
            }
        }
        SchemaView::Collection {
            element: Some(el), ..
        } => collect_decimal_probes(el, probes),
        SchemaView::Canonicalized { inner, .. } => collect_decimal_probes(inner, probes),
        _ => {}
    }
}

fn check_schema_algebra(u: &mut Unstructured<'_>) {
    let Some(a) = gen_schema(u, 2, false) else {
        return;
    };
    let Some(b) = gen_schema(u, 2, false) else {
        return;
    };
    let Some(c) = gen_schema(u, 2, false) else {
        return;
    };

    // Idempotence
    assert_eq!(
        Schema::intersect(a.clone(), a.clone()),
        a,
        "Schema::intersect not idempotent on {a:?}"
    );
    assert_eq!(
        Schema::union_pair(a.clone(), a.clone()),
        a,
        "Schema::union_pair not idempotent on {a:?}"
    );

    // Commutativity
    let ab_i = Schema::intersect(a.clone(), b.clone());
    let ba_i = Schema::intersect(b.clone(), a.clone());
    assert_eq!(
        ab_i, ba_i,
        "Schema::intersect not commutative:\n  a = {a:?}\n  b = {b:?}\n  a&b = {ab_i:?}\n  b&a = {ba_i:?}"
    );

    let ab_u = Schema::union_pair(a.clone(), b.clone());
    let ba_u = Schema::union_pair(b.clone(), a.clone());
    assert_eq!(
        ab_u, ba_u,
        "Schema::union_pair not commutative:\n  a = {a:?}\n  b = {b:?}\n  a|b = {ab_u:?}\n  b|a = {ba_u:?}"
    );

    // Associativity: exact structural equality everywhere except when BOTH sides contain
    // a genuinely unrepresentable cross-scale `Decimal` `i128`-overflow intersection
    // (where two redundant outer endpoints can differ syntactically while denoting the
    // exact same mathematical interval, verified via `schema_denotes` over all probes).
    let lhs_i = Schema::intersect(ab_i, c.clone());
    let rhs_i = Schema::intersect(a.clone(), Schema::intersect(b.clone(), c.clone()));
    if lhs_i != rhs_i {
        assert!(
            has_unrepresentable_decimal_pair(&lhs_i) && has_unrepresentable_decimal_pair(&rhs_i),
            "Schema::intersect not associative:\n  a = {a:?}\n  b = {b:?}\n  c = {c:?}\n  (a&b)&c = {lhs_i:?}\n  a&(b&c) = {rhs_i:?}"
        );
        let mut probes = vec![
            SchemaProbe::decimal(0, 0),
            SchemaProbe::decimal(1, 0),
            SchemaProbe::decimal(-1, 0),
            SchemaProbe::decimal(i128::MIN, 0),
            SchemaProbe::decimal(i128::MAX, 0),
        ];
        collect_decimal_probes(&a, &mut probes);
        collect_decimal_probes(&b, &mut probes);
        collect_decimal_probes(&c, &mut probes);
        for probe in &probes {
            assert_eq!(
                schema_denotes(&lhs_i, probe),
                schema_denotes(&rhs_i, probe),
                "Schema::intersect denotational associativity mismatch on probe {probe:?}"
            );
        }
    }

    let lhs_u = Schema::union_pair(ab_u, c.clone());
    let rhs_u = Schema::union_pair(a.clone(), Schema::union_pair(b.clone(), c.clone()));
    assert_eq!(
        lhs_u, rhs_u,
        "Schema::union_pair not associative:\n  a = {a:?}\n  b = {b:?}\n  c = {c:?}\n  (a|b)|c = {lhs_u:?}\n  a|(b|c) = {rhs_u:?}"
    );

    // Empty identity / annihilator
    assert_eq!(
        Schema::intersect(a.clone(), Schema::empty()),
        Schema::empty()
    );
    assert_eq!(Schema::union_pair(a.clone(), Schema::empty()), a);
}

fn utf8_widths_present(set: &CharSet) -> [bool; 5] {
    let mut present = [false; 5];
    let bands = [
        (1usize, '\u{0000}', '\u{007F}'),
        (2usize, '\u{0080}', '\u{07FF}'),
        (3usize, '\u{0800}', '\u{FFFF}'),
        (4usize, '\u{10000}', char::MAX),
    ];
    for (w, lo, hi) in bands {
        if let Ok(r) = CharRange::try_new(lo, hi)
            && set.intersection(&CharSet::from_range(r)).is_some()
        {
            present[w] = true;
        }
    }
    present
}

fn str_bounds_inhabited(
    c_lo: usize,
    c_hi: usize,
    b_lo: usize,
    b_hi: usize,
    alphabet: &CharSet,
    first: Option<&CharSet>,
) -> bool {
    if c_lo == 0 && b_lo == 0 {
        return true;
    }
    if c_hi == 0 || b_hi == 0 {
        return false;
    }
    let eff_first = match first {
        Some(f) => match f.intersection(alphabet) {
            Some(inter) => inter,
            None => return false,
        },
        None => alphabet.clone(),
    };
    let head_w = utf8_widths_present(&eff_first);
    let tail_w = utf8_widths_present(alphabet);
    let cap_b = b_hi.min(64);
    if b_lo > cap_b {
        return true;
    }
    let cap_c = c_hi.min(cap_b);
    if c_lo > cap_c {
        return false;
    }
    // DP: dp[bytes] = set of reachable char counts (up to cap_c)
    let mut reachable = vec![vec![false; cap_b + 1]; cap_c + 1];
    for w in 1..=4 {
        if head_w[w] && w <= cap_b && 1 <= cap_c {
            reachable[1][w] = true;
        }
    }
    for c in 1..cap_c {
        for b in 1..=cap_b {
            if !reachable[c][b] {
                continue;
            }
            for w in 1..=4 {
                if tail_w[w] && b + w <= cap_b {
                    reachable[c + 1][b + w] = true;
                }
            }
        }
    }
    for c in c_lo.max(1)..=cap_c {
        for b in b_lo.max(1)..=cap_b {
            if reachable[c][b] {
                return true;
            }
        }
    }
    false
}

fn is_str_schema_inhabited(schema: &Schema) -> bool {
    match schema.view() {
        SchemaView::Str {
            len,
            unit,
            alphabet,
            first,
        } => match unit {
            LenUnit::Chars => true,
            LenUnit::Bytes => {
                str_bounds_inhabited(0, usize::MAX, *len.lo(), *len.hi(), alphabet, first)
            }
        },
        SchemaView::Intersection(branches) => {
            if let [a, b] = branches.as_slice() {
                let pair = match (a.view(), b.view()) {
                    (
                        SchemaView::Str {
                            len: c_len,
                            unit: LenUnit::Chars,
                            alphabet: a1,
                            first: f1,
                        },
                        SchemaView::Str {
                            len: b_len,
                            unit: LenUnit::Bytes,
                            alphabet: a2,
                            first: f2,
                        },
                    )
                    | (
                        SchemaView::Str {
                            len: b_len,
                            unit: LenUnit::Bytes,
                            alphabet: a2,
                            first: f2,
                        },
                        SchemaView::Str {
                            len: c_len,
                            unit: LenUnit::Chars,
                            alphabet: a1,
                            first: f1,
                        },
                    ) => Some((c_len, b_len, a1, a2, f1, f2)),
                    _ => None,
                };
                if let Some((c_len, b_len, a1, a2, f1, f2)) = pair {
                    let Some(alpha) = a1.intersection(a2) else {
                        return *c_len.lo() == 0 && *b_len.lo() == 0;
                    };
                    let merged_first = match (f1, f2) {
                        (None, None) => None,
                        (Some(f), None) | (None, Some(f)) => f.intersection(&alpha),
                        (Some(l), Some(r)) => {
                            l.intersection(r).and_then(|c| c.intersection(&alpha))
                        }
                    };
                    if (f1.is_some() || f2.is_some()) && merged_first.is_none() {
                        return *c_len.lo() == 0 && *b_len.lo() == 0;
                    }
                    return str_bounds_inhabited(
                        *c_len.lo(),
                        *c_len.hi(),
                        *b_len.lo(),
                        *b_len.hi(),
                        &alpha,
                        merged_first.as_ref(),
                    );
                }
            }
            true
        }
        _ => true,
    }
}

fn check_fused_strategies(u: &mut Unstructured<'_>, seed: [u8; 32]) {
    let Some(schema) = gen_schema(u, 2, true) else {
        return;
    };
    let Some(profile) = gen_size_profile(u) else {
        return;
    };
    let mut runner = make_runner(seed);

    // Integer fused strategy
    if let Some(strat) =
        <Within<0, 10> as ArbitraryRule<i64>>::strategy_from_fused_schema(&schema, profile)
    {
        for _ in 0..3 {
            let v = strat
                .new_tree(&mut runner)
                .expect("int strategy_from_fused_schema must have 0 rejects")
                .current();
            assert!(
                schema_denotes(&schema, &SchemaProbe::int(i128::from(v))),
                "int sample {v} rejected by schema {schema:?}"
            );
        }
    }

    // Float fused strategy
    if let Some(strat) =
        <Finite as ArbitraryRule<f64>>::strategy_from_fused_schema(&schema, profile)
    {
        for _ in 0..3 {
            let v = strat
                .new_tree(&mut runner)
                .expect("float strategy_from_fused_schema must have 0 rejects")
                .current();
            let canon = NonNanCanonicalF64::try_new(v).expect("float strategy emitted NaN");
            assert!(
                schema_denotes(&schema, &SchemaProbe::Float(canon)),
                "float sample {v} rejected by schema {schema:?}"
            );
        }
    }

    // String fused strategy (only on inhabited schemas; uninhabited LenBytes
    // schemas intentionally panic loudly per VS-SCH-02).
    if is_str_schema_inhabited(&schema)
        && let Some(strat) =
            <NonEmpty as ArbitraryRule<String>>::strategy_from_fused_schema(&schema, profile)
    {
        for _ in 0..3 {
            let s = strat
                .new_tree(&mut runner)
                .expect("string strategy_from_fused_schema must have 0 rejects")
                .current();
            assert!(
                schema_denotes(&schema, &SchemaProbe::Str(s.clone())),
                "string sample {s:?} rejected by schema {schema:?}"
            );
        }
    }

    // Plain / element / sorted / distinct collection fused strategies
    if let Some(strat) =
        <LenItems<0, 12> as ArbitraryRule<Vec<i32>>>::strategy_from_fused_schema(&schema, profile)
    {
        for _ in 0..2 {
            let v = strat
                .new_tree(&mut runner)
                .expect("LenItems strategy_from_fused_schema must have 0 rejects")
                .current();
            let probe = SchemaProbe::Collection(
                v.iter().map(|&x| SchemaProbe::int(i128::from(x))).collect(),
            );
            assert!(
                schema_denotes(&schema, &probe),
                "LenItems sample {v:?} rejected by schema {schema:?}"
            );
        }
    }

    if let Some(strat) =
        <AllItems<Within<-100, 100>> as ArbitraryRule<Vec<i64>>>::strategy_from_fused_schema(
            &schema, profile,
        )
    {
        for _ in 0..2 {
            let v = strat
                .new_tree(&mut runner)
                .expect("AllItems strategy_from_fused_schema must have 0 rejects")
                .current();
            let probe = SchemaProbe::Collection(
                v.iter().map(|&x| SchemaProbe::int(i128::from(x))).collect(),
            );
            assert!(
                schema_denotes(&schema, &probe),
                "AllItems sample {v:?} rejected by schema {schema:?}"
            );
        }
    }

    if let Some(strat) =
        <Distinct as ArbitraryRule<Vec<i64>>>::strategy_from_fused_schema(&schema, profile)
    {
        for _ in 0..2 {
            let v = strat
                .new_tree(&mut runner)
                .expect("Distinct strategy_from_fused_schema must have 0 rejects")
                .current();
            let probe = SchemaProbe::Collection(
                v.iter().map(|&x| SchemaProbe::int(i128::from(x))).collect(),
            );
            assert!(
                schema_denotes(&schema, &probe),
                "Distinct sample {v:?} rejected by schema {schema:?}"
            );
        }
    }

    if let Some(strat) =
        <Sorted<IdentityKey> as ArbitraryRule<Vec<i64>>>::strategy_from_fused_schema(
            &schema, profile,
        )
    {
        for _ in 0..2 {
            let v = strat
                .new_tree(&mut runner)
                .expect("Sorted strategy_from_fused_schema must have 0 rejects")
                .current();
            let probe = SchemaProbe::Collection(
                v.iter().map(|&x| SchemaProbe::int(i128::from(x))).collect(),
            );
            assert!(
                schema_denotes(&schema, &probe),
                "Sorted sample {v:?} rejected by schema {schema:?}"
            );
        }
    }

    // Duration / Date / DateTime / Decimal fused strategies
    if let Some(strat) = <DurationAtLeast<0> as ArbitraryRule<Duration>>::strategy_from_fused_schema(
        &schema, profile,
    ) {
        let d = strat
            .new_tree(&mut runner)
            .expect("Duration strategy_from_fused_schema must have 0 rejects")
            .current();
        assert!(schema_denotes(
            &schema,
            &SchemaProbe::duration_nanos(d.as_nanos() as i128)
        ));
    }
    if let Some(strat) =
        <DateAtLeast<0> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(&schema, profile)
    {
        let _ = strat
            .new_tree(&mut runner)
            .expect("Date strategy_from_fused_schema must have 0 rejects")
            .current();
    }
    if let Some(strat) =
        <DateTimeAtLeast<0> as ArbitraryRule<DateTime<Utc>>>::strategy_from_fused_schema(
            &schema, profile,
        )
    {
        let _ = strat
            .new_tree(&mut runner)
            .expect("DateTime strategy_from_fused_schema must have 0 rejects")
            .current();
    }
    if let Some(strat) =
        <DecimalPositive as ArbitraryRule<Decimal>>::strategy_from_fused_schema(&schema, profile)
    {
        let d = strat
            .new_tree(&mut runner)
            .expect("Decimal strategy_from_fused_schema must have 0 rejects")
            .current();
        assert!(schema_denotes(
            &schema,
            &SchemaProbe::decimal(d.mantissa(), d.scale() as u8)
        ));
    }
}

fn check_strip_outer_anchors_and_patterns(raw: &[u8]) {
    let Ok(s) = core::str::from_utf8(raw) else {
        return;
    };

    // 1. Live `strip_outer_anchors` from `boundary/pattern.rs`: never panics, valid UTF-8 subslice,
    //    exact leading anchor and trailing backslash-parity invariants.
    let stripped = pattern_anchors::strip_outer_anchors(s);
    let base_ptr = s.as_ptr() as usize;
    let strip_ptr = stripped.as_ptr() as usize;
    assert!(strip_ptr >= base_ptr && strip_ptr <= base_ptr + s.len());
    let start = strip_ptr - base_ptr;
    let end = start + stripped.len();
    assert!(end <= s.len());
    assert!(s.is_char_boundary(start));
    assert!(s.is_char_boundary(end));
    assert_eq!(&s[start..end], stripped);

    let expected_start = if s.starts_with('^') {
        1
    } else if s.starts_with(r"\A") {
        2
    } else {
        0
    };
    assert_eq!(start, expected_start, "leading anchor mismatch on {s:?}");

    let rem = &s[expected_start..];
    let expected_end = if let Some(prefix) = rem.strip_suffix('$') {
        let bs = prefix.bytes().rev().take_while(|&b| b == b'\\').count();
        if bs % 2 == 0 { s.len() - 1 } else { s.len() }
    } else if let Some(prefix) = rem.strip_suffix(r"\z") {
        let bs = prefix.bytes().rev().take_while(|&b| b == b'\\').count();
        if bs % 2 == 0 { s.len() - 2 } else { s.len() }
    } else {
        s.len()
    };
    assert_eq!(
        end, expected_end,
        "trailing anchor parity mismatch on {s:?}"
    );

    // 2. Pattern<P> refinement never panics on arbitrary UTF-8 strings.
    let _ = Refined::<&str, PatAnchored>::try_new(s);
    let _ = Refined::<&str, PatExact>::try_new(s);
    let _ = Refined::<&str, PatEscapedDollar>::try_new(s);
    let _ = Refined::<&str, PatEvenDollar>::try_new(s);
    let _ = Refined::<&str, PatEscapedZ>::try_new(s);
    let _ = Refined::<&str, PatEvenZ>::try_new(s);
    let _ = Refined::<&str, PatAlt>::try_new(s);
    let _ = Refined::<&str, PatMultiline>::try_new(s);
    let _ = Refined::<&str, PatExtended>::try_new(s);
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() {
        return;
    }
    let selector = data[0];
    let payload = &data[1..];
    let mut seed = [0u8; 32];
    for (i, b) in payload.iter().take(32).enumerate() {
        seed[i] = *b;
    }

    match selector & 3 {
        0 => {
            let mut u = Unstructured::new(payload);
            check_schema_algebra(&mut u);
        }
        1 => {
            let mut u = Unstructured::new(payload);
            check_charset_laws(&mut u, seed);
        }
        2 => {
            let mut u = Unstructured::new(payload);
            check_fused_strategies(&mut u, seed);
        }
        _ => {
            check_strip_outer_anchors_and_patterns(payload);
        }
    }
});
