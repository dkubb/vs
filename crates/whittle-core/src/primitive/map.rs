//! Map primitive rules.
//!
//! Entry-count bounds and per-key / per-value refinement for
//! `BTreeMap<K, V>` — the bounded config/JSON map shape (HTTP
//! headers, per-key quotas, feature flags). One concrete carrier,
//! deliberately: this is the first map instance, not a general
//! collection abstraction. The `Vec<T>` analogues live in
//! [`crate::primitive::collection`].

use alloc::collections::BTreeMap;
use core::marker::PhantomData;

#[cfg(feature = "proptest")]
use crate::rule::ArbitraryRule;
#[cfg(feature = "serde")]
use crate::rule::Refined;
use crate::rule::{PureFilter, Rule};

/// Inclusive bound on the number of entries in a `BTreeMap<K, V>`:
/// `MIN <= len <= MAX`.
///
/// # Serde behaviour
///
/// With the `serde` feature,
/// `Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>` enforces the
/// bound **while** the map is deserialized: at most `MAX + 1`
/// distinct entries are ever held, and once the distinct entry
/// count exceeds `MAX` the remaining wire pairs are drained without
/// materializing keys or values, so a hostile payload costs O(MAX)
/// memory. Duplicate wire keys collapse last-wins, exactly as
/// `BTreeMap`'s own `Deserialize` impl does, and the bound is
/// enforced on the post-dedup ENTRY COUNT — never the wire pair
/// count — so a payload with many duplicate pairs but at most `MAX`
/// distinct keys is admitted identically on both paths. The type
/// layer thus bounds entry materialization itself; a
/// transport-level byte cap remains a separate layer doing its own
/// job.
///
/// Accept/reject behaviour is identical to constructing via
/// `try_new` — only the allocation profile and, in two streaming
/// corners, the rejection *diagnostic* differ (both in the
/// over-rejecting direction): (1) pairs past the exceeded bound are
/// only syntax-checked, so an over-long payload whose tail also
/// contains a value `V` would reject is reported as an entry-count
/// error rather than a decode error; (2) duplicate keys inside the
/// drained tail cannot be deduplicated without materializing them,
/// so the reported count is the distinct entries seen plus the
/// drained wire pairs, which may exceed the distinct-key count
/// `try_new` reports for the same payload. The payload is rejected
/// either way.
///
/// # Examples
///
/// ```
/// use std::collections::BTreeMap;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{LenEntries, MapError};
///
/// // Admit: entry count is within `1..=3`.
/// let ok: Refined<BTreeMap<&'static str, i32>, LenEntries<1, 3>>
///     = Refined::try_new(BTreeMap::from([("a", 1), ("b", 2)])).unwrap();
/// assert_eq!(ok.as_inner().len(), 2);
///
/// // Reject: empty map falls below `MIN = 1`.
/// let err = Refined::<BTreeMap<&'static str, i32>, LenEntries<1, 3>>::try_new(
///     BTreeMap::new(),
/// )
/// .unwrap_err();
/// assert_eq!(err, MapError::LenOutOfRange { actual: 0 });
/// ```
pub struct LenEntries<const MIN: usize, const MAX: usize>;

/// Every key in the map must satisfy the inner rule `R`.
///
/// `R` is REQUIRED to be a [`PureFilter`]: keys must be admitted or
/// rejected, never canonicalised. A canonicalising key rule could
/// map two distinct keys onto the same canonical key, colliding two
/// entries into one and silently dropping a value — the map's key
/// set must not change under refinement. Values are different:
/// canonicalising a value rewrites the entry in place without
/// touching the key set, so [`AllValues`] accepts canonicalising
/// rules while `AllKeys` makes the collision hazard unrepresentable
/// at compile time.
///
/// Rejections carry the offending key's *index in the map's
/// iteration order* — for `BTreeMap` that is ascending (sorted) key
/// order, NOT insertion order. An index is used because keys need
/// not be `Display`.
///
/// # Examples
///
/// ```
/// use std::collections::BTreeMap;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{AllKeys, MapError, NumericError, Within};
///
/// // Admit: every key is in `0..=100`.
/// let ok: Refined<BTreeMap<i32, &'static str>, AllKeys<Within<0, 100>>>
///     = Refined::try_new(BTreeMap::from([(0, "a"), (100, "b")])).unwrap();
/// assert_eq!(ok.as_inner().len(), 2);
///
/// // Reject: key `-7` is out of range. Sorted iteration order puts
/// // it at index 0 even though it was inserted last.
/// let err = Refined::<
///     BTreeMap<i32, &'static str>,
///     AllKeys<Within<0, 100>>,
/// >::try_new(BTreeMap::from([(5, "a"), (-7, "b")]))
/// .unwrap_err();
/// assert_eq!(
///     err,
///     MapError::BadKey {
///         index: 0,
///         source: NumericError::OutOfRange { value: -7 },
///     },
/// );
/// ```
///
/// A canonicalising key rule is rejected at compile time — `Trim`
/// is not a [`PureFilter`], and trimming could collide the distinct
/// keys `"a"` and `"a "`:
///
/// ```compile_fail
/// use std::collections::BTreeMap;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{AllKeys, NonEmpty};
/// use whittle_core::transform::Trim;
///
/// // error[E0277]: the trait bound `Trim<NonEmpty>: PureFilter`
/// // is not satisfied
/// let _ = Refined::<BTreeMap<String, i32>, AllKeys<Trim<NonEmpty>>>::try_new(
///     BTreeMap::new(),
/// );
/// ```
pub struct AllKeys<R>(PhantomData<R>);

/// Every value in the map must satisfy the inner rule `R`.
///
/// Values may be canonicalised: each value is threaded through
/// `R::refine` and the map is rebuilt with the refined values —
/// the same `And`-threading-correct posture as
/// [`AllItems`](crate::primitive::AllItems) over `Vec<T>` elements.
/// The key set is untouched, so no entries can collide (contrast
/// [`AllKeys`], which must forbid canonicalisation).
///
/// Rejections carry the offending entry's *index in the map's
/// iteration order* — for `BTreeMap` that is ascending (sorted) key
/// order, NOT insertion order. An index is used because keys need
/// not be `Display`.
///
/// # Examples
///
/// ```
/// use std::collections::BTreeMap;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{AllValues, MapError, NumericError, Within};
///
/// // Admit: every value is in `0..=100`.
/// let ok: Refined<BTreeMap<&'static str, i32>, AllValues<Within<0, 100>>>
///     = Refined::try_new(BTreeMap::from([("a", 0), ("b", 100)])).unwrap();
/// assert_eq!(ok.as_inner().len(), 2);
///
/// // Reject: the value under key "b" (sorted index 1) is out of
/// // range.
/// let err = Refined::<
///     BTreeMap<&'static str, i32>,
///     AllValues<Within<0, 100>>,
/// >::try_new(BTreeMap::from([("a", 50), ("b", 101)]))
/// .unwrap_err();
/// assert_eq!(
///     err,
///     MapError::BadValue {
///         index: 1,
///         source: NumericError::OutOfRange { value: 101 },
///     },
/// );
/// ```
///
/// Canonicalising value rules rewrite the stored value in place:
///
/// ```
/// use std::collections::BTreeMap;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{AllValues, NonEmpty};
/// use whittle_core::transform::Trim;
///
/// let ok: Refined<BTreeMap<&'static str, String>, AllValues<Trim<NonEmpty>>>
///     = Refined::try_new(BTreeMap::from([("k", "  x  ".to_string())]))
///         .unwrap();
/// assert_eq!(ok.as_inner().get("k").map(String::as_str), Some("x"));
/// ```
pub struct AllValues<R>(PhantomData<R>);

/// Errors common to every map primitive.
///
/// Invalid rule configurations (`LenEntries<MIN, MAX>` with
/// `MIN > MAX`) are rejected at compile time via
/// `const { assert!(...) }` blocks inside the affected
/// `Rule::refine` impls, so the corresponding error variant is
/// unrepresentable. Mirrors
/// [`CollectionError`](crate::primitive::CollectionError)'s
/// generic-default pattern: rules without an inner key (or value)
/// error leave the corresponding parameter at its
/// [`Infallible`](core::convert::Infallible) default.
#[derive(Debug, PartialEq, Eq)]
pub enum MapError<EK = core::convert::Infallible, EV = core::convert::Infallible> {
    /// Entry count not in the admissible range.
    LenOutOfRange {
        /// Observed entry count of the offending map.
        actual: usize,
    },

    /// `AllKeys<R>` rejected the key at the given index.
    BadKey {
        /// Position of the rejected key in the map's iteration
        /// order — for `BTreeMap` that is ascending (sorted) key
        /// order, not insertion order.
        index: usize,
        /// The inner rule's error.
        source: EK,
    },

    /// `AllValues<R>` rejected the value at the given index.
    BadValue {
        /// Position of the rejected entry in the map's iteration
        /// order — for `BTreeMap` that is ascending (sorted) key
        /// order, not insertion order.
        index: usize,
        /// The inner rule's error.
        source: EV,
    },
}

impl<EK, EV> core::fmt::Display for MapError<EK, EV>
where
    EK: core::fmt::Display,
    EV: core::fmt::Display,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::LenOutOfRange { actual } => {
                write!(f, "entry count {actual} not in admissible range")
            }
            Self::BadKey { index, source } => {
                write!(f, "key at index {index}: {source}")
            }
            Self::BadValue { index, source } => {
                write!(f, "value at index {index}: {source}")
            }
        }
    }
}

impl<EK, EV> core::error::Error for MapError<EK, EV>
where
    EK: core::error::Error + 'static,
    EV: core::error::Error + 'static,
{
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::BadKey { source, .. } => Some(source),
            Self::BadValue { source, .. } => Some(source),
            Self::LenOutOfRange { .. } => None,
        }
    }
}

impl<const MIN: usize, const MAX: usize> LenEntries<MIN, MAX> {
    /// Single source of the bound invariant: `MIN <= MAX`. Referenced
    /// from `Rule::refine`, the streaming deserialize hook, and
    /// `ArbitraryRule::arbitrary_strategy` via `const { Self::VALID }`.
    const VALID: () = assert!(MIN <= MAX, "LenEntries requires MIN <= MAX");

    /// Single determinant for the admissibility predicate
    /// `MIN <= len <= MAX`; used by both `Rule::refine` and the
    /// streaming deserialize visitor so the two paths cannot drift.
    /// Explicit comparisons because `RangeInclusive::contains` is
    /// not `const`.
    const fn admits(len: usize) -> bool {
        MIN <= len && len <= MAX
    }
}

impl<K, V, const MIN: usize, const MAX: usize> Rule<BTreeMap<K, V>> for LenEntries<MIN, MAX>
where
    K: 'static,
    V: 'static,
{
    type Error = MapError;

    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> Result<BTreeMap<K, V>, Self::Error> {
        const { Self::VALID };
        let actual = raw.len();
        if !Self::admits(actual) {
            return Err(MapError::LenOutOfRange { actual });
        }
        Ok(raw)
    }
}

impl<K, V, R> Rule<BTreeMap<K, V>> for AllKeys<R>
where
    K: Ord + 'static,
    V: 'static,
    R: Rule<K> + PureFilter,
{
    type Error = MapError<R::Error>;

    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> Result<BTreeMap<K, V>, Self::Error> {
        // Thread each key through `R::refine`. `R: PureFilter`
        // guarantees the refined key is bit-for-bit the input key,
        // so rebuilding the map preserves the exact key set and
        // entry count — two keys can never collide.
        let mut out: BTreeMap<K, V> = BTreeMap::new();
        for (index, (key, value)) in raw.into_iter().enumerate() {
            match R::refine(key) {
                Ok(refined) => {
                    out.insert(refined, value);
                }
                Err(source) => {
                    return Err(MapError::BadKey { index, source });
                }
            }
        }
        Ok(out)
    }
}

impl<K, V, R> Rule<BTreeMap<K, V>> for AllValues<R>
where
    K: Ord + 'static,
    V: 'static,
    R: Rule<V>,
{
    type Error = MapError<core::convert::Infallible, R::Error>;

    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> Result<BTreeMap<K, V>, Self::Error> {
        // Rebuild with each value's `R::refine` output — the same
        // canonicalisation posture as `AllItems` over `Vec<T>`
        // elements. Keys pass through untouched, so the key set
        // (and iteration order) is preserved exactly.
        let mut out: BTreeMap<K, V> = BTreeMap::new();
        for (index, (key, value)) in raw.into_iter().enumerate() {
            match R::refine(value) {
                Ok(refined) => {
                    out.insert(key, refined);
                }
                Err(source) => {
                    return Err(MapError::BadValue { index, source });
                }
            }
        }
        Ok(out)
    }
}

// ─── `PureFilter` impls. ──────────────────────────────────────────
//
// SOUNDNESS: `LenEntries` inspects only the entry count and returns
// the map unchanged on acceptance. `AllKeys<R>` already requires
// `R: PureFilter`, so its rebuild is the identity by construction.
// `AllValues<R>` rebuilds the map from each value's `R::refine`
// output, so it is the identity exactly when `R` is — the marker
// propagates through the operand bound.

impl<const MIN: usize, const MAX: usize> PureFilter for LenEntries<MIN, MAX> {}
impl<R: PureFilter> PureFilter for AllKeys<R> {}
impl<R: PureFilter> PureFilter for AllValues<R> {}

// ─── `SchemaRule`: honest absence. ────────────────────────────────
//
// The schema vocabulary's `Collection` node (length bound, ONE
// element schema, sorted/unique flags) describes a sequence of
// elements. A map's constraints are two-dimensional — a key schema
// and a value schema over paired entries — which that node cannot
// express without conflating keys and values into one element
// claim. Absence over a wrong claim: the map rules get schemas
// when a map-shaped node (entry-count bound + key schema + value
// schema) enters the vocabulary, not before.

// ─── Serde `DeserializeRule` impls. ───────────────────────────────
//
// `LenEntries<MIN, MAX>` overrides the hook to enforce its bound
// *while* the map is decoded (the `LenItems` precedent over
// `Vec<T>`): once the distinct entry count exceeds MAX the
// remaining wire pairs are drained without materializing keys or
// values, so a hostile million-pair payload costs O(MAX) memory
// before rejection.
//
// `AllKeys` / `AllValues` admit or reject on entry *content*, which
// requires the decoded entries, so they take the default
// parse-then-refine path. Their memory profile is bounded by
// composing a `LenEntries` on the left of an `And`, whose hook
// forwards to the first operand's streaming deserializer.

/// Streaming `MapAccess` visitor for
/// `Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>`.
///
/// Holds at most `MAX + 1` distinct entries; once the distinct
/// entry count exceeds `MAX` (rejection is then certain — no later
/// pair can lower a map's distinct count), the remainder of the map
/// is drained into [`serde::de::IgnoredAny`] pairs — counted, never
/// decoded as `K` / `V` — so the rejection reports the payload's
/// pair-derived total while memory stays O(MAX).
///
/// Every pair BEFORE that point is fully decoded, duplicates
/// included: a later pair may repeat an existing key, and last-wins
/// deduplication (the `BTreeMap::deserialize` semantics this
/// visitor must reproduce exactly) needs the pair's value. `MAX`
/// therefore bounds the map's memory, not the wire pair count the
/// decoder walks.
#[cfg(feature = "serde")]
struct LenEntriesMapVisitor<K, V, const MIN: usize, const MAX: usize>(PhantomData<fn() -> (K, V)>);

#[cfg(feature = "serde")]
impl<'de, K, V, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenEntriesMapVisitor<K, V, MIN, MAX>
where
    K: serde::Deserialize<'de> + Ord + 'static,
    V: serde::Deserialize<'de> + 'static,
{
    type Value = Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>;

    fn expecting(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // Mirror `BTreeMap<K, V>`'s own visitor so the
        // wrong-wire-shape diagnostic is identical to the
        // parse-then-refine path.
        formatter.write_str("a map")
    }

    fn visit_map<A>(self, mut access: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        // `MapAccess::size_hint` is deliberately ignored: `BTreeMap`
        // performs no capacity pre-allocation, so a forged hint has
        // nothing to drive (contrast `LenItems`, which must clamp
        // its `Vec` pre-allocation).
        let mut entries: BTreeMap<K, V> = BTreeMap::new();
        let mut drained: usize = 0;

        // Materialize pairs while the DISTINCT entry count stays
        // within MAX. `insert` is last-wins, matching
        // `BTreeMap::deserialize`, and the bound is checked on
        // `entries.len()` (post-dedup) — never the wire pair count —
        // so a duplicate-heavy payload with at most MAX distinct
        // keys is admitted identically on both paths.
        while let Some((key, value)) = access.next_entry::<K, V>()? {
            entries.insert(key, value);
            if entries.len() > MAX {
                // Rejection is now certain: no later pair can lower
                // the distinct count. Drain the remainder without
                // materializing `K` or `V`: `IgnoredAny` discards
                // each pair after syntax-checking it, so memory
                // stays O(MAX). Drained duplicates cannot be
                // deduplicated, so `actual` below is pair-derived —
                // the documented diagnostic skew.
                while access
                    .next_entry::<serde::de::IgnoredAny, serde::de::IgnoredAny>()?
                    .is_some()
                {
                    drained += 1;
                }
                break;
            }
        }

        let actual = entries.len() + drained;
        if !LenEntries::<MIN, MAX>::admits(actual) {
            // Same rejection the parse-then-refine path produces:
            // `LenEntries::refine`'s `MapError` rendered through
            // `serde::de::Error::custom`.
            let error: MapError = MapError::LenOutOfRange { actual };
            return Err(serde::de::Error::custom(error));
        }

        // SOUNDNESS: `LenEntries<MIN, MAX>`'s admissibility
        // predicate is exactly `MIN <= len <= MAX` over the distinct
        // entry count, and its `refine` is a pure predicate (returns
        // the input unchanged). The check above enforced that
        // predicate on `actual`, and `actual == entries.len()`
        // whenever it is in range (`drained` is non-zero only after
        // the count exceeded MAX, which the range check then
        // rejects). Re-running `refine` on `entries` would
        // re-evaluate the identical condition, so constructing the
        // carrier directly adds no admissible value the constructor
        // path would have rejected.
        Ok(Refined::from_inner(entries))
    }
}

#[cfg(feature = "serde")]
impl<'de, K, V, const MIN: usize, const MAX: usize> crate::DeserializeRule<'de, BTreeMap<K, V>>
    for LenEntries<MIN, MAX>
where
    K: serde::Deserialize<'de> + Ord + 'static,
    V: serde::Deserialize<'de> + 'static,
{
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        const { Self::VALID };
        deserializer.deserialize_map(LenEntriesMapVisitor::<K, V, MIN, MAX>(PhantomData))
    }
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[K, V, R] DeserializeRule<BTreeMap<K, V>> for AllKeys<R>
    where [K: Ord + 'static, V: 'static, R: Rule<K> + PureFilter]
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[K, V, R] DeserializeRule<BTreeMap<K, V>> for AllValues<R>
    where [K: Ord + 'static, V: 'static, R: Rule<V>]
}

// ─── `ArbitraryRule` impls. ───────────────────────────────────────
//
// Entry-count-bounded maps draw keys and values from their
// `Arbitrary` strategies through `proptest::collection::btree_map`,
// which guarantees the size range post-dedup. `AllKeys<R>` /
// `AllValues<R>` draw the constrained side from `R`'s
// `ArbitraryRule` strategy so every entry is admissible by
// construction (for `AllKeys` the `PureFilter` bound also
// guarantees the generated keys survive `refine` unchanged).

/// Cap on the number of entries generated when an admissible
/// entry-count upper bound is unbounded.
#[cfg(feature = "proptest")]
const MAP_ARBITRARY_MAX_LEN: usize = 32;

#[cfg(feature = "proptest")]
impl<K, V, const MIN: usize, const MAX: usize> ArbitraryRule<BTreeMap<K, V>>
    for LenEntries<MIN, MAX>
where
    K: proptest::arbitrary::Arbitrary + Ord + core::fmt::Debug + 'static,
    V: proptest::arbitrary::Arbitrary + core::fmt::Debug + 'static,
{
    type Strategy = proptest::strategy::BoxedStrategy<BTreeMap<K, V>>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        const { Self::VALID };
        // R-T3 edge bias: entry counts MIN and MAX at weight 1 each,
        // the full inclusive range at weight 8 (the `LenItems`
        // precedent). Only the COUNT is biased — keys and values
        // come from their `Arbitrary` strategies unchanged, so every
        // emitted map remains admissible.
        proptest::prop_oneof![
            1 => proptest::collection::btree_map(
                proptest::arbitrary::any::<K>(),
                proptest::arbitrary::any::<V>(),
                MIN..=MIN,
            ),
            1 => proptest::collection::btree_map(
                proptest::arbitrary::any::<K>(),
                proptest::arbitrary::any::<V>(),
                MAX..=MAX,
            ),
            8 => proptest::collection::btree_map(
                proptest::arbitrary::any::<K>(),
                proptest::arbitrary::any::<V>(),
                MIN..=MAX,
            ),
        ]
        .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<K, V, R> ArbitraryRule<BTreeMap<K, V>> for AllKeys<R>
where
    K: Ord + core::fmt::Debug + 'static,
    V: proptest::arbitrary::Arbitrary + core::fmt::Debug + 'static,
    R: ArbitraryRule<K> + PureFilter,
{
    type Strategy = proptest::strategy::BoxedStrategy<BTreeMap<K, V>>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        proptest::collection::btree_map(
            R::arbitrary_strategy(),
            proptest::arbitrary::any::<V>(),
            0_usize..=MAP_ARBITRARY_MAX_LEN,
        )
        .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<K, V, R> ArbitraryRule<BTreeMap<K, V>> for AllValues<R>
where
    K: proptest::arbitrary::Arbitrary + Ord + core::fmt::Debug + 'static,
    V: core::fmt::Debug + 'static,
    R: ArbitraryRule<V>,
{
    type Strategy = proptest::strategy::BoxedStrategy<BTreeMap<K, V>>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        proptest::collection::btree_map(
            proptest::arbitrary::any::<K>(),
            R::arbitrary_strategy(),
            0_usize..=MAP_ARBITRARY_MAX_LEN,
        )
        .boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::string::{String, ToString};

    use super::{AllKeys, AllValues, LenEntries, MapError};
    use crate::primitive::{NonEmpty, NumericError, Within};
    use crate::rule::Refined;
    use crate::transform::Trim;

    #[test]
    fn len_entries_inclusive_bounds() {
        let one: Refined<BTreeMap<i32, i32>, LenEntries<1, 3>> =
            Refined::try_new(BTreeMap::from([(1, 10)])).unwrap();
        assert_eq!(one.as_inner().len(), 1);
        let three: Refined<BTreeMap<i32, i32>, LenEntries<1, 3>> =
            Refined::try_new(BTreeMap::from([(1, 10), (2, 20), (3, 30)])).unwrap();
        assert_eq!(three.as_inner().len(), 3);
    }

    #[test]
    fn len_entries_rejects_below_min() {
        let result: Result<Refined<BTreeMap<i32, i32>, LenEntries<1, 3>>, _> =
            Refined::try_new(BTreeMap::new());
        assert_eq!(result.unwrap_err(), MapError::LenOutOfRange { actual: 0 });
    }

    #[test]
    fn len_entries_rejects_above_max() {
        let result: Result<Refined<BTreeMap<i32, i32>, LenEntries<1, 3>>, _> =
            Refined::try_new(BTreeMap::from([(1, 1), (2, 2), (3, 3), (4, 4)]));
        assert_eq!(result.unwrap_err(), MapError::LenOutOfRange { actual: 4 });
    }

    // LenEntries<MIN, MAX> with MIN > MAX is rejected at compile
    // time via `const { assert!(MIN <= MAX) }`, so no runtime test
    // of the inverted-bound shape can exist.

    // ─── AllKeys. ────────────────────────────────────────────────

    type PercentKeys = Refined<BTreeMap<i32, i32>, AllKeys<Within<0, 100>>>;

    #[test]
    fn all_keys_accepts_when_every_key_admissible() {
        let raw = BTreeMap::from([(0, 1), (50, 2), (100, 3)]);
        let r: PercentKeys = Refined::try_new(raw.clone()).unwrap();
        // Pure filter: the map comes back unchanged.
        assert_eq!(r.as_inner(), &raw);
    }

    #[test]
    fn all_keys_admits_empty_map() {
        let r: PercentKeys = Refined::try_new(BTreeMap::new()).unwrap();
        assert!(r.as_inner().is_empty());
    }

    #[test]
    fn all_keys_reports_index_in_sorted_key_order() {
        // Insertion order is (5, 200, -7); sorted iteration order is
        // (-7, 5, 200), so the out-of-range key `-7` is index 0.
        let result: Result<PercentKeys, _> =
            Refined::try_new(BTreeMap::from([(5, 1), (200, 2), (-7, 3)]));
        assert_eq!(
            result.unwrap_err(),
            MapError::BadKey {
                index: 0,
                source: NumericError::OutOfRange { value: -7 },
            },
        );
    }

    #[test]
    fn all_keys_reports_trailing_bad_key() {
        // The largest key sorts last: index 2.
        let result: Result<PercentKeys, _> =
            Refined::try_new(BTreeMap::from([(5, 1), (50, 2), (200, 3)]));
        assert_eq!(
            result.unwrap_err(),
            MapError::BadKey {
                index: 2,
                source: NumericError::OutOfRange { value: 200 },
            },
        );
    }

    // A canonicalising key rule (`Trim<NonEmpty>`) is rejected at
    // compile time by the `R: PureFilter` bound; the `compile_fail`
    // doctest on `AllKeys` pins that behaviour.

    // ─── AllValues. ──────────────────────────────────────────────

    type PercentValues = Refined<BTreeMap<i32, i32>, AllValues<Within<0, 100>>>;

    #[test]
    fn all_values_accepts_when_every_value_admissible() {
        let raw = BTreeMap::from([(1, 0), (2, 50), (3, 100)]);
        let r: PercentValues = Refined::try_new(raw.clone()).unwrap();
        assert_eq!(r.as_inner(), &raw);
    }

    #[test]
    fn all_values_admits_empty_map() {
        let r: PercentValues = Refined::try_new(BTreeMap::new()).unwrap();
        assert!(r.as_inner().is_empty());
    }

    #[test]
    fn all_values_reports_index_in_sorted_key_order() {
        // The offending value sits under key 20 — sorted index 1.
        let result: Result<PercentValues, _> =
            Refined::try_new(BTreeMap::from([(10, 0), (20, 101), (30, 100)]));
        assert_eq!(
            result.unwrap_err(),
            MapError::BadValue {
                index: 1,
                source: NumericError::OutOfRange { value: 101 },
            },
        );
    }

    #[test]
    fn all_values_canonicalises_values_and_preserves_keys() {
        // `Trim<NonEmpty>` canonicalises each value; the key set is
        // untouched — the And-threading-correct posture `AllItems`
        // takes for Vec elements.
        let r: Refined<BTreeMap<i32, String>, AllValues<Trim<NonEmpty>>> =
            Refined::try_new(BTreeMap::from([
                (1, "  a  ".to_string()),
                (2, "b".to_string()),
            ]))
            .unwrap();
        assert_eq!(
            r.as_inner(),
            &BTreeMap::from([(1, "a".to_string()), (2, "b".to_string())]),
        );
    }

    // ─── MapError surface. ───────────────────────────────────────

    #[test]
    fn display_formats_every_variant() {
        assert_eq!(
            MapError::<NumericError, NumericError>::LenOutOfRange { actual: 4 }.to_string(),
            "entry count 4 not in admissible range",
        );
        let bad_key = MapError::<NumericError, NumericError>::BadKey {
            index: 0,
            source: NumericError::OutOfRange { value: 42_i128 },
        };
        assert_eq!(
            bad_key.to_string(),
            "key at index 0: value 42 not in admissible range",
        );
        let bad_value = MapError::<NumericError, NumericError>::BadValue {
            index: 2,
            source: NumericError::OutOfRange { value: 7_i128 },
        };
        assert_eq!(
            bad_value.to_string(),
            "value at index 2: value 7 not in admissible range",
        );
        // `BadKey` / `BadValue` chain the inner error via
        // `Error::source`; `LenOutOfRange` has no source.
        let dyn_err: &dyn core::error::Error = &bad_key;
        assert!(dyn_err.source().is_some());
        let dyn_err: &dyn core::error::Error = &bad_value;
        assert!(dyn_err.source().is_some());
        let no_source = MapError::<NumericError, NumericError>::LenOutOfRange { actual: 0 };
        let dyn_err: &dyn core::error::Error = &no_source;
        assert!(dyn_err.source().is_none());
    }

    proptest::proptest! {
        #[test]
        fn len_entries_round_trips_in_range(
            m in proptest::collection::btree_map(
                0_i32..=100_i32,
                proptest::arbitrary::any::<i32>(),
                1_usize..=5_usize,
            )
        ) {
            let r: Refined<BTreeMap<i32, i32>, LenEntries<1, 5>>
                = Refined::try_new(m.clone()).unwrap();
            proptest::prop_assert_eq!(r.as_inner(), &m);
        }

        #[test]
        fn len_entries_rejects_too_long(
            m in proptest::collection::btree_map(
                proptest::arbitrary::any::<i32>(),
                proptest::arbitrary::any::<i32>(),
                6_usize..=10_usize,
            )
        ) {
            let actual = m.len();
            let result: Result<Refined<BTreeMap<i32, i32>, LenEntries<1, 5>>, _>
                = Refined::try_new(m);
            proptest::prop_assert_eq!(
                result.unwrap_err(),
                MapError::LenOutOfRange { actual },
            );
        }

        // ─── AllKeys<Within<0, 100>>. ────────────────────────

        #[test]
        fn all_keys_admits_when_every_key_in_range(
            m in proptest::collection::btree_map(
                0_i32..=100_i32,
                proptest::arbitrary::any::<i32>(),
                0_usize..=10_usize,
            )
        ) {
            let r: PercentKeys = Refined::try_new(m.clone()).unwrap();
            proptest::prop_assert_eq!(r.as_inner(), &m);
        }

        #[test]
        fn all_keys_rejects_when_any_key_out_of_range(
            head in proptest::collection::btree_map(
                0_i32..=100_i32,
                proptest::arbitrary::any::<i32>(),
                0_usize..=5_usize,
            ),
            bad in 101_i32..=i32::MAX,
        ) {
            // Every in-range key sorts before the bad key, so the
            // bad key's sorted index is the head's size.
            let index = head.len();
            let mut m = head;
            m.insert(bad, 0);
            let result: Result<PercentKeys, _> = Refined::try_new(m);
            proptest::prop_assert_eq!(
                result.unwrap_err(),
                MapError::BadKey {
                    index,
                    source: NumericError::OutOfRange { value: i128::from(bad) },
                },
            );
        }

        // ─── AllValues<Within<0, 100>>. ──────────────────────

        #[test]
        fn all_values_admits_when_every_value_in_range(
            m in proptest::collection::btree_map(
                proptest::arbitrary::any::<i32>(),
                0_i32..=100_i32,
                0_usize..=10_usize,
            )
        ) {
            let r: PercentValues = Refined::try_new(m.clone()).unwrap();
            proptest::prop_assert_eq!(r.as_inner(), &m);
        }

        #[test]
        fn all_values_rejects_when_any_value_out_of_range(
            head in proptest::collection::btree_map(
                0_i32..=100_i32,
                0_i32..=100_i32,
                0_usize..=5_usize,
            ),
            bad in 101_i32..=i32::MAX,
        ) {
            // Key 1000 sorts after every 0..=100 head key, so the
            // offending entry's sorted index is the head's size.
            let index = head.len();
            let mut m = head;
            m.insert(1000, bad);
            let result: Result<PercentValues, _> = Refined::try_new(m);
            proptest::prop_assert_eq!(
                result.unwrap_err(),
                MapError::BadValue {
                    index,
                    source: NumericError::OutOfRange { value: i128::from(bad) },
                },
            );
        }
    }

    // ─── `ArbitraryRule` for every map primitive: each rule's
    //     strategy emits admissible-by-construction maps; the
    //     carrier is generated through `Refined`'s blanket
    //     `Arbitrary` impl. ─────────────────────────────────────────

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        #[test]
        fn arbitrary_len_entries_in_range(
            r in proptest::arbitrary::any::<Refined<BTreeMap<i32, i32>, LenEntries<1, 5>>>()
        ) {
            proptest::prop_assert!((1..=5).contains(&r.as_inner().len()));
        }

        #[test]
        fn arbitrary_all_keys_admissible(
            r in proptest::arbitrary::any::<PercentKeys>()
        ) {
            proptest::prop_assert!(
                r.as_inner().keys().all(|k| (0..=100).contains(k))
            );
        }

        #[test]
        fn arbitrary_all_values_admissible(
            r in proptest::arbitrary::any::<PercentValues>()
        ) {
            proptest::prop_assert!(
                r.as_inner().values().all(|v| (0..=100).contains(v))
            );
        }
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn arbitrary_len_entries_emits_both_boundary_counts() {
        // R-T3 edge bias: entry counts MIN and MAX each carry weight
        // 1 against weight 8 for the full range, so a 256-draw
        // sample must contain both boundary counts. Deterministic
        // runner — the assertion can never flake on an unlucky seed.
        use proptest::strategy::{Strategy as _, ValueTree as _};
        let strategy = <LenEntries<1, 5> as crate::rule::ArbitraryRule<BTreeMap<i32, i32>>>::arbitrary_strategy();
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let mut saw_min = false;
        let mut saw_max = false;
        for _ in 0_u32..256 {
            let value = strategy.new_tree(&mut runner).unwrap().current();
            saw_min |= value.len() == 1;
            saw_max |= value.len() == 5;
        }
        assert!(saw_min, "edge-biased LenEntries must emit MIN-count maps");
        assert!(saw_max, "edge-biased LenEntries must emit MAX-count maps");
    }

    // ─── Serde: streaming bounded-map deserialization. The hook
    //     must reproduce the parse-then-refine accept/reject set
    //     EXACTLY — including last-wins duplicate-key collapse and
    //     the post-dedup entry count — while bounding memory to
    //     O(MAX). Fixtures: accept at both boundaries, reject one
    //     past each, duplicate keys at the boundary, malformed
    //     tails, wrong wire shape, token-level (non-JSON) wire. ────

    #[cfg(feature = "serde")]
    mod serde_streaming {
        use alloc::collections::BTreeMap;
        use alloc::string::{String, ToString};
        use alloc::vec::Vec;

        use super::super::LenEntries;
        use crate::rule::Refined;

        type Headers = Refined<BTreeMap<String, i32>, LenEntries<2, 4>>;

        /// The parse-then-refine reference path: `BTreeMap`'s own
        /// `Deserialize` (last-wins on duplicate keys) followed by
        /// `LenEntries::refine`. The streaming path must reproduce
        /// this accept/reject set exactly. Wire-decode failures are
        /// compared in dedicated tests; the differential fixtures
        /// here are all well-formed JSON objects.
        fn parse_json(json: &str) -> BTreeMap<String, i32> {
            serde_json::from_str(json).expect("differential fixtures are well-formed JSON")
        }

        fn parse_then_refine_json(json: &str) -> Result<BTreeMap<String, i32>, String> {
            <LenEntries<2, 4> as crate::Rule<BTreeMap<String, i32>>>::refine(parse_json(json))
                .map_err(|err| err.to_string())
        }

        #[test]
        fn serde_streaming_admits_at_min_boundary() {
            let refined: Headers = serde_json::from_str(r#"{"a":1,"b":2}"#).unwrap();
            assert_eq!(
                refined.as_inner(),
                &BTreeMap::from([("a".to_string(), 1), ("b".to_string(), 2)]),
            );
        }

        #[test]
        fn serde_streaming_admits_at_max_boundary() {
            let refined: Headers = serde_json::from_str(r#"{"a":1,"b":2,"c":3,"d":4}"#).unwrap();
            assert_eq!(refined.as_inner().len(), 4);
        }

        #[test]
        fn serde_streaming_rejects_under_min_with_rule_error_text() {
            // Reject one below MIN. The wire-level diagnostic embeds
            // the SAME `Display` text `try_new` produces for the
            // same payload.
            let direct = Headers::try_new(BTreeMap::from([("a".to_string(), 1)]))
                .unwrap_err()
                .to_string();
            let message = serde_json::from_str::<Headers>(r#"{"a":1}"#)
                .unwrap_err()
                .to_string();
            assert_eq!(direct, "entry count 1 not in admissible range");
            assert!(
                message.contains(&direct),
                "serde error {message:?} must embed the rule error {direct:?}",
            );
        }

        #[test]
        fn serde_streaming_rejects_over_max_with_true_total_count() {
            // Reject one above MAX with all-distinct keys: the
            // drained tail is counted, so the error reports the
            // payload's true entry count — identical to `try_new`'s
            // text for the full payload.
            let direct = parse_then_refine_json(r#"{"a":1,"b":2,"c":3,"d":4,"e":5}"#).unwrap_err();
            let message = serde_json::from_str::<Headers>(r#"{"a":1,"b":2,"c":3,"d":4,"e":5}"#)
                .unwrap_err()
                .to_string();
            assert_eq!(direct, "entry count 5 not in admissible range");
            assert!(
                message.contains(&direct),
                "serde error {message:?} must embed the rule error {direct:?}",
            );
        }

        #[test]
        fn serde_streaming_duplicate_keys_collapse_last_wins_at_max_boundary() {
            // Five wire pairs but only four distinct keys — the
            // attacker-divergence shape: MAX enforcement must count
            // the map's ENTRY COUNT (post-dedup), not the wire pair
            // count, or this admissible payload would be rejected.
            // Last-wins: the duplicate key "a" keeps its LAST value,
            // exactly as `BTreeMap::deserialize` does.
            let json = r#"{"a":1,"b":2,"c":3,"d":4,"a":9}"#;
            let streamed: Headers = serde_json::from_str(json).unwrap();
            let reference = parse_then_refine_json(json).unwrap();
            assert_eq!(streamed.as_inner(), &reference);
            assert_eq!(streamed.as_inner().get("a"), Some(&9));
            assert_eq!(streamed.as_inner().len(), 4);
        }

        #[test]
        fn serde_streaming_duplicate_keys_under_min_reject_on_distinct_count() {
            // Two wire pairs, one distinct key: both paths reject on
            // the post-dedup entry count of 1.
            let json = r#"{"a":1,"a":2}"#;
            let direct = parse_then_refine_json(json).unwrap_err();
            let message = serde_json::from_str::<Headers>(json)
                .unwrap_err()
                .to_string();
            assert_eq!(direct, "entry count 1 not in admissible range");
            assert!(
                message.contains(&direct),
                "serde error {message:?} must embed the rule error {direct:?}",
            );
        }

        #[test]
        fn serde_streaming_duplicate_key_in_drained_tail_skews_diagnostic_only() {
            // Documented diagnostic skew: once the distinct count
            // exceeds MAX, drained pairs are not deduplicated, so
            // the streamed count (6: 5 materialized + 1 drained
            // duplicate) may exceed the distinct-key count the
            // reference path reports (5). Both paths reject — the
            // skew is diagnostic-only, in the over-rejecting
            // direction.
            let json = r#"{"a":1,"b":2,"c":3,"d":4,"e":5,"e":6}"#;
            let direct = parse_then_refine_json(json).unwrap_err();
            let message = serde_json::from_str::<Headers>(json)
                .unwrap_err()
                .to_string();
            assert_eq!(direct, "entry count 5 not in admissible range");
            assert!(
                message.contains("entry count 6 not in admissible range"),
                "unexpected diagnostic: {message}",
            );
        }

        #[test]
        fn serde_streaming_accept_reject_set_matches_parse_then_refine() {
            // Differential fixtures: under-MIN, both boundaries,
            // over-MAX, duplicate keys at and below the boundaries.
            // The streaming path must agree with the reference path
            // on acceptance AND on the accepted map's contents.
            let fixtures: Vec<&str> = alloc::vec![
                "{}",
                r#"{"a":1}"#,
                r#"{"a":1,"b":2}"#,
                r#"{"a":1,"b":2,"c":3}"#,
                r#"{"a":1,"b":2,"c":3,"d":4}"#,
                r#"{"a":1,"b":2,"c":3,"d":4,"e":5}"#,
                r#"{"a":1,"a":2}"#,
                r#"{"a":1,"a":2,"b":3}"#,
                r#"{"a":1,"b":2,"c":3,"d":4,"a":9}"#,
                r#"{"a":1,"b":2,"c":3,"d":4,"e":5,"e":6}"#,
            ];
            for json in fixtures {
                let streamed = serde_json::from_str::<Headers>(json);
                let reference = parse_then_refine_json(json);
                assert_eq!(
                    streamed.is_ok(),
                    reference.is_ok(),
                    "accept/reject divergence on {json}: streaming {streamed:?} \
                     vs parse-then-refine {reference:?}",
                );
                if let (Ok(streamed), Ok(reference)) = (streamed, reference) {
                    assert_eq!(streamed.as_inner(), &reference, "contents diverge: {json}");
                }
            }
        }

        /// Value type whose `Deserialize` impl counts how many times
        /// a `V` was actually materialized. Proves the streaming
        /// visitor stops decoding values once rejection is certain.
        #[derive(Debug)]
        struct Counted;

        static COUNTED_MATERIALIZED: core::sync::atomic::AtomicUsize =
            core::sync::atomic::AtomicUsize::new(0);

        impl<'de> serde::Deserialize<'de> for Counted {
            fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                COUNTED_MATERIALIZED.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                serde::de::IgnoredAny::deserialize(deserializer).map(|_ignored| Self)
            }
        }

        #[test]
        #[expect(
            clippy::zero_sized_map_values,
            reason = "Counted's only job is counting materializations; the values carry no data"
        )]
        fn serde_streaming_materializes_at_most_max_plus_one_values() {
            // Early-abort proof: an 8-entry payload against MAX = 3
            // must decode at most MAX + 1 = 4 values as `Counted`
            // (every pair up to the exceeding insert needs its value
            // for last-wins dedup; the tail is drained as
            // `IgnoredAny`) while the error still reports the true
            // total of 8.
            let result: Result<Refined<BTreeMap<String, Counted>, LenEntries<0, 3>>, _> =
                serde_json::from_str(r#"{"a":0,"b":1,"c":2,"d":3,"e":4,"f":5,"g":6,"h":7}"#);
            let message = result.unwrap_err().to_string();
            assert!(
                message.contains("entry count 8 not in admissible range"),
                "error must report the true total count: {message}",
            );
            let materialized = COUNTED_MATERIALIZED.load(core::sync::atomic::Ordering::Relaxed);
            assert!(
                materialized <= 4,
                "at most MAX + 1 values may be materialized, got {materialized}",
            );
        }

        #[test]
        fn serde_streaming_rejects_non_map_wire_shape() {
            // Wrong wire shape: the visitor's `expecting` mirrors
            // `BTreeMap<K, V>`'s, so the diagnostic matches the
            // parse-then-refine path.
            let message = serde_json::from_str::<Headers>("5")
                .unwrap_err()
                .to_string();
            assert!(
                message.contains("invalid type: integer `5`, expected a map"),
                "unexpected diagnostic: {message}",
            );
        }

        #[test]
        fn serde_streaming_propagates_value_decode_failure() {
            // A value inside the materialized window that fails
            // `V::deserialize` surfaces the decoder's own error,
            // same as the parse-then-refine path.
            let message = serde_json::from_str::<Headers>(r#"{"a":1,"b":"x"}"#)
                .unwrap_err()
                .to_string();
            assert!(
                message.contains("invalid type: string"),
                "unexpected diagnostic: {message}",
            );
        }

        #[test]
        fn serde_streaming_propagates_decode_failure_in_drained_tail() {
            // Malformed input after the bound is exceeded still
            // fails: `IgnoredAny` syntax-checks the drained tail
            // even though it never materializes a `K` or `V`. The
            // bound exceeds at "e", so "f" is read by the drain.
            let result: Result<Headers, _> =
                serde_json::from_str(r#"{"a":1,"b":2,"c":3,"d":4,"e":5,"f":"#);
            result.unwrap_err();
        }

        #[test]
        fn serde_streaming_empty_map_admits_under_max_zero() {
            // MIN = MAX = 0: the loop body never runs.
            let refined: Refined<BTreeMap<String, i32>, LenEntries<0, 0>> =
                serde_json::from_str("{}").unwrap();
            assert!(refined.as_inner().is_empty());
        }

        #[test]
        fn serde_streaming_max_zero_counts_whole_payload() {
            // MAX = 0 enters the drain on the first insert: one
            // entry is held and the error reports the full count.
            let message = serde_json::from_str::<Refined<BTreeMap<String, i32>, LenEntries<0, 0>>>(
                r#"{"a":1,"b":2}"#,
            )
            .unwrap_err()
            .to_string();
            assert!(
                message.contains("entry count 2 not in admissible range"),
                "unexpected diagnostic: {message}",
            );
        }

        // ─── Token-level wire (serde_test): the same visitor
        //     behaviour against a non-JSON deserializer. ────────────

        #[test]
        fn serde_tokens_admit_within_bounds() {
            let expected: Refined<BTreeMap<String, i32>, LenEntries<1, 2>> =
                Refined::try_new(BTreeMap::from([("a".to_string(), 1), ("b".to_string(), 2)]))
                    .unwrap();
            serde_test::assert_de_tokens(
                &expected,
                &[
                    serde_test::Token::Map { len: Some(2) },
                    serde_test::Token::Str("a"),
                    serde_test::Token::I32(1),
                    serde_test::Token::Str("b"),
                    serde_test::Token::I32(2),
                    serde_test::Token::MapEnd,
                ],
            );
        }

        #[test]
        fn serde_tokens_duplicate_keys_collapse_before_the_bound() {
            // Two wire pairs, one distinct key: admitted under
            // MAX = 1 with the LAST value, token wire included.
            let expected: Refined<BTreeMap<String, i32>, LenEntries<1, 1>> =
                Refined::try_new(BTreeMap::from([("a".to_string(), 2)])).unwrap();
            serde_test::assert_de_tokens(
                &expected,
                &[
                    serde_test::Token::Map { len: Some(2) },
                    serde_test::Token::Str("a"),
                    serde_test::Token::I32(1),
                    serde_test::Token::Str("a"),
                    serde_test::Token::I32(2),
                    serde_test::Token::MapEnd,
                ],
            );
        }

        #[test]
        fn serde_tokens_reject_over_max_with_rule_error_text() {
            serde_test::assert_de_tokens_error::<Refined<BTreeMap<String, i32>, LenEntries<0, 1>>>(
                &[
                    serde_test::Token::Map { len: Some(2) },
                    serde_test::Token::Str("a"),
                    serde_test::Token::I32(1),
                    serde_test::Token::Str("b"),
                    serde_test::Token::I32(2),
                    serde_test::Token::MapEnd,
                ],
                "entry count 2 not in admissible range",
            );
        }

        // ─── `AllKeys` / `AllValues` take the default
        //     parse-then-refine hook. ──────────────────────────────

        #[test]
        fn serde_all_keys_parse_then_refine_admits_and_rejects() {
            use crate::primitive::Within;

            use super::super::AllKeys;

            let ok: Refined<BTreeMap<i32, i32>, AllKeys<Within<0, 100>>> =
                serde_json::from_str(r#"{"5":1,"50":2}"#).unwrap();
            assert_eq!(ok.as_inner().len(), 2);
            let message = serde_json::from_str::<
                Refined<BTreeMap<i32, i32>, AllKeys<Within<0, 100>>>,
            >(r#"{"5":1,"200":2}"#)
            .unwrap_err()
            .to_string();
            assert!(
                message.contains("key at index 1: value 200 not in admissible range"),
                "unexpected diagnostic: {message}",
            );
        }

        #[test]
        fn serde_all_values_parse_then_refine_admits_and_rejects() {
            use crate::primitive::Within;

            use super::super::AllValues;

            let ok: Refined<BTreeMap<String, i32>, AllValues<Within<0, 100>>> =
                serde_json::from_str(r#"{"a":5,"b":50}"#).unwrap();
            assert_eq!(ok.as_inner().len(), 2);
            let message = serde_json::from_str::<
                Refined<BTreeMap<String, i32>, AllValues<Within<0, 100>>>,
            >(r#"{"a":5,"b":200}"#)
            .unwrap_err()
            .to_string();
            assert!(
                message.contains("value at index 1: value 200 not in admissible range"),
                "unexpected diagnostic: {message}",
            );
        }
    }

    type TrimmedValues = Refined<BTreeMap<i32, String>, AllValues<Trim<NonEmpty>>>;

    #[test]
    fn trim_non_empty_is_a_value_rule_not_a_key_rule() {
        // The value side accepts the canonicalising rule...
        let ok: TrimmedValues = Refined::try_new(BTreeMap::from([(1, " x ".to_string())])).unwrap();
        assert_eq!(ok.as_inner().get(&1).map(String::as_str), Some("x"));
        // ...and rejects an inadmissible value with the sorted index.
        let result: Result<TrimmedValues, _> = Refined::try_new(BTreeMap::from([
            (1, "x".to_string()),
            (2, "   ".to_string()),
        ]));
        result.unwrap_err();
        // The key side is a compile error — see the `compile_fail`
        // doctest on `AllKeys`.
    }
}
