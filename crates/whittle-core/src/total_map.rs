//! Total maps over closed key sets.
//!
//! [`TotalMap`] stores one value for every member of a [`ClosedSet`].
//! Values are held in [`ClosedSet::MEMBERS`] order, so later total
//! lookup needs no hash table. The private vector is a stable-Rust
//! stand-in for an associated-length array: generic associated const
//! expressions cannot yet use `K::MEMBERS.len()` as an array length.

use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;
use core::marker::PhantomData;
use core::ops::Index;

use crate::ClosedSet;

/// A map containing exactly one value for every member of `K`.
///
/// The key set and storage order are determined by
/// [`ClosedSet::MEMBERS`]. Construction rejects missing and duplicate
/// keys, and the private representation prevents either state from
/// being introduced later.
///
/// Pointwise [`PartialOrd`] is the product order: two maps are
/// incomparable when one key's value is less and another key's value
/// is greater, or when any pair of values is itself incomparable.
///
/// # Examples
///
/// ```
/// use whittle_core::{TotalMap, closed_set};
///
/// closed_set! {
///     /// A deployment tier.
///     enum Tier {
///         /// The free tier.
///         Free = "free",
///         /// The paid tier.
///         Paid = "paid",
///     }
/// }
///
/// let limits = TotalMap::try_new([(Tier::Free, 10_u32), (Tier::Paid, 100)]);
/// assert!(limits.is_ok());
/// ```
pub struct TotalMap<K: ClosedSet, V> {
    values: Vec<V>,
    key: PhantomData<fn() -> K>,
}

/// Construction errors for a total map over a closed key set.
///
/// # Examples
///
/// ```
/// use whittle_core::{TotalMapError, closed_set};
///
/// closed_set! {
///     /// A binary key set.
///     enum Bit {
///         /// Zero.
///         Zero = "zero",
///         /// One.
///         One = "one",
///     }
/// }
///
/// let error: TotalMapError<Bit> = TotalMapError::MissingKey { key: Bit::One };
/// assert_eq!(error, TotalMapError::MissingKey { key: Bit::One });
/// ```
#[derive(Debug, PartialEq, Eq)]
pub enum TotalMapError<K> {
    /// A member of the closed key set had no value.
    MissingKey {
        /// The key whose value was absent.
        key: K,
    },

    /// A member of the closed key set had more than one value.
    DuplicateKey {
        /// The key that appeared more than once.
        key: K,
    },
}

impl<K: ClosedSet> fmt::Display for TotalMapError<K> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::MissingKey { key } => {
                write!(
                    formatter,
                    "missing value for key \"{}\"",
                    crate::closed_set::as_str(key)
                )
            }
            Self::DuplicateKey { key } => {
                write!(
                    formatter,
                    "duplicate value for key \"{}\"",
                    crate::closed_set::as_str(key)
                )
            }
        }
    }
}

impl<K> core::error::Error for TotalMapError<K> where K: ClosedSet + fmt::Debug {}

impl<K: ClosedSet, V> TotalMap<K, V> {
    /// Construct a total map from keyed values.
    ///
    /// Input order does not matter; values are normalized into
    /// [`ClosedSet::MEMBERS`] order. The builder retains at most one
    /// value per member while validating, so duplicate-heavy input is
    /// rejected without unbounded buffering.
    ///
    /// # Errors
    ///
    /// Returns [`TotalMapError::DuplicateKey`] at the first duplicate,
    /// or [`TotalMapError::MissingKey`] for the first absent member in
    /// declaration order.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::{TotalMap, TotalMapError, closed_set};
    ///
    /// closed_set! {
    ///     /// A feature switch.
    ///     enum Feature {
    ///         /// Search.
    ///         Search = "search",
    ///         /// Export.
    ///         Export = "export",
    ///     }
    /// }
    ///
    /// let map = TotalMap::try_new([(Feature::Export, false), (Feature::Search, true)]);
    /// assert!(map.is_ok());
    ///
    /// let error = TotalMap::try_new([(Feature::Search, true)]).unwrap_err();
    /// assert_eq!(error, TotalMapError::MissingKey { key: Feature::Export });
    /// ```
    pub fn try_new<I>(entries: I) -> Result<Self, TotalMapError<K>>
    where
        I: IntoIterator<Item = (K, V)>,
    {
        let mut builder = Builder::new();
        for (key, value) in entries {
            builder.push(key, value)?;
        }
        builder.finish()
    }

    /// Construct a total map by evaluating `value_for` once for each
    /// key in declaration order.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::{TotalMap, closed_set};
    ///
    /// closed_set! {
    ///     /// A color channel.
    ///     enum Channel {
    ///         /// Red.
    ///         Red = "red",
    ///         /// Green.
    ///         Green = "green",
    ///     }
    /// }
    ///
    /// let weights = TotalMap::from_fn(|channel| match channel {
    ///     Channel::Red => 3_u8,
    ///     Channel::Green => 5,
    /// });
    ///
    /// assert_eq!(format!("{weights:?}"), r#"{"red": 3, "green": 5}"#);
    /// ```
    pub fn from_fn<F>(mut value_for: F) -> Self
    where
        F: FnMut(K) -> V,
    {
        const { K::VALID };
        let values = K::MEMBERS.iter().map(|&(_, key)| value_for(key)).collect();
        Self::from_values(values)
    }

    /// Borrow the value for `key`.
    ///
    /// This lookup is total: every constructible map contains every
    /// member of `K`, so no `Option` is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::{TotalMap, closed_set};
    ///
    /// closed_set! {
    ///     /// A compass axis.
    ///     enum Axis {
    ///         /// Horizontal.
    ///         X = "x",
    ///         /// Vertical.
    ///         Y = "y",
    ///     }
    /// }
    ///
    /// let coordinates = TotalMap::try_new([(Axis::X, 4_i32), (Axis::Y, 9)]).unwrap();
    /// assert_eq!(coordinates.get(Axis::Y), &9);
    /// ```
    #[must_use]
    pub fn get(&self, key: K) -> &V {
        &self.values[key_index(key)]
    }

    /// Map every value while preserving the same total key set.
    ///
    /// The callback receives keys in [`ClosedSet::MEMBERS`]
    /// declaration order.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::{TotalMap, closed_set};
    ///
    /// closed_set! {
    ///     /// A shard.
    ///     enum Shard {
    ///         /// First shard.
    ///         A = "a",
    ///         /// Second shard.
    ///         B = "b",
    ///     }
    /// }
    ///
    /// let counts = TotalMap::try_new([(Shard::A, 2_u32), (Shard::B, 3)]).unwrap();
    /// let labels = counts.map(|key, value| format!("{}:{value}", key));
    ///
    /// assert_eq!(labels[Shard::A], "a:2");
    /// assert_eq!(labels[Shard::B], "b:3");
    /// ```
    #[must_use]
    pub fn map<U, F>(self, mut f: F) -> TotalMap<K, U>
    where
        F: FnMut(K, V) -> U,
    {
        let values = K::MEMBERS
            .iter()
            .map(|&(_, key)| key)
            .zip(self.values)
            .map(|(key, value)| f(key, value))
            .collect();
        TotalMap::from_values(values)
    }

    /// Zip two total maps pointwise in declaration order.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::{TotalMap, closed_set};
    ///
    /// closed_set! {
    ///     /// A coordinate axis.
    ///     enum Axis {
    ///         /// Horizontal.
    ///         X = "x",
    ///         /// Vertical.
    ///         Y = "y",
    ///     }
    /// }
    ///
    /// let starts = TotalMap::try_new([(Axis::X, 1_i32), (Axis::Y, 2)]).unwrap();
    /// let ends = TotalMap::try_new([(Axis::X, 4_i32), (Axis::Y, 8)]).unwrap();
    /// let ranges = starts.zip(ends);
    ///
    /// assert_eq!(ranges[Axis::X], (1, 4));
    /// assert_eq!(ranges[Axis::Y], (2, 8));
    /// ```
    #[must_use]
    pub fn zip<U>(self, other: TotalMap<K, U>) -> TotalMap<K, (V, U)> {
        let values = self.values.into_iter().zip(other.values).collect();
        TotalMap::from_values(values)
    }

    fn from_values(values: Vec<V>) -> Self {
        Self {
            values,
            key: PhantomData,
        }
    }
}

impl<K, V> Clone for TotalMap<K, V>
where
    K: ClosedSet,
    V: Clone,
{
    fn clone(&self) -> Self {
        Self::from_values(self.values.clone())
    }
}

impl<K, V> PartialEq for TotalMap<K, V>
where
    K: ClosedSet,
    V: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl<K, V> Eq for TotalMap<K, V>
where
    K: ClosedSet,
    V: Eq,
{
}

impl<K, V> PartialOrd for TotalMap<K, V>
where
    K: ClosedSet,
    V: PartialOrd,
{
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let mut combined = Ordering::Equal;
        for (left, right) in self.values.iter().zip(&other.values) {
            combined = combine_ordering(combined, left.partial_cmp(right))?;
        }
        Some(combined)
    }
}

fn combine_ordering(combined: Ordering, next: Option<Ordering>) -> Option<Ordering> {
    match next? {
        Ordering::Equal => Some(combined),
        Ordering::Less if combined != Ordering::Greater => Some(Ordering::Less),
        Ordering::Greater if combined != Ordering::Less => Some(Ordering::Greater),
        Ordering::Less | Ordering::Greater => None,
    }
}

impl<K: ClosedSet, V> Index<K> for TotalMap<K, V> {
    type Output = V;

    fn index(&self, key: K) -> &Self::Output {
        self.get(key)
    }
}

#[cfg(feature = "serde")]
impl<K, V> serde::Serialize for TotalMap<K, V>
where
    K: ClosedSet,
    V: serde::Serialize,
{
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        use serde::ser::SerializeMap as _;
        let mut map = serializer.serialize_map(Some(K::MEMBERS.len()))?;
        for (&(_, key), value) in K::MEMBERS.iter().zip(&self.values) {
            map.serialize_entry(crate::closed_set::as_str(key), value)?;
        }
        map.end()
    }
}

#[cfg(feature = "serde")]
struct WireKey<K>(K);

#[cfg(feature = "serde")]
impl<'de, K: ClosedSet> serde::Deserialize<'de> for WireKey<K> {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        crate::closed_set::deserialize(deserializer).map(Self)
    }
}

#[cfg(feature = "serde")]
struct TotalMapVisitor<K: ClosedSet, V>(PhantomData<fn() -> (K, V)>);

#[cfg(feature = "serde")]
impl<'de, K, V> serde::de::Visitor<'de> for TotalMapVisitor<K, V>
where
    K: ClosedSet,
    V: serde::Deserialize<'de>,
{
    type Value = TotalMap<K, V>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "a map with exactly one value for each of {} declared keys",
            K::MEMBERS.len(),
        )
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        use serde::de::Error as _;
        let mut builder = Builder::new();
        while let Some((WireKey(key), value)) = map.next_entry()? {
            builder.push(key, value).map_err(A::Error::custom)?;
        }
        builder.finish().map_err(A::Error::custom)
    }
}

#[cfg(feature = "serde")]
impl<'de, K, V> serde::Deserialize<'de> for TotalMap<K, V>
where
    K: ClosedSet,
    V: serde::Deserialize<'de>,
{
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserializer.deserialize_map(TotalMapVisitor(PhantomData))
    }
}

#[cfg(feature = "proptest")]
impl<K, V> proptest::arbitrary::Arbitrary for TotalMap<K, V>
where
    K: ClosedSet,
    V: proptest::arbitrary::Arbitrary + fmt::Debug + 'static,
{
    type Parameters = ();
    type Strategy = proptest::strategy::BoxedStrategy<Self>;

    fn arbitrary_with((): Self::Parameters) -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        const { K::VALID };
        proptest::collection::vec(proptest::arbitrary::any::<V>(), K::MEMBERS.len())
            .prop_map(Self::from_values)
            .boxed()
    }
}

fn key_index<K: ClosedSet>(key: K) -> usize {
    const { K::VALID };
    K::MEMBERS
        .iter()
        .position(|&(_, candidate)| candidate == key)
        .expect("ClosedSet contract requires every variant to appear in MEMBERS")
}

impl<K, V> fmt::Debug for TotalMap<K, V>
where
    K: ClosedSet,
    V: fmt::Debug,
{
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_map()
            .entries(K::MEMBERS.iter().map(|&(wire, _)| wire).zip(&self.values))
            .finish()
    }
}

struct Builder<K: ClosedSet, V> {
    entries: Vec<(K, V)>,
}

impl<K: ClosedSet, V> Builder<K, V> {
    fn new() -> Self {
        const { K::VALID };
        Self {
            entries: Vec::with_capacity(K::MEMBERS.len()),
        }
    }

    fn push(&mut self, key: K, value: V) -> Result<(), TotalMapError<K>> {
        // Force the documented ClosedSet variant-coverage obligation
        // before storing a key whose position must exist.
        let _wire = crate::closed_set::as_str(key);
        if self.entries.iter().any(|(candidate, _)| *candidate == key) {
            return Err(TotalMapError::DuplicateKey { key });
        }
        self.entries.push((key, value));
        Ok(())
    }

    fn finish(mut self) -> Result<TotalMap<K, V>, TotalMapError<K>> {
        let mut values = Vec::with_capacity(K::MEMBERS.len());
        for &(_, key) in K::MEMBERS {
            let Some(index) = self
                .entries
                .iter()
                .position(|(candidate, _)| *candidate == key)
            else {
                return Err(TotalMapError::MissingKey { key });
            };
            values.push(self.entries.swap_remove(index).1);
        }
        Ok(TotalMap::from_values(values))
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use super::TotalMapError;

    crate::closed_set! {
        /// A test key.
        enum Key {
            /// First key.
            First = "first",
            /// Second key.
            Second = "second",
            /// Third key.
            Third = "third",
        }
    }
    const _: fn() -> crate::Schema = Key::schema;

    mod try_new {
        use alloc::format;

        use super::{Key, TotalMapError};
        use crate::TotalMap;

        #[test]
        fn admits_complete_assignments_in_any_order() {
            let result = TotalMap::try_new([(Key::Third, 3), (Key::First, 1), (Key::Second, 2)]);

            let map = result.unwrap();
            assert_eq!(
                format!("{map:?}"),
                r#"{"first": 1, "second": 2, "third": 3}"#,
            );
        }

        #[test]
        fn rejects_duplicates_and_the_first_missing_key() {
            let duplicate = TotalMap::try_new([(Key::First, 1), (Key::First, 2), (Key::Second, 3)])
                .unwrap_err();
            assert_eq!(duplicate, TotalMapError::DuplicateKey { key: Key::First });

            let missing = TotalMap::try_new([(Key::Third, 3)]).unwrap_err();
            assert_eq!(missing, TotalMapError::MissingKey { key: Key::First });
        }
    }

    mod from_fn {
        use alloc::format;

        use super::Key;
        use crate::TotalMap;

        #[test]
        fn calls_the_function_in_declaration_order() {
            let mut seen = alloc::vec::Vec::new();
            let map = TotalMap::from_fn(|key: Key| {
                seen.push(key);
                seen.len()
            });

            assert_eq!(seen, [Key::First, Key::Second, Key::Third]);
            assert_eq!(
                format!("{map:?}"),
                r#"{"first": 1, "second": 2, "third": 3}"#
            );
        }
    }

    mod get {
        use super::Key;
        use crate::TotalMap;

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum LawlessKey {
            Listed,
            Omitted,
        }

        impl crate::ClosedSet for LawlessKey {
            const MEMBERS: &'static [(&'static str, Self)] = &[("listed", Self::Listed)];
        }

        #[test]
        fn returns_each_declared_keys_value_without_an_option() {
            let map =
                TotalMap::try_new([(Key::First, 1), (Key::Second, 2), (Key::Third, 3)]).unwrap();

            assert_eq!(*map.get(Key::First), 1);
            assert_eq!(*map.get(Key::Second), 2);
            assert_eq!(*map.get(Key::Third), 3);
        }

        #[test]
        #[should_panic(expected = "ClosedSet contract requires every variant to appear in MEMBERS")]
        fn exposes_a_handwritten_closed_set_variant_coverage_violation() {
            let map: TotalMap<LawlessKey, i32> = TotalMap::from_fn(|_| 1);
            let _value = map.get(LawlessKey::Omitted);
        }
    }

    mod clone {
        use super::Key;
        use crate::TotalMap;

        #[test]
        fn preserves_every_value() {
            let original = TotalMap::from_fn(|key| match key {
                Key::First => 1,
                Key::Second => 2,
                Key::Third => 3,
            });
            let cloned = original.clone();

            assert_eq!(cloned[Key::First], original[Key::First]);
            assert_eq!(cloned[Key::Third], original[Key::Third]);
        }
    }

    mod debug {
        use core::fmt;
        use core::fmt::Write as _;

        use super::Key;
        use crate::TotalMap;

        struct FailingWriter;

        impl fmt::Write for FailingWriter {
            fn write_str(&mut self, _value: &str) -> fmt::Result {
                Err(fmt::Error)
            }
        }

        #[test]
        fn propagates_formatter_errors() {
            let map = TotalMap::from_fn(|key| match key {
                Key::First => 1,
                Key::Second => 2,
                Key::Third => 3,
            });

            assert_eq!(write!(FailingWriter, "{map:?}"), Err(fmt::Error));
        }
    }

    mod map_values {
        use super::Key;
        use crate::TotalMap;

        #[test]
        fn maps_values_with_their_keys_in_declaration_order() {
            let map = TotalMap::from_fn(|key| match key {
                Key::First => 1,
                Key::Second => 2,
                Key::Third => 3,
            });
            let mapped = map.map(|key, value| (key, value * 2));

            assert_eq!(mapped[Key::First], (Key::First, 2));
            assert_eq!(mapped[Key::Second], (Key::Second, 4));
            assert_eq!(mapped[Key::Third], (Key::Third, 6));
        }
    }

    mod zip {
        use super::Key;
        use crate::TotalMap;

        #[test]
        fn pairs_values_at_each_key() {
            let left = TotalMap::from_fn(|key| match key {
                Key::First => 1,
                Key::Second => 2,
                Key::Third => 3,
            });
            let right = TotalMap::from_fn(|key| match key {
                Key::First => 4,
                Key::Second => 5,
                Key::Third => 6,
            });
            let zipped = left.zip(right);

            assert_eq!(zipped[Key::First], (1, 4));
            assert_eq!(zipped[Key::Second], (2, 5));
            assert_eq!(zipped[Key::Third], (3, 6));
        }
    }

    mod partial_eq {
        use super::Key;
        use crate::TotalMap;

        #[test]
        fn compares_every_pointwise_value() {
            let left =
                TotalMap::try_new([(Key::First, 1), (Key::Second, 2), (Key::Third, 3)]).unwrap();
            let same = left.clone();
            let different =
                TotalMap::try_new([(Key::First, 1), (Key::Second, 9), (Key::Third, 3)]).unwrap();

            assert_eq!(left, same);
            assert_ne!(left, different);
        }
    }

    mod partial_cmp {
        use core::cmp::Ordering;

        use super::Key;
        use crate::TotalMap;

        fn map(first: i32, second: i32, third: i32) -> TotalMap<Key, i32> {
            TotalMap::try_new([
                (Key::First, first),
                (Key::Second, second),
                (Key::Third, third),
            ])
            .unwrap()
        }

        #[test]
        fn implements_the_pointwise_product_order() {
            let base = map(1, 2, 3);

            assert_eq!(base.partial_cmp(&map(1, 2, 3)), Some(Ordering::Equal));
            assert_eq!(base.partial_cmp(&map(2, 2, 4)), Some(Ordering::Less));
            assert_eq!(map(2, 2, 4).partial_cmp(&base), Some(Ordering::Greater));
            assert_eq!(base.partial_cmp(&map(0, 3, 4)), None);
            assert_eq!(map(0, 3, 4).partial_cmp(&base), None);
        }

        #[test]
        fn returns_none_for_an_incomparable_value_pair() {
            let nan: TotalMap<Key, f32> = TotalMap::from_fn(|_| f32::NAN);
            let finite: TotalMap<Key, f32> = TotalMap::from_fn(|_| 0.0);

            assert_eq!(nan.partial_cmp(&finite), None);
        }
    }

    #[cfg(feature = "serde")]
    mod serialize {
        use super::Key;
        use crate::TotalMap;
        use serde_test::{Token, assert_ser_tokens, assert_ser_tokens_error};

        fn map() -> TotalMap<Key, i32> {
            TotalMap::try_new([(Key::First, 1_i32), (Key::Second, 2), (Key::Third, 3)]).unwrap()
        }

        #[test]
        fn writes_wire_keys_in_declaration_order() {
            assert_eq!(
                serde_json::to_string(&map()).unwrap(),
                r#"{"first":1,"second":2,"third":3}"#,
            );
        }

        #[test]
        fn propagates_map_start_entry_and_end_errors() {
            assert_ser_tokens_error(
                &map(),
                &[],
                "expected end of tokens, but Map { len: Some(3), } was serialized",
            );
            assert_ser_tokens_error(
                &map(),
                &[Token::Map { len: Some(3) }],
                r#"expected end of tokens, but Str("first") was serialized"#,
            );
            assert_ser_tokens_error(
                &map(),
                &[
                    Token::Map { len: Some(3) },
                    Token::Str("first"),
                    Token::I32(1),
                    Token::Str("second"),
                    Token::I32(2),
                    Token::Str("third"),
                    Token::I32(3),
                ],
                "expected end of tokens, but MapEnd was serialized",
            );
        }

        #[test]
        fn finishes_the_wire_map() {
            assert_ser_tokens(
                &map(),
                &[
                    Token::Map { len: Some(3) },
                    Token::Str("first"),
                    Token::I32(1),
                    Token::Str("second"),
                    Token::I32(2),
                    Token::Str("third"),
                    Token::I32(3),
                    Token::MapEnd,
                ],
            );
        }
    }

    #[cfg(feature = "serde")]
    mod deserialize {
        use alloc::string::ToString as _;

        use super::Key;
        use crate::TotalMap;

        #[test]
        fn round_trips_wire_keys_in_declaration_order() {
            let map = TotalMap::try_new([(Key::Third, 3_i32), (Key::First, 1), (Key::Second, 2)])
                .unwrap();
            let json = serde_json::to_string(&map).unwrap();
            let round: TotalMap<Key, i32> = serde_json::from_str(&json).unwrap();

            assert_eq!(json, r#"{"first":1,"second":2,"third":3}"#);
            assert_eq!(round, map);
        }

        #[test]
        fn rejects_unknown_missing_duplicate_and_non_map_inputs() {
            let unknown = serde_json::from_str::<TotalMap<Key, i32>>(
                r#"{"first":1,"other":2,"second":3,"third":4}"#,
            )
            .unwrap_err();
            assert_eq!(
                unknown.to_string(),
                r#"invalid value "other": expected one of "first", "second", "third" at line 1 column 18"#,
            );

            let missing = serde_json::from_str::<TotalMap<Key, i32>>(r#"{"first":1,"second":2}"#)
                .unwrap_err();
            assert_eq!(
                missing.to_string(),
                r#"missing value for key "third" at line 1 column 22"#,
            );

            let duplicate = serde_json::from_str::<TotalMap<Key, i32>>(
                r#"{"first":1,"first":2,"second":3,"third":4}"#,
            )
            .unwrap_err();
            assert_eq!(
                duplicate.to_string(),
                r#"duplicate value for key "first" at line 1 column 20"#,
            );

            let non_map = serde_json::from_str::<TotalMap<Key, i32>>("[]").unwrap_err();
            assert_eq!(
                non_map.to_string(),
                "invalid type: sequence, expected a map with exactly one value for each of 3 declared keys at line 1 column 0",
            );
        }
    }

    mod error_display {
        use alloc::string::ToString as _;
        use core::fmt;
        use core::fmt::Write as _;

        use super::{Key, TotalMapError};

        struct FailingWriter;

        impl fmt::Write for FailingWriter {
            fn write_str(&mut self, _value: &str) -> fmt::Result {
                Err(fmt::Error)
            }
        }

        #[test]
        fn formats_both_error_variants_with_the_wire_key() {
            let missing = TotalMapError::MissingKey { key: Key::First };
            let duplicate = TotalMapError::DuplicateKey { key: Key::First };

            assert_eq!(missing.to_string(), r#"missing value for key "first""#);
            assert_eq!(duplicate.to_string(), r#"duplicate value for key "first""#);
        }

        #[test]
        fn propagates_formatter_errors_for_both_variants() {
            assert_eq!(
                write!(
                    FailingWriter,
                    "{}",
                    TotalMapError::MissingKey { key: Key::First }
                ),
                Err(fmt::Error),
            );
            assert_eq!(
                write!(
                    FailingWriter,
                    "{}",
                    TotalMapError::DuplicateKey { key: Key::First }
                ),
                Err(fmt::Error),
            );
        }

        #[test]
        fn implements_core_error() {
            fn assert_error<E: core::error::Error>() {}
            assert_error::<TotalMapError<Key>>();
        }
    }
}

#[cfg(all(test, feature = "proptest"))]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in property test code"
)]
mod proptests {
    use proptest::prelude::*;

    crate::closed_set! {
        /// A generated map key.
        enum Key {
            /// First key.
            First = "first",
            /// Second key.
            Second = "second",
            /// Third key.
            Third = "third",
        }
    }
    const _: fn() -> crate::Schema = Key::schema;

    proptest! {
        #[test]
        fn arbitrary_maps_contain_one_value_for_every_key(map in any::<crate::TotalMap<Key, i32>>()) {
            let entries = [
                (Key::First, map[Key::First]),
                (Key::Second, map[Key::Second]),
                (Key::Third, map[Key::Third]),
            ];

            prop_assert_eq!(crate::TotalMap::try_new(entries).unwrap(), map);
        }
    }
}
