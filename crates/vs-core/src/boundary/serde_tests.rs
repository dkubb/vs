use super::{
    ConjunctionDispatch, DeserializeRule, DisjunctionCapDispatch, DisjunctionErrors,
    MAX_PREALLOC_BYTES, MappedWireError, PairCapDispatch, StreamingCap, cautious_vec_capacity,
    closed_set, conjunction_streaming_cap, deserialize_closed_set,
    deserialize_conjunction_dispatch, deserialize_disjunction_capped_witness_dispatch,
    deserialize_pair_capped_dispatch, deserialize_pair_capped_witness_dispatch,
    disjunction_streaming_cap, fmt_closed_set_expecting, fmt_disjunction_errors,
    max_utf8_bytes_for_chars, overflow_str_prefix, parse_then_refine, parse_then_refine_with_err,
    select_disjunction_cap_dispatch, serialize_closed_set,
};
use crate::algebra::total_map::TotalMap;
use crate::composition::{All, AllLift, And, AndLift, Any, ErrorLift, IdLift, LiftErr, MapErr, Or};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{Rejected, VerifiedErrorMapper};
use crate::kernel::traits::{Check, Filter, Model, Opaque, Rule, SpecRule};
use crate::primitive::closed_set_witnesses::WitnessStatus;
use crate::primitive::collection::{
    AllItems, AndCollection, AnyOf, CollectionError, CollectionLenLift, Distinct, IdentityKey,
    ItemPredicate, LenItems, NonEmptyVec, NoneOf, Sorted, UniqueByKey,
};
use crate::primitive::duration::{DurationAtLeast, DurationAtMost, DurationInRange};
use crate::primitive::index::IndexBelow;
use crate::primitive::map::{AllKeys, AllMap, AllValues, LenEntries, MapError, MapLenLift};
use crate::primitive::net::{HostPort, NonLoopback, NonMulticast, NonUnspecified};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, Not, NotEqualTo,
    NumericError, Positive, Within, Xor,
};
use crate::primitive::path::{NormalRelativePath, PathError, RelativePath};
use crate::primitive::string::{
    AsciiAlphanumeric, BoundedLine, BoundedText, EachChar, FirstChar, IdentStart, LenBytes,
    LenChars, NonEmpty, StringError,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{HexFixedAny, HexFixedLower, HexFixedNormalized};
use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString as _};
use alloc::vec::Vec;
use core::cell::Cell;
use core::convert::Infallible;
use core::fmt::{self, Debug, Display, Formatter, Write as _};
use core::net::{IpAddr, Ipv4Addr, SocketAddr};
use core::time::Duration;
use serde::Serialize as _;
use serde::de::{Deserialize as _, DeserializeOwned};

// ─── Test helpers ────────────────────────────────────────────────────────────

fn assert_de_err<T: DeserializeOwned + Debug>(json: &str, needle: &str) {
    let err = serde_json::from_str::<T>(json).expect_err("expected deserialization failure");
    assert!(
        err.to_string().contains(needle),
        "input {json}: expected {needle:?} in {err}",
    );
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EvenErr;

impl Model for EvenErr {
    type M = Self;
}

impl Display for EvenErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("must be even")
    }
}

struct EvenCheck;

impl Check<i32> for EvenCheck {
    type Error = EvenErr;

    fn check(v: &i32) -> Result<(), EvenErr> {
        if (*v & 1) == 0 { Ok(()) } else { Err(EvenErr) }
    }
}

struct NegPred;

impl ItemPredicate<i32> for NegPred {
    fn matches(item: &i32) -> bool {
        *item < 0
    }
}

struct EqPred<const TARGET: i32>;

impl<const TARGET: i32> ItemPredicate<i32> for EqPred<TARGET> {
    fn matches(item: &i32) -> bool {
        *item == TARGET
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CustomMappedErr;

impl Model for CustomMappedErr {
    type M = Self;
}

impl Display for CustomMappedErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("custom domain range error")
    }
}

struct CustomNumericMapper;

impl VerifiedErrorMapper<i32, Within<1, 10>> for CustomNumericMapper {
    type Error = CustomMappedErr;

    fn map_error(rejected: Rejected<i32, Within<1, 10>>) -> CustomMappedErr {
        let _err = rejected.into_err();
        CustomMappedErr
    }
}

struct LimitedWriter {
    remaining: usize,
}

impl fmt::Write for LimitedWriter {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if s.len() > self.remaining {
            return Err(fmt::Error);
        }
        self.remaining = self.remaining.checked_sub(s.len()).ok_or(fmt::Error)?;
        Ok(())
    }
}

/// Custom `SeqAccess` with a forged `size_hint` and infinite element stream to
/// verify `LenItemsSeqVisitor` clamps capacity and aborts at `MAX + 1`.
struct InfiniteSeqDeserializer<'cell> {
    hint: Option<usize>,
    pulled: &'cell Cell<usize>,
}

struct InfiniteSeqAccess<'cell> {
    hint: Option<usize>,
    pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::SeqAccess<'de> for InfiniteSeqAccess<'_> {
    type Error = serde::de::value::Error;

    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
    where
        T: serde::de::DeserializeSeed<'de>,
    {
        let next = self.pulled.get().checked_add(1).expect("test pull counter");
        self.pulled.set(next);
        seed.deserialize(serde::de::value::I32Deserializer::new(1))
            .map(Some)
    }

    fn size_hint(&self) -> Option<usize> {
        self.hint
    }
}

impl<'de> serde::Deserializer<'de> for InfiniteSeqDeserializer<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_seq(InfiniteSeqAccess {
            hint: self.hint,
            pulled: self.pulled,
        })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

/// Custom `MapAccess` yielding ascending distinct `i32` keys forever, tracking
/// exact key and value pull counts.
struct InfiniteMapDeserializer<'cell> {
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

struct InfiniteMapAccess<'cell> {
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::MapAccess<'de> for InfiniteMapAccess<'_> {
    type Error = serde::de::value::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: serde::de::DeserializeSeed<'de>,
    {
        let count = self
            .keys_pulled
            .get()
            .checked_add(1)
            .expect("test key counter");
        self.keys_pulled.set(count);
        let key = i32::try_from(count).map_err(serde::de::Error::custom)?;
        seed.deserialize(serde::de::value::I32Deserializer::new(key))
            .map(Some)
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::DeserializeSeed<'de>,
    {
        let count = self
            .vals_pulled
            .get()
            .checked_add(1)
            .expect("test val counter");
        self.vals_pulled.set(count);
        seed.deserialize(serde::de::value::I32Deserializer::new(1))
    }
}

impl<'de> serde::Deserializer<'de> for InfiniteMapDeserializer<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_map(InfiniteMapAccess {
            keys_pulled: self.keys_pulled,
            vals_pulled: self.vals_pulled,
        })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

/// Custom `MapAccess` yielding infinite `"active"` duplicate keys for
/// `TotalMap` hard-duplicate-abort verification.
struct InfiniteDupClosedSetMap<'cell> {
    pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::MapAccess<'de> for InfiniteDupClosedSetMap<'_> {
    type Error = serde::de::value::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: serde::de::DeserializeSeed<'de>,
    {
        let next = self.pulled.get().checked_add(1).expect("dup key counter");
        self.pulled.set(next);
        seed.deserialize(serde::de::value::StrDeserializer::new("active"))
            .map(Some)
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::DeserializeSeed<'de>,
    {
        seed.deserialize(serde::de::value::U32Deserializer::new(1))
    }
}

impl<'de> serde::Deserializer<'de> for InfiniteDupClosedSetMap<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_map(self)
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

/// Minimal failing serializer for testing `TotalMap::serialize`'s `?`
/// branches (`serialize_map` failure and `serialize_entry` failure).
#[derive(Debug)]
struct FailSerErr;

impl Display for FailSerErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("serializer failed")
    }
}

impl core::error::Error for FailSerErr {}

impl serde::ser::Error for FailSerErr {
    fn custom<T: Display>(_msg: T) -> Self {
        Self
    }
}

#[derive(Clone, Copy)]
enum MapSerMode {
    FailStart,
    FailEntry,
    Succeed,
}

struct FailingMapSerializer {
    mode: MapSerMode,
}

struct FailingSerializeMap {
    fail_entry: bool,
}

impl serde::ser::SerializeMap for FailingSerializeMap {
    type Ok = ();
    type Error = FailSerErr;

    fn serialize_key<T: ?Sized + serde::Serialize>(&mut self, _key: &T) -> Result<(), FailSerErr> {
        if self.fail_entry {
            Err(FailSerErr)
        } else {
            Ok(())
        }
    }

    fn serialize_value<T: ?Sized + serde::Serialize>(
        &mut self,
        _val: &T,
    ) -> Result<(), FailSerErr> {
        if self.fail_entry {
            Err(FailSerErr)
        } else {
            Ok(())
        }
    }

    fn end(self) -> Result<(), FailSerErr> {
        Ok(())
    }
}

impl serde::Serializer for FailingMapSerializer {
    type Ok = ();
    type Error = FailSerErr;
    type SerializeSeq = serde::ser::Impossible<(), FailSerErr>;
    type SerializeTuple = serde::ser::Impossible<(), FailSerErr>;
    type SerializeTupleStruct = serde::ser::Impossible<(), FailSerErr>;
    type SerializeTupleVariant = serde::ser::Impossible<(), FailSerErr>;
    type SerializeMap = FailingSerializeMap;
    type SerializeStruct = serde::ser::Impossible<(), FailSerErr>;
    type SerializeStructVariant = serde::ser::Impossible<(), FailSerErr>;

    fn serialize_map(self, _len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        match self.mode {
            MapSerMode::FailStart => Err(FailSerErr),
            MapSerMode::FailEntry => Ok(FailingSerializeMap { fail_entry: true }),
            MapSerMode::Succeed => Ok(FailingSerializeMap { fail_entry: false }),
        }
    }

    fn serialize_bool(self, _v: bool) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_i8(self, _v: i8) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_i16(self, _v: i16) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_i32(self, _v: i32) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_i64(self, _v: i64) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_u8(self, _v: u8) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_u16(self, _v: u16) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_u32(self, _v: u32) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_u64(self, _v: u64) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_f32(self, _v: f32) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_f64(self, _v: f64) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_char(self, _v: char) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_str(self, _v: &str) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_bytes(self, _v: &[u8]) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_none(self) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_some<T: ?Sized + serde::Serialize>(self, _v: &T) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_unit(self) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_unit_struct(self, _name: &'static str) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_unit_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
    ) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_newtype_struct<T: ?Sized + serde::Serialize>(
        self,
        _name: &'static str,
        _value: &T,
    ) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_newtype_variant<T: ?Sized + serde::Serialize>(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _value: &T,
    ) -> Result<(), FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_seq(self, _len: Option<usize>) -> Result<Self::SerializeSeq, FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_tuple(self, _len: usize) -> Result<Self::SerializeTuple, FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleStruct, FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleVariant, FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStruct, FailSerErr> {
        Err(FailSerErr)
    }
    fn serialize_struct_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStructVariant, FailSerErr> {
        Err(FailSerErr)
    }
}

// ─── 1. Numeric & Index ──────────────────────────────────────────────────────

#[test]
fn numeric_and_index_rules_round_trip_and_reject() {
    type XorRule = Xor<AtLeast<10>, AtMost<20>>;

    let ok: Refined<i32, Within<0, 100>> = serde_json::from_str("42").expect("within");
    assert_eq!(serde_json::to_string(&ok).expect("ser"), "42");
    assert_de_err::<Refined<i32, Within<0, 100>>>("101", "not in admissible range");
    assert_de_err::<Refined<i32, Within<0, 100>>>(r#""bad""#, "invalid type");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, AtLeast<5>>>("5")
            .expect("at_least")
            .as_inner(),
        5
    );
    assert_de_err::<Refined<i32, AtLeast<5>>>("4", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, AtMost<5>>>("5")
            .expect("at_most")
            .as_inner(),
        5
    );
    assert_de_err::<Refined<i32, AtMost<5>>>("6", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, GreaterThan<5>>>("6")
            .expect("gt")
            .as_inner(),
        6
    );
    assert_de_err::<Refined<i32, GreaterThan<5>>>("5", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, LessThan<5>>>("4")
            .expect("lt")
            .as_inner(),
        4
    );
    assert_de_err::<Refined<i32, LessThan<5>>>("5", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, EqualTo<7>>>("7")
            .expect("eq")
            .as_inner(),
        7
    );
    assert_de_err::<Refined<i32, EqualTo<7>>>("8", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, Not<EqualTo<7>>>>("8")
            .expect("not")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, NotEqualTo<7>>>("7", "not in admissible range");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, NonZero>>("-1")
            .expect("nonzero")
            .as_inner(),
        -1
    );
    assert_eq!(
        *serde_json::from_str::<Refined<i32, Positive>>("1")
            .expect("pos")
            .as_inner(),
        1
    );
    assert_eq!(
        *serde_json::from_str::<Refined<i32, Negative>>("-1")
            .expect("neg")
            .as_inner(),
        -1
    );

    assert_eq!(
        *serde_json::from_str::<Refined<i32, XorRule>>("5")
            .expect("xor")
            .as_inner(),
        5
    );
    assert_de_err::<Refined<i32, XorRule>>("15", "not in admissible range");

    let idx: Refined<usize, IndexBelow<4>> = serde_json::from_str("3").expect("idx ok");
    assert_eq!(serde_json::to_string(&idx).expect("ser idx"), "3");
    assert_de_err::<Refined<usize, IndexBelow<4>>>("4", "index 4 is not below its upper bound");
}

// ─── 2. Strings & Transformers ───────────────────────────────────────────────

#[test]
fn string_and_transformer_rules_round_trip_and_reject() {
    let lc: Refined<String, LenChars<2, 4>> = serde_json::from_str(r#""ab""#).expect("lc");
    assert_eq!(serde_json::to_string(&lc).expect("ser"), r#""ab""#);
    assert_de_err::<Refined<String, LenChars<2, 4>>>(r#""a""#, "character");

    let lb: Refined<String, LenBytes<1, 3>> = serde_json::from_str(r#""hi""#).expect("lb");
    assert_eq!(lb.as_inner(), "hi");
    assert_de_err::<Refined<String, LenBytes<1, 3>>>(r#""abcd""#, "byte");

    let ne: Refined<&str, NonEmpty> = serde_json::from_str(r#""ok""#).expect("borrowed ne");
    assert_eq!(*ne.as_inner(), "ok");
    assert_de_err::<Refined<String, NonEmpty>>(r#""""#, "empty");

    let ec: Refined<String, EachChar<AsciiAlphanumeric>> =
        serde_json::from_str(r#""abc123""#).expect("each_char");
    assert_eq!(ec.as_inner(), "abc123");
    assert_de_err::<Refined<String, EachChar<AsciiAlphanumeric>>>(r#""a!""#, "character");

    let fc: Refined<String, FirstChar<IdentStart>> =
        serde_json::from_str(r#""_x""#).expect("first_char");
    assert_eq!(fc.as_inner(), "_x");
    assert_de_err::<Refined<String, FirstChar<IdentStart>>>(r#""9x""#, "first");

    let bl: Refined<String, BoundedLine<10>> = serde_json::from_str(r#""hello""#).expect("line");
    assert_eq!(bl.as_inner(), "hello");
    let bt: Refined<String, BoundedText<10>> = serde_json::from_str(r#""a\nb""#).expect("text");
    assert_eq!(bt.as_inner(), "a\nb");

    let trimmed: Refined<String, Trim<NonEmpty>> =
        serde_json::from_str(r#""  hi  ""#).expect("trim");
    assert_eq!(trimmed.as_inner(), "hi");
    let re_encoded = serde_json::to_string(&trimmed).expect("re-encode");
    let re_decoded: Refined<String, Trim<NonEmpty>> =
        serde_json::from_str(&re_encoded).expect("re-decode");
    assert_eq!(re_decoded, trimmed);
    assert_de_err::<Refined<String, Trim<NonEmpty>>>(r#""   ""#, "empty");

    let trimmed_cow: Refined<Cow<'_, str>, Trim<NonEmpty>> =
        serde_json::from_str(r#"" ok ""#).expect("trim cow");
    assert_eq!(trimmed_cow.as_inner(), "ok");

    let lower: Refined<Box<str>, AsciiLowercase<NonEmpty>> =
        serde_json::from_str(r#""AbC""#).expect("lower");
    assert_eq!(&**lower.as_inner(), "abc");
    assert_de_err::<Refined<String, AsciiLowercase<NonEmpty>>>(r#""""#, "empty");

    let upper: Refined<String, AsciiUppercase<NonEmpty>> =
        serde_json::from_str(r#""aBc""#).expect("upper");
    assert_eq!(upper.as_inner(), "ABC");
    assert_de_err::<Refined<String, AsciiUppercase<NonEmpty>>>(r#""""#, "empty");

    #[cfg(feature = "hex")]
    {
        let hlow: Refined<String, HexFixedLower<4>> =
            serde_json::from_str(r#""dead""#).expect("hex lower");
        assert_eq!(hlow.as_inner(), "dead");
        assert_de_err::<Refined<String, HexFixedLower<4>>>(r#""DEAD""#, "character");

        let hany: Refined<String, HexFixedAny<4>> =
            serde_json::from_str(r#""DeAd""#).expect("hex any");
        assert_eq!(hany.as_inner(), "DeAd");
        assert_de_err::<Refined<String, HexFixedAny<4>>>(r#""de""#, "hex");

        let hnorm: Refined<String, HexFixedNormalized<4>> =
            serde_json::from_str(r#""BEEF""#).expect("hex norm");
        assert_eq!(hnorm.as_inner(), "beef");
    }
}

// ─── 3. Collections & Streaming `LenItems` ───────────────────────────────────

#[test]
fn len_items_streaming_bounds_and_abort_at_max_plus_one() {
    type Bounded = Refined<Vec<i32>, LenItems<2, 4>>;

    let min_ok: Bounded = serde_json::from_str("[1,2]").expect("min");
    assert_eq!(serde_json::to_string(&min_ok).expect("ser"), "[1,2]");
    let max_ok: Bounded = serde_json::from_str("[1,2,3,4]").expect("max");
    assert_eq!(max_ok.as_inner(), &[1, 2, 3, 4]);

    assert_de_err::<Bounded>("[1]", "collection length 1 is out of allowed range");
    assert_de_err::<Bounded>(
        "[1,2,3,4,5,6]",
        "collection length 5 is out of allowed range",
    );

    let empty: Refined<Vec<i32>, LenItems<0, 0>> = serde_json::from_str("[]").expect("max 0 empty");
    assert_eq!(empty.as_inner().len(), 0);
    assert_de_err::<Refined<Vec<i32>, LenItems<0, 0>>>(
        "[1]",
        "collection length 1 is out of allowed range",
    );

    assert_de_err::<Bounded>("42", "expected a sequence");
    assert_de_err::<Bounded>(r#"[1,"x"]"#, "invalid type: string");
    let bad_at_overflow =
        serde_json::from_str::<Bounded>("[1,2,3,4,").expect_err("malformed at max+1");
    assert!(bad_at_overflow.is_eof());

    let pulled = Cell::new(0);
    let de = InfiniteSeqDeserializer {
        hint: Some(usize::MAX),
        pulled: &pulled,
    };
    let err = Bounded::deserialize(de).expect_err("infinite seq must abort");
    assert_eq!(
        err.to_string(),
        "collection length 5 is out of allowed range"
    );
    assert_eq!(pulled.get(), 5);

    serde_test::assert_ser_tokens(
        &min_ok,
        &[
            serde_test::Token::Seq { len: Some(2) },
            serde_test::Token::I32(1),
            serde_test::Token::I32(2),
            serde_test::Token::SeqEnd,
        ],
    );
    serde_test::assert_de_tokens(
        &min_ok,
        &[
            serde_test::Token::Seq { len: Some(2) },
            serde_test::Token::I32(1),
            serde_test::Token::I32(2),
            serde_test::Token::SeqEnd,
        ],
    );
    // Aborts on the `(MAX + 1)`-th element token without consuming `SeqEnd`.
    serde_test::assert_de_tokens_error::<Refined<Vec<i32>, NonEmptyVec<1>>>(
        &[
            serde_test::Token::Seq { len: Some(2) },
            serde_test::Token::I32(1),
            serde_test::Token::I32(2),
        ],
        "collection length 2 is out of allowed range",
    );
}

#[test]
fn non_streaming_collection_rules_round_trip_and_reject() {
    let all_ok: Refined<Vec<i32>, AllItems<Within<1, 5>>> =
        serde_json::from_str("[1,3,5]").expect("all_items");
    assert_eq!(all_ok.as_inner(), &[1, 3, 5]);
    assert_de_err::<Refined<Vec<i32>, AllItems<Within<1, 5>>>>("[1,9]", "index 1");

    let uniq: Refined<Vec<i32>, UniqueByKey<IdentityKey>> =
        serde_json::from_str("[1,2,3]").expect("uniq");
    assert_eq!(uniq.as_inner(), &[1, 2, 3]);
    assert_de_err::<Refined<Vec<i32>, UniqueByKey<IdentityKey>>>("[1,1]", "duplicate");

    let dist: Refined<Vec<i32>, Distinct> = serde_json::from_str("[3,1,2]").expect("distinct");
    assert_eq!(dist.as_inner(), &[3, 1, 2]);
    assert_de_err::<Refined<Vec<i32>, Distinct>>("[1,2,1]", "duplicate");

    let sorted: Refined<Vec<i32>, Sorted> = serde_json::from_str("[1,2,3]").expect("sorted");
    assert_eq!(sorted.as_inner(), &[1, 2, 3]);
    assert_de_err::<Refined<Vec<i32>, Sorted>>("[2,1]", "unsorted");

    let none_of: Refined<Vec<i32>, NoneOf<NegPred>> =
        serde_json::from_str("[0,1,2]").expect("none_of");
    assert_eq!(none_of.as_inner(), &[0, 1, 2]);
    assert_de_err::<Refined<Vec<i32>, NoneOf<NegPred>>>("[0,-1]", "forbidden");

    let any_of: Refined<Vec<i32>, AnyOf<NegPred>> = serde_json::from_str("[0,-1]").expect("any_of");
    assert_eq!(any_of.as_inner(), &[0, -1]);
    assert_de_err::<Refined<Vec<i32>, AnyOf<NegPred>>>("[0,1]", "matched");
}

// ─── 4. Maps & Streaming `LenEntries` (Duplicates / Drain / Precedence) ──────

#[test]
fn len_entries_streaming_duplicates_precedence_and_abort() {
    type Bounded = Refined<BTreeMap<i32, i32>, LenEntries<2, 4>>;

    let min_ok: Bounded = serde_json::from_str(r#"{"1":10,"2":20}"#).expect("min");
    assert_eq!(
        serde_json::to_string(&min_ok).expect("ser"),
        r#"{"1":10,"2":20}"#
    );
    let max_ok: Bounded = serde_json::from_str(r#"{"1":10,"2":20,"3":30,"4":40}"#).expect("max");
    assert_eq!(max_ok.as_inner().len(), 4);

    assert_de_err::<Bounded>(r#"{"1":10}"#, "map length 1 out of range");
    assert_de_err::<Bounded>(
        r#"{"1":10,"2":20,"3":30,"4":40,"5":50}"#,
        "map length 5 out of range",
    );

    // Duplicate keys collapse last-wins AT MAX boundary (5 wire pairs, 4 distinct)
    let dup_max: Bounded =
        serde_json::from_str(r#"{"1":10,"2":20,"3":30,"4":40,"1":99}"#).expect("dup at max");
    assert_eq!(dup_max.as_inner().get(&1), Some(&99));
    assert_eq!(dup_max.as_inner().len(), 4);

    // Duplicate keys under MIN still reject on distinct count (1 < 2)
    assert_de_err::<Bounded>(r#"{"1":10,"1":20}"#, "map length 1 out of range");

    // Duplicate-key flood (> 2 * MAX = 8 wire entries) aborts via WireCapExceeded
    // without decoding the 9th value (also covers WireCapExceeded in the primary
    // `serde_json` monomorphization of `LenEntriesMapVisitor`).
    assert_de_err::<Bounded>(
        r#"{"1":1,"1":2,"1":3,"1":4,"1":5,"1":6,"1":7,"1":8,"1":"ignored"}"#,
        "exceeded streaming cap of 8",
    );

    // Precedence: bad value inside window surfaces value decode error
    assert_de_err::<Bounded>(
        r#"{"1":10,"2":"x","3":30,"4":40,"5":50}"#,
        "invalid type: string",
    );

    // Precedence: bad value AT MAX + 1 distinct key is bypassed by Drain
    assert_de_err::<Bounded>(
        r#"{"1":10,"2":20,"3":30,"4":40,"5":"x"}"#,
        "map length 5 out of range",
    );

    // Precedence: bad key inside window surfaces key decode error
    assert_de_err::<Bounded>(r#"{"1":10,"bad":20}"#, "expected key to be a number");

    // MIN = MAX = 0
    let empty: Refined<BTreeMap<i32, i32>, LenEntries<0, 0>> =
        serde_json::from_str("{}").expect("max 0 empty");
    assert!(empty.as_inner().is_empty());
    assert_de_err::<Refined<BTreeMap<i32, i32>, LenEntries<0, 0>>>(
        r#"{"1":10,"2":20}"#,
        "map length 1 out of range",
    );

    assert_de_err::<Bounded>("5", "expected a map");

    // Infinite distinct MapAccess aborts at MAX + 1 = 5 keys, 4 values
    let keys_pulled = Cell::new(0);
    let vals_pulled = Cell::new(0);
    let de = InfiniteMapDeserializer {
        keys_pulled: &keys_pulled,
        vals_pulled: &vals_pulled,
    };
    let err = Bounded::deserialize(de).expect_err("infinite map must abort");
    assert_eq!(err.to_string(), "map length 5 out of range");
    assert_eq!(keys_pulled.get(), 5);
    assert_eq!(vals_pulled.get(), 4);

    // Token-level serde_test
    let dup_token_expected: Refined<BTreeMap<i32, i32>, LenEntries<1, 1>> =
        Refined::try_new(BTreeMap::from([(1, 2)])).expect("valid");
    serde_test::assert_de_tokens(
        &dup_token_expected,
        &[
            serde_test::Token::Map { len: Some(2) },
            serde_test::Token::I32(1),
            serde_test::Token::I32(1),
            serde_test::Token::I32(1),
            serde_test::Token::I32(2),
            serde_test::Token::MapEnd,
        ],
    );
    // Aborts on the `(MAX + 1)`-th distinct key token without consuming its
    // value token or `MapEnd`.
    serde_test::assert_de_tokens_error::<Refined<BTreeMap<i32, i32>, LenEntries<0, 1>>>(
        &[
            serde_test::Token::Map { len: Some(2) },
            serde_test::Token::I32(1),
            serde_test::Token::I32(1),
            serde_test::Token::I32(2),
        ],
        "map length 2 out of range",
    );
}

#[test]
fn all_keys_all_values_and_all_four_all_map_forms_serde() {
    type M3 = Refined<
        BTreeMap<i32, String>,
        AllMap<(
            LenEntries<1, 2>,
            AllKeys<Within<1, 5>>,
            AllValues<Trim<NonEmpty>>,
        )>,
    >;
    type M2k = Refined<BTreeMap<i32, i32>, AllMap<(LenEntries<1, 2>, AllKeys<Within<1, 5>>)>>;
    type M2v =
        Refined<BTreeMap<i32, String>, AllMap<(LenEntries<1, 2>, AllValues<Trim<NonEmpty>>)>>;
    type Mkv =
        Refined<BTreeMap<i32, String>, AllMap<(AllKeys<Within<1, 5>>, AllValues<Trim<NonEmpty>>)>>;

    let ak: Refined<BTreeMap<i32, i32>, AllKeys<Within<1, 10>>> =
        serde_json::from_str(r#"{"1":10,"10":20}"#).expect("all_keys");
    assert_eq!(ak.as_inner().len(), 2);
    assert_de_err::<Refined<BTreeMap<i32, i32>, AllKeys<Within<1, 10>>>>(
        r#"{"0":10}"#,
        "invalid map key",
    );

    let av: Refined<BTreeMap<i32, String>, AllValues<Trim<NonEmpty>>> =
        serde_json::from_str(r#"{"1":" hi "}"#).expect("all_values");
    assert_eq!(av.as_inner().get(&1).map(String::as_str), Some("hi"));
    assert_de_err::<Refined<BTreeMap<i32, String>, AllValues<Trim<NonEmpty>>>>(
        r#"{"1":"  "}"#,
        "invalid map value",
    );

    let m3: M3 = serde_json::from_str(r#"{"1":" a "}"#).expect("m3 ok");
    assert_eq!(m3.as_inner().get(&1).map(String::as_str), Some("a"));
    assert_de_err::<M3>(r#"{"1":"a","2":"b","3":"c"}"#, "map length 3 out of range");
    assert_de_err::<M3>(r#"{"9":"a"}"#, "invalid map key at index 0");
    assert_de_err::<M3>(r#"{"1":"  "}"#, "invalid map value at index 0");

    let m2k: M2k = serde_json::from_str(r#"{"2":10}"#).expect("m2k ok");
    assert_eq!(m2k.as_inner().get(&2), Some(&10));
    assert_de_err::<M2k>("{}", "map length 0 out of range");
    assert_de_err::<M2k>(r#"{"9":10}"#, "invalid map key");

    let m2v: M2v = serde_json::from_str(r#"{"1":" ok "}"#).expect("m2v ok");
    assert_eq!(m2v.as_inner().get(&1).map(String::as_str), Some("ok"));
    assert_de_err::<M2v>("{}", "map length 0 out of range");
    assert_de_err::<M2v>(r#"{"1":"   "}"#, "invalid map value");

    let mkv: Mkv = serde_json::from_str(r#"{"1":" ok "}"#).expect("mkv ok");
    assert_eq!(mkv.as_inner().get(&1).map(String::as_str), Some("ok"));
    assert_de_err::<Mkv>(r#"{"9":"ok"}"#, "invalid map key");
}

// ─── 5. Duration, Net, Path, Filter, Opaque ──────────────────────────────────

#[test]
fn duration_net_path_filter_and_opaque_serde() {
    let dur_json = serde_json::to_string(&Duration::from_secs(3)).expect("ser dur");
    let d_min: Refined<Duration, DurationAtLeast<1_000_000_000>> =
        serde_json::from_str(&dur_json).expect("dur min");
    assert_eq!(*d_min.as_inner(), Duration::from_secs(3));
    let d_max: Refined<Duration, DurationAtMost<5_000_000_000>> =
        serde_json::from_str(&dur_json).expect("dur max");
    assert_eq!(*d_max.as_inner(), Duration::from_secs(3));
    let d_rng: Refined<Duration, DurationInRange<1_000_000_000, 5_000_000_000>> =
        serde_json::from_str(&dur_json).expect("dur range");
    assert_eq!(*d_rng.as_inner(), Duration::from_secs(3));
    let zero_json = serde_json::to_string(&Duration::ZERO).expect("ser zero");
    assert_de_err::<Refined<Duration, DurationAtLeast<1>>>(&zero_json, "out of admissible range");

    let ip_ok: Refined<IpAddr, NonLoopback> =
        serde_json::from_str(r#""192.0.2.1""#).expect("non loopback");
    assert_eq!(*ip_ok.as_inner(), IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)));
    assert_de_err::<Refined<IpAddr, NonLoopback>>(r#""127.0.0.1""#, "loopback");
    assert_eq!(
        *serde_json::from_str::<Refined<IpAddr, NonUnspecified>>(r#""192.0.2.1""#)
            .expect("non unspec")
            .as_inner(),
        IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1))
    );
    assert_de_err::<Refined<IpAddr, NonUnspecified>>(r#""0.0.0.0""#, "unspecified");
    assert_eq!(
        *serde_json::from_str::<Refined<IpAddr, NonMulticast>>(r#""192.0.2.1""#)
            .expect("non mcast")
            .as_inner(),
        IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1))
    );
    assert_de_err::<Refined<IpAddr, NonMulticast>>(r#""224.0.0.1""#, "multicast");
    let sock: Refined<SocketAddr, HostPort<NonLoopback>> =
        serde_json::from_str(r#""192.0.2.1:443""#).expect("hostport");
    assert_eq!(sock.as_inner().port(), 443);
    assert_de_err::<Refined<SocketAddr, HostPort<NonLoopback>>>(r#""127.0.0.1:443""#, "loopback");

    let path: Refined<String, RelativePath> =
        serde_json::from_str(r#""dir/file.txt""#).expect("path");
    assert_eq!(path.as_inner(), "dir/file.txt");
    let borrowed_path: Refined<&str, RelativePath> =
        serde_json::from_str(r#""dir/file.txt""#).expect("borrowed path");
    assert_eq!(*borrowed_path.as_inner(), "dir/file.txt");
    assert_de_err::<Refined<String, RelativePath>>(r#""../x""#, "parent");

    let even: Refined<i32, Filter<EvenCheck>> = serde_json::from_str("4").expect("even");
    assert_eq!(*even.as_inner(), 4);
    assert_de_err::<Refined<i32, Filter<EvenCheck>>>("3", "must be even");

    let opaque = Opaque(42_u32);
    let opaque_json = serde_json::to_string(&opaque).expect("ser opaque");
    assert_eq!(opaque_json, "42");
    let opaque_round: Opaque<u32> = serde_json::from_str(&opaque_json).expect("de opaque");
    assert_eq!(opaque_round, opaque);
}

// ─── 6. Composition (`And`, `All 2..=8`, `LiftErr`, `AndLift`, `AllLift 2..=8`, `Or`, `Any 2..=8`, `MapErr`) ─

#[test]
fn and_lift_err_and_lift_map_err_serde() {
    type StreamingAnd = Refined<Vec<i32>, And<LenItems<1, 2>, Distinct>>;
    type Lifted = Refined<
        Vec<i32>,
        LiftErr<LenItems<1, 2>, CollectionLenLift, CollectionError<NumericError>>,
    >;
    type Col =
        Refined<Vec<i32>, AndCollection<LenItems<1, 2>, AllItems<Within<1, 5>>, NumericError>>;
    type ExplicitAndLift = Refined<
        Vec<i32>,
        AndLift<
            LenItems<1, 2>,
            CollectionLenLift,
            AllItems<Within<1, 5>>,
            IdLift,
            CollectionError<NumericError>,
        >,
    >;
    type Mapped = Refined<i32, MapErr<Within<1, 10>, CustomNumericMapper>>;

    let ok: StreamingAnd = serde_json::from_str("[1,2]").expect("and ok");
    assert_eq!(ok.as_inner(), &[1, 2]);
    assert_de_err::<StreamingAnd>("[1,2,3]", "collection length 3 is out of allowed range");
    let pulled = Cell::new(0);
    let de = InfiniteSeqDeserializer {
        hint: None,
        pulled: &pulled,
    };
    assert_eq!(
        StreamingAnd::deserialize(de)
            .expect_err("and overflow")
            .to_string(),
        "collection length 3 is out of allowed range"
    );
    assert_eq!(pulled.get(), 3);
    assert_de_err::<StreamingAnd>("[1,1]", "duplicate");

    let lifted: Lifted = serde_json::from_str("[7]").expect("lifted ok");
    assert_eq!(lifted.as_inner(), &[7]);
    assert_de_err::<Lifted>("[]", "collection length 0 is out of allowed range");

    let col: Col = serde_json::from_str("[1,5]").expect("and_lift ok");
    assert_eq!(col.as_inner(), &[1, 5]);
    assert_de_err::<Col>("[1,2,3]", "collection length 3 is out of allowed range");
    assert_de_err::<Col>("[1,9]", "index 1");

    let explicit: ExplicitAndLift = serde_json::from_str("[2]").expect("explicit and_lift");
    assert_eq!(explicit.as_inner(), &[2]);

    let m_ok: Mapped = serde_json::from_str("5").expect("mapped ok");
    assert_eq!(*m_ok.as_inner(), 5);
    assert_de_err::<Mapped>("99", "custom domain range error");
}

#[test]
fn all_arities_2_through_8_forward_leading_hook() {
    type R2 = All<(AtLeast<1>, AtMost<10>)>;
    type R3 = All<(AtLeast<1>, AtMost<10>, NotEqualTo<2>)>;
    type R4 = All<(AtLeast<1>, AtMost<10>, NotEqualTo<2>, NotEqualTo<3>)>;
    type R5 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
    )>;
    type R6 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
        NotEqualTo<5>,
    )>;
    type R7 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
        NotEqualTo<5>,
        NotEqualTo<6>,
    )>;
    type R8 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
        NotEqualTo<5>,
        NotEqualTo<6>,
        NotEqualTo<7>,
    )>;

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R2>>("8")
            .expect("r2")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R2>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R2>>("11", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R3>>("8")
            .expect("r3")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R3>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R3>>("11", "not in admissible range");
    assert_de_err::<Refined<i32, R3>>("2", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R4>>("8")
            .expect("r4")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R4>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R4>>("2", "not in admissible range");
    assert_de_err::<Refined<i32, R4>>("3", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R5>>("8")
            .expect("r5")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R5>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R5>>("3", "not in admissible range");
    assert_de_err::<Refined<i32, R5>>("4", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R6>>("8")
            .expect("r6")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R6>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R6>>("4", "not in admissible range");
    assert_de_err::<Refined<i32, R6>>("5", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R7>>("8")
            .expect("r7")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R7>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R7>>("5", "not in admissible range");
    assert_de_err::<Refined<i32, R7>>("6", "not in admissible range");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, R8>>("8")
            .expect("r8")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, R8>>("0", "not in admissible range");
    assert_de_err::<Refined<i32, R8>>("6", "not in admissible range");
    assert_de_err::<Refined<i32, R8>>("7", "not in admissible range");
}

#[test]
fn all_lift_arities_2_through_5_forward_leading_hook() {
    type E = CollectionError<NumericError>;
    type L2 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
        ),
        E,
    >;
    type L3 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
        ),
        E,
    >;
    type L4 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
        ),
        E,
    >;
    type L5 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
        ),
        E,
    >;

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L2>>("[6,7,8]")
            .expect("l2")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L2>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L2>>("[99]", "index 0");

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L3>>("[6,7,8]")
            .expect("l3")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L3>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L3>>("[99]", "index 0");
    assert_de_err::<Refined<Vec<i32>, L3>>("[6,6]", "duplicate");

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L4>>("[6,7,8]")
            .expect("l4")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L4>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L4>>("[6,6]", "duplicate");
    assert_de_err::<Refined<Vec<i32>, L4>>("[8,7]", "unsorted");

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L5>>("[6,7,8]")
            .expect("l5")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L5>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L5>>("[8,7]", "unsorted");
    assert_de_err::<Refined<Vec<i32>, L5>>("[2,7]", "forbidden");
}

#[test]
fn all_lift_arities_6_through_8_forward_leading_hook() {
    type E = CollectionError<NumericError>;
    type L6 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
            (NoneOf<EqPred<3>>, CollectionLenLift),
        ),
        E,
    >;
    type L7 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
            (NoneOf<EqPred<3>>, CollectionLenLift),
            (NoneOf<EqPred<4>>, CollectionLenLift),
        ),
        E,
    >;
    type L8 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
            (NoneOf<EqPred<3>>, CollectionLenLift),
            (NoneOf<EqPred<4>>, CollectionLenLift),
            (NoneOf<EqPred<5>>, CollectionLenLift),
        ),
        E,
    >;

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L6>>("[6,7,8]")
            .expect("l6")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L6>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L6>>("[2,7]", "forbidden");
    assert_de_err::<Refined<Vec<i32>, L6>>("[3,7]", "forbidden");

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L7>>("[6,7,8]")
            .expect("l7")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L7>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L7>>("[3,7]", "forbidden");
    assert_de_err::<Refined<Vec<i32>, L7>>("[4,7]", "forbidden");

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, L8>>("[6,7,8]")
            .expect("l8")
            .as_inner(),
        &[6, 7, 8]
    );
    assert_de_err::<Refined<Vec<i32>, L8>>("[]", "collection length 0");
    assert_de_err::<Refined<Vec<i32>, L8>>("[4,7]", "forbidden");
    assert_de_err::<Refined<Vec<i32>, L8>>("[5,7]", "forbidden");
}

#[test]
fn or_and_any_arities_2_through_8_serde() {
    type A2 = Any<(EqualTo<1>, EqualTo<2>)>;
    type A3 = Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>)>;
    type A4 = Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>, EqualTo<4>)>;
    type A5 = Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>, EqualTo<4>, EqualTo<5>)>;
    type A6 = Any<(
        EqualTo<1>,
        EqualTo<2>,
        EqualTo<3>,
        EqualTo<4>,
        EqualTo<5>,
        EqualTo<6>,
    )>;
    type A7 = Any<(
        EqualTo<1>,
        EqualTo<2>,
        EqualTo<3>,
        EqualTo<4>,
        EqualTo<5>,
        EqualTo<6>,
        EqualTo<7>,
    )>;
    type A8 = Any<(
        EqualTo<1>,
        EqualTo<2>,
        EqualTo<3>,
        EqualTo<4>,
        EqualTo<5>,
        EqualTo<6>,
        EqualTo<7>,
        EqualTo<8>,
    )>;

    let or_ok: Refined<i32, Or<EqualTo<1>, EqualTo<2>>> = serde_json::from_str("2").expect("or ok");
    assert_eq!(*or_ok.as_inner(), 2);
    assert_de_err::<Refined<i32, Or<EqualTo<1>, EqualTo<2>>>>(
        "9",
        "none of the branches accepted:",
    );
    assert_de_err::<Refined<i32, Or<EqualTo<1>, EqualTo<2>>>>(r#""x""#, "invalid type");

    assert_eq!(
        *serde_json::from_str::<Refined<i32, A2>>("2")
            .expect("a2")
            .as_inner(),
        2
    );
    assert_de_err::<Refined<i32, A2>>("9", "none of the branches accepted:");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, A3>>("3")
            .expect("a3")
            .as_inner(),
        3
    );
    assert_de_err::<Refined<i32, A3>>("9", "none of the branches accepted:");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, A4>>("4")
            .expect("a4")
            .as_inner(),
        4
    );
    assert_de_err::<Refined<i32, A4>>("9", "none of the branches accepted:");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, A5>>("5")
            .expect("a5")
            .as_inner(),
        5
    );
    assert_de_err::<Refined<i32, A5>>("9", "none of the branches accepted:");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, A6>>("6")
            .expect("a6")
            .as_inner(),
        6
    );
    assert_de_err::<Refined<i32, A6>>("9", "none of the branches accepted:");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, A7>>("7")
            .expect("a7")
            .as_inner(),
        7
    );
    assert_de_err::<Refined<i32, A7>>("9", "none of the branches accepted:");
    assert_eq!(
        *serde_json::from_str::<Refined<i32, A8>>("8")
            .expect("a8")
            .as_inner(),
        8
    );
    assert_de_err::<Refined<i32, A8>>("9", "none of the branches accepted:");
}

#[test]
fn disjunction_display_error_paths() {
    struct DirectFmt;
    impl Display for DirectFmt {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            fmt_disjunction_errors(f, &mut core::iter::empty())
        }
    }

    let errs = [EvenErr, EvenErr];
    let rendered = format!("{}", DisjunctionErrors(&errs));
    assert_eq!(
        rendered,
        "none of the branches accepted: must be even; must be even"
    );
    for limit in 0..rendered.len() {
        let mut writer = LimitedWriter { remaining: limit };
        let fmt_err = write!(writer, "{}", DisjunctionErrors(&errs))
            .expect_err("truncated DisjunctionErrors write must fail");
        assert_eq!(fmt_err, fmt::Error);
    }
    let mut out = String::new();
    write!(out, "{DirectFmt}").expect("empty disjunction fmt");
    assert_eq!(out, "none of the branches accepted: ");
}

// ─── 7. `ClosedSet` & `TotalMap` ─────────────────────────────────────────────

#[derive(Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct WrappedStatus {
    #[serde(with = "closed_set")]
    status: WitnessStatus,
}

#[test]
fn closed_set_and_total_map_serde_including_error_paths() {
    struct ExpectingFmt;
    impl Display for ExpectingFmt {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            fmt_closed_set_expecting(f, 2, &mut ["a", "b"].into_iter())
        }
    }

    let wrapped = WrappedStatus {
        status: WitnessStatus::Active,
    };
    let json = serde_json::to_string(&wrapped).expect("ser wrapped");
    assert_eq!(json, r#"{"status":"active"}"#);
    let round: WrappedStatus = serde_json::from_str(&json).expect("de wrapped");
    assert_eq!(round, wrapped);

    let mut buf = Vec::new();
    let mut ser = serde_json::Serializer::new(&mut buf);
    serialize_closed_set(&WitnessStatus::Pending, &mut ser).expect("ser closed");
    assert_eq!(buf, br#""pending""#);
    let mut de = serde_json::Deserializer::from_slice(&buf);
    assert_eq!(
        deserialize_closed_set::<WitnessStatus, _>(&mut de).expect("de closed"),
        WitnessStatus::Pending
    );

    let mut bad_de = serde_json::Deserializer::from_str("42");
    let non_str =
        deserialize_closed_set::<WitnessStatus, _>(&mut bad_de).expect_err("non-string closed set");
    assert!(
        non_str
            .to_string()
            .contains(r#"expected one of "active", "pending", "closed""#)
    );

    let mut zero_writer = LimitedWriter { remaining: 0 };
    assert_eq!(
        write!(zero_writer, "{ExpectingFmt}").expect_err("write_str prefix failure"),
        fmt::Error
    );

    let map = TotalMap::try_new([
        (WitnessStatus::Closed, 30_u32),
        (WitnessStatus::Active, 10),
        (WitnessStatus::Pending, 20),
    ])
    .expect("valid total map");
    let map_json = serde_json::to_string(&map).expect("ser total map");
    assert_eq!(map_json, r#"{"active":10,"pending":20,"closed":30}"#);
    let map_round: TotalMap<WitnessStatus, u32> =
        serde_json::from_str(&map_json).expect("de total map");
    assert_eq!(map_round, map);

    assert_de_err::<TotalMap<WitnessStatus, u32>>(
        r#"{"active":10,"closed":30}"#,
        r#"missing value for key "pending""#,
    );
    assert_de_err::<TotalMap<WitnessStatus, u32>>(
        r#"{"active":10,"active":11,"pending":20,"closed":30}"#,
        r#"duplicate value for key "active""#,
    );
    assert_de_err::<TotalMap<WitnessStatus, u32>>(
        r#"{"active":10,"bogus":1,"pending":20,"closed":30}"#,
        r#"invalid value "bogus""#,
    );
    assert_de_err::<TotalMap<WitnessStatus, u32>>(
        r#"{"active":"nope","pending":20,"closed":30}"#,
        "invalid type: string",
    );
    assert_de_err::<TotalMap<WitnessStatus, u32>>(
        "[]",
        "expected a map with exactly one value for each of 3 declared keys",
    );

    // Infinite duplicate wire map aborts immediately on the 2nd key!
    let pulled = Cell::new(0);
    let inf_dup = InfiniteDupClosedSetMap { pulled: &pulled };
    let inf_err =
        TotalMap::<WitnessStatus, u32>::deserialize(inf_dup).expect_err("infinite dup must abort");
    assert_eq!(inf_err.to_string(), r#"duplicate value for key "active""#);
    assert_eq!(pulled.get(), 2);

    // Exercise both `?` error branches and `end()` in a single `TotalMap::serialize` monomorphization
    assert_eq!(
        map.serialize(FailingMapSerializer {
            mode: MapSerMode::FailStart,
        })
        .expect_err("serialize_map failure")
        .to_string(),
        "serializer failed"
    );
    assert_eq!(
        map.serialize(FailingMapSerializer {
            mode: MapSerMode::FailEntry,
        })
        .expect_err("serialize_entry failure")
        .to_string(),
        "serializer failed"
    );
    map.serialize(FailingMapSerializer {
        mode: MapSerMode::Succeed,
    })
    .expect("serialize_map success");
}

#[test]
fn direct_deserialize_rule_trait_entry_point_works() {
    let mut de = serde_json::Deserializer::from_str("42");
    let refined = <Within<0, 100> as DeserializeRule<'_, i32>>::deserialize_refined(&mut de)
        .expect("direct trait call");
    assert_eq!(*refined.as_inner(), 42);
}

#[test]
fn mapped_wire_error_and_parse_then_refine_with_err_render_exact_messages() {
    use super::{FormatArrayWireError as _, FormatDisplayWireError as _, WireErrorRef};

    let mapped: MappedWireError<&str, &str> = MappedWireError::Mapped("domain err");
    let source: MappedWireError<&str, &str> = MappedWireError::Source("raw err");
    assert_eq!(mapped.to_string(), "domain err");
    assert_eq!(source.to_string(), "raw err");

    // Autoref wire-source formatter preserves `Display` for single errors and
    // formats disjunction `[E; N]` arrays via `DisjunctionErrors`.
    let single_wrap = WireErrorRef(&"plain display");
    assert_eq!((&single_wrap).format_wire_error(), "plain display");
    let disj = [
        crate::primitive::StringError::Empty,
        crate::primitive::StringError::BadFirstChar,
    ];
    let array_wrap = WireErrorRef(&disj);
    let rendered = array_wrap.format_wire_error();
    assert!(rendered.contains("empty string"));
    assert!(rendered.contains("first character not admissible"));

    let mut ok_de = serde_json::Deserializer::from_str("5");
    let ok = parse_then_refine_with_err::<i32, Within<1, 10>, _, _, _>(&mut ok_de, |err| {
        format!("mapped:{err}")
    })
    .expect("valid within");
    assert_eq!(*ok.as_inner(), 5);

    let mut bad_de = serde_json::Deserializer::from_str("99");
    let err = parse_then_refine_with_err::<i32, Within<1, 10>, _, _, _>(&mut bad_de, |e| {
        format!("mapped:{e}")
    })
    .expect_err("reject 99");
    assert!(err.to_string().contains("mapped:"));
    assert!(err.to_string().contains("not in admissible range"));

    // Default `DeserializeRule::deserialize_refined_with_err` on `Within` and `Or`.
    let mut def_de = serde_json::Deserializer::from_str("99");
    let def_err = <Within<1, 10> as DeserializeRule<'_, i32>>::deserialize_refined_with_err(
        &mut def_de,
        |e| format!("def:{e}"),
    )
    .expect_err("default reject");
    assert!(def_err.to_string().contains("def:"));

    let mut disj_de = serde_json::Deserializer::from_str("99");
    let or_err =
        <Or<EqualTo<1>, EqualTo<2>> as DeserializeRule<'_, i32>>::deserialize_refined_with_err(
            &mut disj_de,
            |errs| format!("or-mapped:{}:{}", errs[0], errs[1]),
        )
        .expect_err("or reject");
    assert!(or_err.to_string().contains("or-mapped:"));
}

fn prefix_mapped<E: Display>(err: E) -> String {
    format!("mapped:{err}")
}

fn assert_mapped_ok<T, R>(json: &str) -> Refined<T, R>
where
    T: crate::kernel::traits::StableModel + DeserializeOwned,
    R: for<'de> DeserializeRule<'de, T>,
    R::Error: Display,
{
    let mut de = serde_json::Deserializer::from_str(json);
    R::deserialize_refined_with_err(&mut de, prefix_mapped).expect("expected ok")
}

fn assert_mapped_err<T, R>(json: &str, needle: &str)
where
    T: crate::kernel::traits::StableModel + DeserializeOwned + Debug,
    R: for<'de> DeserializeRule<'de, T>,
    R::Error: Display,
{
    let mut de = serde_json::Deserializer::from_str(json);
    let err = R::deserialize_refined_with_err(&mut de, prefix_mapped)
        .expect_err("expected mapped rejection");
    let msg = err.to_string();
    assert!(
        msg.contains("mapped:") && msg.contains(needle),
        "input {json}: expected mapped + {needle:?} in {msg}",
    );
}

#[test]
fn streaming_len_items_len_entries_and_all_map_preserve_bounds_with_err() {
    type M3 = AllMap<(
        LenEntries<1, 2>,
        AllKeys<Within<1, 5>>,
        AllValues<Trim<NonEmpty>>,
    )>;
    type M2k = AllMap<(LenEntries<1, 2>, AllKeys<Within<1, 5>>)>;
    type M2v = AllMap<(LenEntries<1, 2>, AllValues<Trim<NonEmpty>>)>;

    assert_eq!(
        assert_mapped_ok::<Vec<i32>, LenItems<1, 2>>("[1,2]").as_inner(),
        &[1, 2]
    );
    assert_mapped_err::<Vec<i32>, LenItems<1, 2>>("[]", "collection length 0");
    let pulled = Cell::new(0);
    let seq_err = <LenItems<1, 2> as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
        InfiniteSeqDeserializer {
            hint: Some(usize::MAX),
            pulled: &pulled,
        },
        |e| format!("seq-mapped:{e}"),
    )
    .expect_err("infinite seq abort");
    assert_eq!(
        seq_err.to_string(),
        "seq-mapped:collection length 3 is out of allowed range",
    );
    assert_eq!(pulled.get(), 3);

    assert_eq!(
        assert_mapped_ok::<BTreeMap<i32, i32>, LenEntries<1, 2>>(r#"{"1":10}"#)
            .as_inner()
            .len(),
        1,
    );
    assert_mapped_err::<BTreeMap<i32, i32>, LenEntries<1, 2>>("{}", "map length 0");
    let keys_pulled = Cell::new(0);
    let vals_pulled = Cell::new(0);
    let map_err =
        <LenEntries<1, 2> as DeserializeRule<'_, BTreeMap<i32, i32>>>::deserialize_refined_with_err(
            InfiniteMapDeserializer {
                keys_pulled: &keys_pulled,
                vals_pulled: &vals_pulled,
            },
            |e| format!("map-mapped:{e}"),
        )
        .expect_err("infinite map abort");
    assert_eq!(map_err.to_string(), "map-mapped:map length 3 out of range");
    assert_eq!(keys_pulled.get(), 3);
    assert_eq!(vals_pulled.get(), 2);

    assert_eq!(
        assert_mapped_ok::<BTreeMap<i32, String>, M3>(r#"{"1":" ok "}"#)
            .as_inner()
            .get(&1)
            .map(String::as_str),
        Some("ok"),
    );
    assert_mapped_err::<BTreeMap<i32, String>, M3>(
        r#"{"1":"a","2":"b","3":"c"}"#,
        "map length 3 out of range",
    );
    assert_mapped_err::<BTreeMap<i32, String>, M3>(r#"{"9":"a"}"#, "invalid map key");

    assert_eq!(
        assert_mapped_ok::<BTreeMap<i32, i32>, M2k>(r#"{"2":10}"#)
            .as_inner()
            .get(&2),
        Some(&10),
    );
    assert_mapped_err::<BTreeMap<i32, i32>, M2k>("{}", "map length 0 out of range");
    assert_mapped_err::<BTreeMap<i32, i32>, M2k>(r#"{"9":10}"#, "invalid map key");

    assert_eq!(
        assert_mapped_ok::<BTreeMap<i32, String>, M2v>(r#"{"1":" ok "}"#)
            .as_inner()
            .get(&1)
            .map(String::as_str),
        Some("ok"),
    );
    assert_mapped_err::<BTreeMap<i32, String>, M2v>("{}", "map length 0 out of range");
    assert_mapped_err::<BTreeMap<i32, String>, M2v>(r#"{"1":"   "}"#, "invalid map value");
}

#[test]
fn and_lift_err_and_lift_preserve_streaming_bounds_with_err() {
    type StreamingAnd = And<LenItems<1, 2>, Distinct>;
    type Lifted = LiftErr<LenItems<1, 2>, CollectionLenLift, CollectionError<NumericError>>;
    type Col = AndCollection<LenItems<1, 2>, AllItems<Within<1, 5>>, NumericError>;

    assert_eq!(
        assert_mapped_ok::<Vec<i32>, StreamingAnd>("[1,2]").as_inner(),
        &[1, 2]
    );
    assert_mapped_err::<Vec<i32>, StreamingAnd>("[1,1]", "duplicate");
    let pulled = Cell::new(0);
    let and_err = <StreamingAnd as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
        InfiniteSeqDeserializer {
            hint: None,
            pulled: &pulled,
        },
        |e| format!("and-mapped:{e}"),
    )
    .expect_err("and infinite abort");
    assert_eq!(
        and_err.to_string(),
        "and-mapped:collection length 3 is out of allowed range",
    );
    assert_eq!(pulled.get(), 3);

    assert_eq!(assert_mapped_ok::<Vec<i32>, Lifted>("[7]").as_inner(), &[7]);
    assert_mapped_err::<Vec<i32>, Lifted>("[]", "collection length 0");
    let pulled = Cell::new(0);
    let lift_err = <Lifted as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
        InfiniteSeqDeserializer {
            hint: None,
            pulled: &pulled,
        },
        |e| format!("lift-mapped:{e}"),
    )
    .expect_err("lift infinite abort");
    assert_eq!(
        lift_err.to_string(),
        "lift-mapped:collection length 3 is out of allowed range",
    );
    assert_eq!(pulled.get(), 3);

    assert_eq!(
        assert_mapped_ok::<Vec<i32>, Col>("[1,5]").as_inner(),
        &[1, 5]
    );
    assert_mapped_err::<Vec<i32>, Col>("[]", "collection length 0");
    assert_mapped_err::<Vec<i32>, Col>("[1,9]", "index 1");
    let pulled = Cell::new(0);
    let col_err = <Col as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
        InfiniteSeqDeserializer {
            hint: None,
            pulled: &pulled,
        },
        |e| format!("col-mapped:{e}"),
    )
    .expect_err("and_lift infinite abort");
    assert_eq!(
        col_err.to_string(),
        "col-mapped:collection length 3 is out of allowed range",
    );
    assert_eq!(pulled.get(), 3);
}

#[test]
fn all_arities_2_through_8_map_errors_in_deserialize_refined_with_err() {
    type R2 = All<(AtLeast<1>, AtMost<10>)>;
    type R3 = All<(AtLeast<1>, AtMost<10>, NotEqualTo<2>)>;
    type R4 = All<(AtLeast<1>, AtMost<10>, NotEqualTo<2>, NotEqualTo<3>)>;
    type R5 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
    )>;
    type R6 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
        NotEqualTo<5>,
    )>;
    type R7 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
        NotEqualTo<5>,
        NotEqualTo<6>,
    )>;
    type R8 = All<(
        AtLeast<1>,
        AtMost<10>,
        NotEqualTo<2>,
        NotEqualTo<3>,
        NotEqualTo<4>,
        NotEqualTo<5>,
        NotEqualTo<6>,
        NotEqualTo<7>,
    )>;

    macro_rules! check_all_mapped {
        ($R:ty, $trailing_bad:literal) => {
            assert_eq!(*assert_mapped_ok::<i32, $R>("8").as_inner(), 8);
            assert_mapped_err::<i32, $R>("0", "not in admissible range");
            assert_mapped_err::<i32, $R>($trailing_bad, "not in admissible range");
        };
    }
    check_all_mapped!(R2, "11");
    check_all_mapped!(R3, "2");
    check_all_mapped!(R4, "3");
    check_all_mapped!(R5, "4");
    check_all_mapped!(R6, "5");
    check_all_mapped!(R7, "6");
    check_all_mapped!(R8, "7");
}

#[test]
fn all_lift_arities_2_through_8_map_errors_in_deserialize_refined_with_err() {
    type E = CollectionError<NumericError>;
    type L2 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
        ),
        E,
    >;
    type L3 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
        ),
        E,
    >;
    type L4 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
        ),
        E,
    >;
    type L5 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
        ),
        E,
    >;
    type L6 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
            (NoneOf<EqPred<3>>, CollectionLenLift),
        ),
        E,
    >;
    type L7 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
            (NoneOf<EqPred<3>>, CollectionLenLift),
            (NoneOf<EqPred<4>>, CollectionLenLift),
        ),
        E,
    >;
    type L8 = AllLift<
        (
            (LenItems<1, 3>, CollectionLenLift),
            (AllItems<Within<1, 9>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted, CollectionLenLift),
            (NoneOf<EqPred<2>>, CollectionLenLift),
            (NoneOf<EqPred<3>>, CollectionLenLift),
            (NoneOf<EqPred<4>>, CollectionLenLift),
            (NoneOf<EqPred<5>>, CollectionLenLift),
        ),
        E,
    >;

    macro_rules! check_all_lift_mapped {
        ($L:ty, $trailing_bad:literal, $needle:literal) => {
            assert_eq!(
                assert_mapped_ok::<Vec<i32>, $L>("[6,7,8]").as_inner(),
                &[6, 7, 8]
            );
            assert_mapped_err::<Vec<i32>, $L>("[6,7,8,9]", "collection length 4");
            assert_mapped_err::<Vec<i32>, $L>($trailing_bad, $needle);
        };
    }
    check_all_lift_mapped!(L2, "[99]", "index 0");
    check_all_lift_mapped!(L3, "[6,6]", "duplicate");
    check_all_lift_mapped!(L4, "[8,7]", "unsorted");
    check_all_lift_mapped!(L5, "[2,7]", "forbidden");
    check_all_lift_mapped!(L6, "[3,7]", "forbidden");
    check_all_lift_mapped!(L7, "[4,7]", "forbidden");
    check_all_lift_mapped!(L8, "[5,7]", "forbidden");
}

// ─── 8. Cautious `size_hint` pre-allocation (`M2`) ──────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Deserialize)]
struct Block64([u64; 8]);

/// Empty wire sequence advertising an arbitrary attacker-supplied `size_hint`.
struct EmptyHintSeqDeserializer {
    hint: Option<usize>,
}

struct EmptyHintSeqAccess {
    hint: Option<usize>,
}

impl<'de> serde::de::SeqAccess<'de> for EmptyHintSeqAccess {
    type Error = serde::de::value::Error;

    fn next_element_seed<T>(&mut self, _seed: T) -> Result<Option<T::Value>, Self::Error>
    where
        T: serde::de::DeserializeSeed<'de>,
    {
        Ok(None)
    }

    fn size_hint(&self) -> Option<usize> {
        self.hint
    }
}

impl<'de> serde::Deserializer<'de> for EmptyHintSeqDeserializer {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_seq(EmptyHintSeqAccess { hint: self.hint })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

#[test]
fn cautious_vec_capacity_clamps_hints_zsts_and_large_elements() {
    assert_eq!(MAX_PREALLOC_BYTES, 0x0010_0000);
    assert_eq!(cautious_vec_capacity::<i32>(None, 100), 0);
    assert_eq!(cautious_vec_capacity::<i32>(Some(10), 5), 5);
    assert_eq!(cautious_vec_capacity::<i32>(Some(10), 100), 10);
    assert_eq!(
        cautious_vec_capacity::<i32>(Some(usize::MAX), usize::MAX),
        0x0004_0000,
    );
    assert_eq!(
        cautious_vec_capacity::<[u8; 64]>(Some(usize::MAX), 100_000_000),
        0x4000,
    );
    assert_eq!(
        cautious_vec_capacity::<()>(Some(usize::MAX), usize::MAX),
        MAX_PREALLOC_BYTES,
    );
    assert_eq!(
        cautious_vec_capacity::<u8>(Some(usize::MAX), usize::MAX),
        MAX_PREALLOC_BYTES,
    );
    assert_eq!(
        cautious_vec_capacity::<[u8; 0x0010_0001]>(Some(usize::MAX), usize::MAX),
        0,
    );

    // Regression: forged `size_hint = Some(usize::MAX)` on empty wire sequences
    // never panics with capacity overflow or pre-allocates beyond 1 MiB.
    let ints =
        Refined::<Vec<i32>, LenItems<0, { usize::MAX }>>::deserialize(EmptyHintSeqDeserializer {
            hint: Some(usize::MAX),
        })
        .expect("usize::MAX hint on Vec<i32> must not overflow");
    assert_eq!(ints.as_inner().as_slice(), [0_i32; 0]);
    assert_eq!(ints.as_inner().capacity(), 0x0004_0000);

    let blocks = Refined::<Vec<Opaque<Block64>>, LenItems<0, 100_000_000>>::deserialize(
        EmptyHintSeqDeserializer {
            hint: Some(usize::MAX),
        },
    )
    .expect("usize::MAX hint on Vec<Opaque<Block64>> must stay within 1 MiB");
    assert_eq!(blocks.as_inner().as_slice(), []);
    assert_eq!(size_of::<Opaque<Block64>>(), 64);
    assert_eq!(blocks.as_inner().capacity(), 0x4000);

    let zsts = Refined::<Vec<Opaque<()>>, LenItems<0, { usize::MAX }>>::deserialize(
        EmptyHintSeqDeserializer {
            hint: Some(usize::MAX),
        },
    )
    .expect("ZST element must not divide by zero");
    assert_eq!(zsts.as_inner().as_slice(), []);
}

// ─── 9. Order-independent streaming DoS caps (`M3`) ──────────────────────────

/// Bounded hostile `SeqAccess` yielding `limit` distinct ascending `i32` items
/// so broken streaming caps fail fast with an assertion error instead of
/// hanging or timing out under mutation testing.
struct BoundedSeqDeserializer<'cell> {
    limit: usize,
    pulled: &'cell Cell<usize>,
}

struct BoundedSeqAccess<'cell> {
    limit: usize,
    pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::SeqAccess<'de> for BoundedSeqAccess<'_> {
    type Error = serde::de::value::Error;

    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
    where
        T: serde::de::DeserializeSeed<'de>,
    {
        let current = self.pulled.get();
        if current >= self.limit {
            return Ok(None);
        }
        let next = current.checked_add(1).expect("bounded seq counter");
        self.pulled.set(next);
        let val = i32::try_from(next).map_err(serde::de::Error::custom)?;
        seed.deserialize(serde::de::value::I32Deserializer::new(val))
            .map(Some)
    }

    fn size_hint(&self) -> Option<usize> {
        Some(usize::MAX)
    }
}

impl<'de> serde::Deserializer<'de> for BoundedSeqDeserializer<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_seq(BoundedSeqAccess {
            limit: self.limit,
            pulled: self.pulled,
        })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

/// Bounded hostile `MapAccess` yielding `limit` distinct `(i32, i32)` entries.
struct BoundedMapDeserializer<'cell> {
    limit: usize,
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

struct BoundedMapAccess<'cell> {
    limit: usize,
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::MapAccess<'de> for BoundedMapAccess<'_> {
    type Error = serde::de::value::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: serde::de::DeserializeSeed<'de>,
    {
        let current = self.keys_pulled.get();
        if current >= self.limit {
            return Ok(None);
        }
        let next = current.checked_add(1).expect("bounded map key counter");
        self.keys_pulled.set(next);
        let key = i32::try_from(next).map_err(serde::de::Error::custom)?;
        seed.deserialize(serde::de::value::I32Deserializer::new(key))
            .map(Some)
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::DeserializeSeed<'de>,
    {
        let next = self
            .vals_pulled
            .get()
            .checked_add(1)
            .expect("bounded map val counter");
        self.vals_pulled.set(next);
        seed.deserialize(serde::de::value::I32Deserializer::new(1))
    }
}

impl<'de> serde::Deserializer<'de> for BoundedMapDeserializer<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_map(BoundedMapAccess {
            limit: self.limit,
            keys_pulled: self.keys_pulled,
            vals_pulled: self.vals_pulled,
        })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

/// Bounded hostile `MapAccess` yielding `(i32, &str)` entries for `AllValues<Trim<...>>`.
struct BoundedStrMapDeserializer<'cell> {
    limit: usize,
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

struct BoundedStrMapAccess<'cell> {
    limit: usize,
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::MapAccess<'de> for BoundedStrMapAccess<'_> {
    type Error = serde::de::value::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: serde::de::DeserializeSeed<'de>,
    {
        let current = self.keys_pulled.get();
        if current >= self.limit {
            return Ok(None);
        }
        let next = current.checked_add(1).expect("bounded str map key counter");
        self.keys_pulled.set(next);
        let key = i32::try_from(next).map_err(serde::de::Error::custom)?;
        seed.deserialize(serde::de::value::I32Deserializer::new(key))
            .map(Some)
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::DeserializeSeed<'de>,
    {
        let next = self
            .vals_pulled
            .get()
            .checked_add(1)
            .expect("bounded str map val counter");
        self.vals_pulled.set(next);
        seed.deserialize(serde::de::value::StrDeserializer::new("ok"))
    }
}

impl<'de> serde::Deserializer<'de> for BoundedStrMapDeserializer<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_map(BoundedStrMapAccess {
            limit: self.limit,
            keys_pulled: self.keys_pulled,
            vals_pulled: self.vals_pulled,
        })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

struct EvenLenCheck;

impl Check<Vec<i32>> for EvenLenCheck {
    type Error = CollectionError<Infallible>;

    fn check(v: &Vec<i32>) -> Result<(), Self::Error> {
        if v.len().is_multiple_of(2) {
            Ok(())
        } else {
            Err(CollectionError::LenOutOfRange { actual: v.len() })
        }
    }
}

/// Custom non-pure rule that deduplicates consecutive runs (shrinking length)
/// with default `PRESERVES_STREAMING_BOUND = false`.
struct ShrinkRule;

impl SpecRule<Vec<i32>> for ShrinkRule {
    type Error = CollectionError<Infallible>;
}

impl Rule<Vec<i32>> for ShrinkRule {
    fn refine(mut raw: Vec<i32>) -> Result<Vec<i32>, Self::Error> {
        raw.dedup();
        Ok(raw)
    }
}

impl<'de> DeserializeRule<'de, Vec<i32>> for ShrinkRule {
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<i32>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

/// Custom rule counting invocations of `deserialize_refined_with_err` to prove
/// non-streaming conjunctions stay on the leading-operand hook path.
struct CountingHookRule;

static HOOK_CALLS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

impl SpecRule<i32> for CountingHookRule {
    type Error = NumericError;
}

impl Rule<i32> for CountingHookRule {
    fn refine(raw: i32) -> Result<i32, NumericError> {
        AtLeast::<0>::refine(raw)
    }
}

impl<'de> DeserializeRule<'de, i32> for CountingHookRule {
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<i32, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<i32, Self>, D::Error>
    where
        i32: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        HOOK_CALLS.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
        parse_then_refine_with_err(deserializer, map_err)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CustomCollectionErr;

impl Model for CustomCollectionErr {
    type M = Self;
}

impl Display for CustomCollectionErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("custom collection domain error")
    }
}

struct CustomCollectionLift;

impl ErrorLift<CollectionError<Infallible>, CustomCollectionErr> for CustomCollectionLift {
    fn lift(_: CollectionError<Infallible>) -> CustomCollectionErr {
        CustomCollectionErr
    }
}

struct CustomCollectionMapper;

impl VerifiedErrorMapper<Vec<i32>, LenItems<1, 3>> for CustomCollectionMapper {
    type Error = CustomCollectionErr;

    fn map_error(rejected: Rejected<Vec<i32>, LenItems<1, 3>>) -> CustomCollectionErr {
        let _err = rejected.into_err();
        CustomCollectionErr
    }
}

impl
    VerifiedErrorMapper<
        Vec<i32>,
        AndLift<
            AllItems<AtLeast<0>>,
            IdLift,
            LenItems<1, 3>,
            CollectionLenLift,
            CollectionError<NumericError>,
        >,
    > for CustomCollectionMapper
{
    type Error = CustomCollectionErr;

    fn map_error(
        rejected: Rejected<
            Vec<i32>,
            AndLift<
                AllItems<AtLeast<0>>,
                IdLift,
                LenItems<1, 3>,
                CollectionLenLift,
                CollectionError<NumericError>,
            >,
        >,
    ) -> CustomCollectionErr {
        let _err = rejected.into_err();
        CustomCollectionErr
    }
}

struct CustomMapMapper;

impl
    VerifiedErrorMapper<
        BTreeMap<i32, String>,
        AllMap<(
            LenEntries<1, 2>,
            AllKeys<Within<1, 5>>,
            AllValues<Trim<NonEmpty>>,
        )>,
    > for CustomMapMapper
{
    type Error = CustomCollectionErr;

    fn map_error(
        rejected: Rejected<
            BTreeMap<i32, String>,
            AllMap<(
                LenEntries<1, 2>,
                AllKeys<Within<1, 5>>,
                AllValues<Trim<NonEmpty>>,
            )>,
        >,
    ) -> CustomCollectionErr {
        let _err = rejected.into_err();
        CustomCollectionErr
    }
}

impl VerifiedErrorMapper<BTreeMap<i32, i32>, AllMap<(LenEntries<1, 2>, AllKeys<Within<1, 5>>)>>
    for CustomMapMapper
{
    type Error = CustomCollectionErr;

    fn map_error(
        rejected: Rejected<BTreeMap<i32, i32>, AllMap<(LenEntries<1, 2>, AllKeys<Within<1, 5>>)>>,
    ) -> CustomCollectionErr {
        let _err = rejected.into_err();
        CustomCollectionErr
    }
}

impl
    VerifiedErrorMapper<
        BTreeMap<i32, String>,
        AllMap<(LenEntries<1, 2>, AllValues<Trim<NonEmpty>>)>,
    > for CustomMapMapper
{
    type Error = CustomCollectionErr;

    fn map_error(
        rejected: Rejected<
            BTreeMap<i32, String>,
            AllMap<(LenEntries<1, 2>, AllValues<Trim<NonEmpty>>)>,
        >,
    ) -> CustomCollectionErr {
        let _err = rejected.into_err();
        CustomCollectionErr
    }
}

fn assert_trailing_seq_stream<R>()
where
    R: for<'de> DeserializeRule<'de, Vec<i32>>,
    R::Error: Display + Debug,
{
    const {
        assert!(<R as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(<R as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
    }
    let pulled = Cell::new(0);
    let err = Refined::<Vec<i32>, R>::deserialize(BoundedSeqDeserializer {
        limit: 32,
        pulled: &pulled,
    })
    .expect_err("trailing LenItems must abort at MAX + 1");
    assert_eq!(
        err.to_string(),
        "collection length 4 is out of allowed range",
    );
    assert_eq!(pulled.get(), 4);
    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, R>>("[1,2,3]")
            .expect("valid")
            .as_inner(),
        &[1, 2, 3],
    );
}

#[test]
fn order_independent_streaming_and_lift_preserves_dos_cap_and_semantics() {
    type ReversedAndLift = AndLift<
        AllItems<AtLeast<0>>,
        IdLift,
        LenItems<0, 3>,
        CollectionLenLift,
        CollectionError<NumericError>,
    >;
    type ReversedAndLiftMin = AndLift<
        AllItems<AtLeast<0>>,
        IdLift,
        LenItems<1, 3>,
        CollectionLenLift,
        CollectionError<NumericError>,
    >;
    type TrimBeforeSorted = AndLift<
        AllItems<Trim<NonEmpty>>,
        IdLift,
        And<LenItems<0, 3>, Sorted<IdentityKey>>,
        CollectionLenLift,
        CollectionError<StringError>,
    >;

    // Fable's witness: `AndLift<AllItems<AtLeast<0>>, ..., LenItems<0, 3>, ...>`
    // aborts at MAX + 1 = 4 elements instead of buffering the full stream.
    let pulled = Cell::new(0);
    let err = Refined::<Vec<i32>, ReversedAndLift>::deserialize(BoundedSeqDeserializer {
        limit: 64,
        pulled: &pulled,
    })
    .expect_err("reversed AndLift must abort at MAX + 1");
    assert_eq!(
        err.to_string(),
        "collection length 4 is out of allowed range",
    );
    assert_eq!(pulled.get(), 4);

    // Mapped-error path also aborts at 4 and wraps the lifted length error.
    let pulled = Cell::new(0);
    let mapped_err =
        <ReversedAndLift as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
            BoundedSeqDeserializer {
                limit: 64,
                pulled: &pulled,
            },
            prefix_mapped,
        )
        .expect_err("mapped reversed AndLift must abort at MAX + 1");
    assert_eq!(
        mapped_err.to_string(),
        "mapped:collection length 4 is out of allowed range",
    );
    assert_eq!(pulled.get(), 4);

    // Valid, bad-item, and underflow payloads preserve exact declared order & errors.
    let ok: Refined<Vec<i32>, ReversedAndLift> = serde_json::from_str("[0,1,2]").expect("ok");
    assert_eq!(ok.as_inner(), &[0, 1, 2]);
    assert_de_err::<Refined<Vec<i32>, ReversedAndLift>>("[1,-1]", "index 1");
    assert_de_err::<Refined<Vec<i32>, ReversedAndLiftMin>>(
        "[]",
        "collection length 0 is out of allowed range",
    );

    // Transformer before trailing `And<LenItems<0, 3>, Sorted>`: `"!"` (33) > `" "` (32)
    // is unsorted before `Trim` yet sorted (`"!" < "a"`) after `Trim`. Capped raw
    // decoding checks ONLY `LenItems`'s upper bound, so `["!", " a"]` succeeds!
    let trimmed: Refined<Vec<String>, TrimBeforeSorted> =
        serde_json::from_str(r#"["!"," a"]"#).expect("trim before sorted must succeed");
    assert_eq!(trimmed.as_inner(), &["!", "a"]);
    assert_de_err::<Refined<Vec<String>, TrimBeforeSorted>>(
        r#"["a","b","c","d"]"#,
        "collection length 4",
    );
}

#[test]
fn order_independent_streaming_and_filter_and_lift_err() {
    type ReversedAnd = And<Distinct, LenItems<0, 3>>;
    type FilterThenLen = And<Filter<EvenLenCheck>, LenItems<0, 3>>;
    type LiftedTrailingLen = And<
        AllItems<AtLeast<0>>,
        LiftErr<LenItems<0, 3>, CollectionLenLift, CollectionError<NumericError>>,
    >;

    assert_trailing_seq_stream::<ReversedAnd>();
    assert_trailing_seq_stream::<LiftedTrailingLen>();

    let pulled = Cell::new(0);
    let filter_err = Refined::<Vec<i32>, FilterThenLen>::deserialize(BoundedSeqDeserializer {
        limit: 32,
        pulled: &pulled,
    })
    .expect_err("FilterThenLen must abort at MAX + 1");
    assert!(filter_err.to_string().contains("collection length 4"));
    assert_eq!(pulled.get(), 4);

    assert_de_err::<Refined<Vec<i32>, ReversedAnd>>("[1,1]", "duplicate");
    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, FilterThenLen>>("[1,2]")
            .expect("filter then len ok")
            .as_inner(),
        &[1, 2],
    );
    assert_de_err::<Refined<Vec<i32>, FilterThenLen>>("[1]", "collection length 1");
}

#[test]
fn non_bound_preserving_rules_and_non_streaming_hooks_keep_exact_semantics() {
    // Custom shrinking rule has default `PRESERVES_STREAMING_BOUND = false`, so
    // `And<ShrinkRule, LenItems<0, 3>>` MUST NOT reorder `LenItems` before `ShrinkRule`.
    type ShrinkThenLen = And<ShrinkRule, LenItems<0, 3>>;
    const {
        assert!(!<ShrinkRule as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(!<ShrinkRule as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
        assert!(!<ShrinkThenLen as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(!<ShrinkThenLen as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
    }

    let shrunk: Refined<Vec<i32>, ShrinkThenLen> =
        serde_json::from_str("[1,1,1,1,1]").expect("shrinking 5 -> 1 must satisfy LenItems<0, 3>");
    assert_eq!(shrunk.as_inner(), &[1]);

    // Exercise `deserialize_capped_raw` directly on:
    // 1. default trait method (`Within`),
    // 2. `Left::PRESERVES_STREAMING_BOUND == false` (`ShrinkThenLen`),
    // 3. `Left::PRESERVES_STREAMING_BOUND == true && Right::HAS_STREAMING_CAP == false`.
    let mut de_num = serde_json::Deserializer::from_str("42");
    assert_eq!(
        <Within<1, 10> as DeserializeRule<'_, i32>>::deserialize_capped_raw(
            &mut de_num,
            prefix_mapped,
        )
        .expect("default capped raw decodes without refining"),
        42,
    );

    let mut de_shrink = serde_json::Deserializer::from_str("[1,1,1,1,1]");
    assert_eq!(
        <ShrinkThenLen as DeserializeRule<'_, Vec<i32>>>::deserialize_capped_raw(
            &mut de_shrink,
            prefix_mapped,
        )
        .expect("non-preserving left falls back to T::deserialize"),
        [1, 1, 1, 1, 1],
    );

    let mut de_uncapped = serde_json::Deserializer::from_str("[2,1]");
    assert_eq!(
        <And<Distinct, Sorted<IdentityKey>> as DeserializeRule<'_, Vec<i32>>>::deserialize_capped_raw(
            &mut de_uncapped,
            prefix_mapped,
        )
        .expect("uncapped pair falls back to T::deserialize"),
        [2, 1],
    );

    // Non-streaming conjunction stays on `First::deserialize_refined_with_err`
    // (kills `&& -> ||` mutant in `deserialize_conjunction_with_err`).
    HOOK_CALLS.store(0, core::sync::atomic::Ordering::SeqCst);
    let hooked: Refined<i32, And<CountingHookRule, AtMost<10>>> =
        serde_json::from_str("5").expect("hooked conjunction ok");
    assert_eq!(*hooked.as_inner(), 5);
    assert_eq!(HOOK_CALLS.load(core::sync::atomic::Ordering::SeqCst), 1);
}

#[test]
fn order_independent_streaming_for_maps() {
    type KeysThenLen = AndLift<
        AllKeys<AtLeast<0>>,
        IdLift,
        LenEntries<0, 2>,
        MapLenLift,
        MapError<NumericError, Infallible>,
    >;
    type ValsThenLen = AndLift<
        AllValues<Trim<NonEmpty>>,
        IdLift,
        LenEntries<0, 2>,
        MapLenLift,
        MapError<Infallible, StringError>,
    >;
    type AllMapThenLen = AndLift<
        AllMap<(AllKeys<AtLeast<0>>, AllValues<AtLeast<0>>)>,
        IdLift,
        LenEntries<0, 2>,
        MapLenLift,
        MapError<NumericError, NumericError>,
    >;

    // Reversed map conjunctions abort at MAX + 1 = 3 distinct keys (2 values).
    let keys_pulled = Cell::new(0);
    let vals_pulled = Cell::new(0);
    let k_err = Refined::<BTreeMap<i32, i32>, KeysThenLen>::deserialize(BoundedMapDeserializer {
        limit: 32,
        keys_pulled: &keys_pulled,
        vals_pulled: &vals_pulled,
    })
    .expect_err("KeysThenLen must abort at 3 keys");
    assert_eq!(k_err.to_string(), "map length 3 out of range");
    assert_eq!(keys_pulled.get(), 3);
    assert_eq!(vals_pulled.get(), 2);

    let keys_pulled = Cell::new(0);
    let vals_pulled = Cell::new(0);
    let v_err =
        Refined::<BTreeMap<i32, String>, ValsThenLen>::deserialize(BoundedStrMapDeserializer {
            limit: 32,
            keys_pulled: &keys_pulled,
            vals_pulled: &vals_pulled,
        })
        .expect_err("ValsThenLen must abort at 3 keys");
    assert_eq!(v_err.to_string(), "map length 3 out of range");
    assert_eq!(keys_pulled.get(), 3);
    assert_eq!(vals_pulled.get(), 2);

    let keys_pulled = Cell::new(0);
    let vals_pulled = Cell::new(0);
    let am_err =
        Refined::<BTreeMap<i32, i32>, AllMapThenLen>::deserialize(BoundedMapDeserializer {
            limit: 32,
            keys_pulled: &keys_pulled,
            vals_pulled: &vals_pulled,
        })
        .expect_err("AllMapThenLen must abort at 3 keys");
    assert_eq!(am_err.to_string(), "map length 3 out of range");
    assert_eq!(keys_pulled.get(), 3);
    assert_eq!(vals_pulled.get(), 2);
}

#[test]
fn map_err_preserves_streaming_bounds_for_seq() {
    type MappedLen = MapErr<LenItems<1, 3>, CustomCollectionMapper>;
    type MappedReversed = MapErr<
        AndLift<
            AllItems<AtLeast<0>>,
            IdLift,
            LenItems<1, 3>,
            CollectionLenLift,
            CollectionError<NumericError>,
        >,
        CustomCollectionMapper,
    >;
    type TrailingMapErr =
        AndLift<Distinct, CustomCollectionLift, MappedLen, IdLift, CustomCollectionErr>;

    let pulled = Cell::new(0);
    let len_over = Refined::<Vec<i32>, MappedLen>::deserialize(BoundedSeqDeserializer {
        limit: 32,
        pulled: &pulled,
    })
    .expect_err("MapErr<LenItems> must abort at MAX + 1");
    assert_eq!(len_over.to_string(), "custom collection domain error");
    assert_eq!(pulled.get(), 4);
    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, MappedLen>>("[1,2]")
            .expect("MapErr ok")
            .as_inner(),
        &[1, 2],
    );
    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, MappedLen>>("[1,2,3]")
            .expect("MapErr exact MAX ok")
            .as_inner(),
        &[1, 2, 3],
    );
    assert_de_err::<Refined<Vec<i32>, MappedLen>>("[]", "custom collection domain error");
    assert_de_err::<Refined<Vec<i32>, MappedLen>>(
        "[1,2,3,4,5,6]",
        "custom collection domain error",
    );
    assert_de_err::<Refined<Vec<i32>, MappedLen>>("42", "expected a sequence");
    assert_de_err::<Refined<Vec<i32>, MappedLen>>(r#"["x"]"#, "invalid type");
    assert_de_err::<Refined<Vec<i32>, MappedLen>>(r#"[1,2,3,"x"]"#, "invalid type");
    assert_mapped_err::<Vec<i32>, MappedLen>("[]", "custom collection domain error");
    assert_mapped_err::<Vec<i32>, MappedLen>("[1,2,3,4,5]", "custom collection domain error");

    let pulled = Cell::new(0);
    let reversed_over = Refined::<Vec<i32>, MappedReversed>::deserialize(BoundedSeqDeserializer {
        limit: 32,
        pulled: &pulled,
    })
    .expect_err("MapErr<ReversedAndLift> must abort at MAX + 1");
    assert_eq!(reversed_over.to_string(), "custom collection domain error");
    assert_eq!(pulled.get(), 4);
    assert_de_err::<Refined<Vec<i32>, MappedReversed>>("[-1]", "custom collection domain error");

    let pulled = Cell::new(0);
    let trailing_over = Refined::<Vec<i32>, TrailingMapErr>::deserialize(BoundedSeqDeserializer {
        limit: 32,
        pulled: &pulled,
    })
    .expect_err("trailing MapErr<LenItems> must abort at MAX + 1");
    assert_eq!(trailing_over.to_string(), "custom collection domain error");
    assert_eq!(pulled.get(), 4);
}

#[test]
fn map_err_preserves_streaming_bounds_for_all_map() {
    type RawM3 = AllMap<(
        LenEntries<1, 2>,
        AllKeys<Within<1, 5>>,
        AllValues<Trim<NonEmpty>>,
    )>;
    type RawM2k = AllMap<(LenEntries<1, 2>, AllKeys<Within<1, 5>>)>;
    type RawM2v = AllMap<(LenEntries<1, 2>, AllValues<Trim<NonEmpty>>)>;
    type MapM3 = MapErr<RawM3, CustomMapMapper>;
    type MapM2k = MapErr<RawM2k, CustomMapMapper>;
    type MapM2v = MapErr<RawM2v, CustomMapMapper>;

    // `MapErr` around all three `LenEntries`-leading `AllMap` forms exercises
    // each `AllMap::deserialize_capped_with_witness` implementation while
    // surfacing `CustomMapMapper`'s mapped error on overflow and non-overflow.
    let k = Cell::new(0);
    let v = Cell::new(0);
    let e3 = Refined::<BTreeMap<i32, String>, MapM3>::deserialize(BoundedStrMapDeserializer {
        limit: 32,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("MapM3 abort");
    assert_eq!(e3.to_string(), "custom collection domain error");
    assert_eq!((k.get(), v.get()), (3, 3));
    assert_de_err::<Refined<BTreeMap<i32, String>, MapM3>>("{}", "custom collection domain error");
    assert_de_err::<Refined<BTreeMap<i32, String>, MapM3>>(
        r#"{"1":"a","2":"b","3":"c","4":"d"}"#,
        "custom collection domain error",
    );
    assert_de_err::<Refined<BTreeMap<i32, String>, MapM3>>("[]", "expected a map");

    let k = Cell::new(0);
    let v = Cell::new(0);
    let e2k = Refined::<BTreeMap<i32, i32>, MapM2k>::deserialize(BoundedMapDeserializer {
        limit: 32,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("MapM2k abort");
    assert_eq!(e2k.to_string(), "custom collection domain error");
    assert_eq!((k.get(), v.get()), (3, 3));
    assert_de_err::<Refined<BTreeMap<i32, i32>, MapM2k>>("{}", "custom collection domain error");
    // Exercise duplicate-key overwrite, non-overflow ok, overflow drain, invalid key,
    // and invalid value in a single `serde_json` monomorphization of `LenEntriesWitnessVisitor`.
    let dup_ok: Refined<BTreeMap<i32, i32>, MapM2k> =
        serde_json::from_str(r#"{"1":10,"2":20,"1":99}"#).expect("dup at MAX ok");
    assert_eq!(dup_ok.as_inner().get(&1), Some(&99));
    assert_de_err::<Refined<BTreeMap<i32, i32>, MapM2k>>(
        r#"{"1":1,"2":2,"3":3,"4":4}"#,
        "custom collection domain error",
    );
    assert_de_err::<Refined<BTreeMap<i32, i32>, MapM2k>>(r#"{"bad":1}"#, "invalid");
    assert_de_err::<Refined<BTreeMap<i32, i32>, MapM2k>>(r#"{"1":"bad"}"#, "invalid");
    assert_de_err::<Refined<BTreeMap<i32, i32>, MapM2k>>(r#"{"1":1,"2":2,"3":"bad"}"#, "invalid");
    // Wire-cap abort bypasses decoding the overflowing 5th value in witness visitor.
    assert_de_err::<Refined<BTreeMap<i32, i32>, MapM2k>>(
        r#"{"1":1,"1":2,"1":3,"1":4,"1":"bad"}"#,
        "exceeded streaming cap of 4",
    );

    let k = Cell::new(0);
    let v = Cell::new(0);
    let e2v = Refined::<BTreeMap<i32, String>, MapM2v>::deserialize(BoundedStrMapDeserializer {
        limit: 32,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("MapM2v abort");
    assert_eq!(e2v.to_string(), "custom collection domain error");
    assert_eq!((k.get(), v.get()), (3, 3));
    assert_de_err::<Refined<BTreeMap<i32, String>, MapM2v>>("{}", "custom collection domain error");

    // Also exercise each `AllMap::deserialize_capped_raw` directly (used when
    // `AllMap` appears in trailing conjunction position without `MapErr`).
    let mut de_m3 = serde_json::Deserializer::from_str(r#"{"1":"a","2":"b","3":"c"}"#);
    assert!(
        <RawM3 as DeserializeRule<'_, BTreeMap<i32, String>>>::deserialize_capped_raw(
            &mut de_m3,
            prefix_mapped,
        )
        .expect_err("RawM3 capped raw overflow")
        .to_string()
        .contains("mapped:map length 3 out of range")
    );
    let mut de_keys = serde_json::Deserializer::from_str(r#"{"1":1,"2":2,"3":3}"#);
    assert!(
        <RawM2k as DeserializeRule<'_, BTreeMap<i32, i32>>>::deserialize_capped_raw(
            &mut de_keys,
            prefix_mapped,
        )
        .expect_err("RawM2k capped raw overflow")
        .to_string()
        .contains("mapped:map length 3 out of range")
    );
    let mut de_vals = serde_json::Deserializer::from_str(r#"{"1":"a","2":"b","3":"c"}"#);
    assert!(
        <RawM2v as DeserializeRule<'_, BTreeMap<i32, String>>>::deserialize_capped_raw(
            &mut de_vals,
            prefix_mapped,
        )
        .expect_err("RawM2v capped raw overflow")
        .to_string()
        .contains("mapped:map length 3 out of range")
    );
}

#[test]
fn all_arities_2_through_8_stream_regardless_of_len_position() {
    type A2 = All<(Distinct, LenItems<0, 3>)>;
    type A3Mid = All<(Distinct, LenItems<0, 3>, Sorted<IdentityKey>)>;
    type A3 = All<(Distinct, Sorted<IdentityKey>, LenItems<0, 3>)>;
    type A4 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        LenItems<0, 3>,
    )>;
    type A5 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        LenItems<0, 3>,
    )>;
    type A6 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        NoneOf<EqPred<97>>,
        LenItems<0, 3>,
    )>;
    type A7 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        NoneOf<EqPred<97>>,
        NoneOf<EqPred<96>>,
        LenItems<0, 3>,
    )>;
    type A8 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        NoneOf<EqPred<97>>,
        NoneOf<EqPred<96>>,
        NoneOf<EqPred<95>>,
        LenItems<0, 3>,
    )>;

    assert_trailing_seq_stream::<A2>();
    assert_trailing_seq_stream::<A3Mid>();
    assert_trailing_seq_stream::<A3>();
    assert_trailing_seq_stream::<A4>();
    assert_trailing_seq_stream::<A5>();
    assert_trailing_seq_stream::<A6>();
    assert_trailing_seq_stream::<A7>();
    assert_trailing_seq_stream::<A8>();
}

#[test]
fn all_lift_arities_2_through_8_stream_regardless_of_len_position() {
    type E = CollectionError<NumericError>;
    type L2 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L3Mid = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (LenItems<0, 3>, CollectionLenLift),
            (Distinct, CollectionLenLift),
        ),
        E,
    >;
    type L3 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L4 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L5 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L6 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (NoneOf<EqPred<98>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L7 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (NoneOf<EqPred<98>>, CollectionLenLift),
            (NoneOf<EqPred<97>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L8 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (NoneOf<EqPred<98>>, CollectionLenLift),
            (NoneOf<EqPred<97>>, CollectionLenLift),
            (NoneOf<EqPred<96>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;

    assert_trailing_seq_stream::<L2>();
    assert_trailing_seq_stream::<L3Mid>();
    assert_trailing_seq_stream::<L3>();
    assert_trailing_seq_stream::<L4>();
    assert_trailing_seq_stream::<L5>();
    assert_trailing_seq_stream::<L6>();
    assert_trailing_seq_stream::<L7>();
    assert_trailing_seq_stream::<L8>();
}

#[test]
fn streaming_cap_const_truth_table() {
    type E = CollectionError<NumericError>;
    const {
        assert!(<LenItems<0, 3> as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(<LenEntries<0, 3> as DeserializeRule<'_, BTreeMap<i32, i32>>>::HAS_STREAMING_CAP);
        assert!(
            <UniqueByKey<IdentityKey> as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND
        );
        assert!(<AnyOf<EqPred<1>> as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
        assert!(
            !<All<(Distinct, Sorted<IdentityKey>)> as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
        assert!(
            <All<(Distinct, Sorted<IdentityKey>)> as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            !<All<(ShrinkRule, LenItems<0, 3>)> as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
        assert!(
            <All<(LenItems<0, 3>, Distinct)> as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
        assert!(
            !<AllLift<
                (
                    (ShrinkRule, CollectionLenLift),
                    (LenItems<0, 3>, CollectionLenLift)
                ),
                E,
            > as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
        assert!(
            <AllLift<
                (
                    (LenItems<0, 3>, CollectionLenLift),
                    (AllItems<AtLeast<0>>, IdLift)
                ),
                E,
            > as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
        assert!(
            !<And<ShrinkRule, Distinct> as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            !<AndLift<
                ShrinkRule,
                CollectionLenLift,
                LenItems<0, 3>,
                CollectionLenLift,
                E,
            > as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
        assert!(
            !<AndLift<
                ShrinkRule,
                CollectionLenLift,
                Distinct,
                CollectionLenLift,
                E,
            > as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            <AndLift<
                LenItems<0, 3>,
                CollectionLenLift,
                AllItems<AtLeast<0>>,
                IdLift,
                E,
            > as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP
        );
    }
}

#[test]
fn conjunction_and_pair_dispatch_helpers_exercise_all_arms_in_single_monomorphization() {
    type Pair = And<Distinct, LenItems<1, 2>>;
    type BothCapped = And<LenItems<0, 2>, LenItems<0, 3>>;

    // Exercise both arms (and both Ok/Err paths) of `deserialize_conjunction_dispatch`
    // in a single `(Vec<i32>, Pair, Distinct, serde_json::Deserializer, ...)` monomorphization.
    for (input, mode, expected) in [
        (
            "[1,2]",
            ConjunctionDispatch::TrailingStreamingCap,
            Ok(alloc::vec![1, 2]),
        ),
        (
            "[1,2,3]",
            ConjunctionDispatch::TrailingStreamingCap,
            Err("collection length 3"),
        ),
        (
            "[]",
            ConjunctionDispatch::TrailingStreamingCap,
            Err("collection length 0"),
        ),
        (
            "[1,2]",
            ConjunctionDispatch::LeadingRule,
            Ok(alloc::vec![1, 2]),
        ),
        ("[1,1]", ConjunctionDispatch::LeadingRule, Err("duplicate")),
        (
            "[]",
            ConjunctionDispatch::LeadingRule,
            Err("collection length 0"),
        ),
    ] {
        let mut de = serde_json::Deserializer::from_str(input);
        let res = deserialize_conjunction_dispatch::<Vec<i32>, Pair, Distinct, IdLift, _, _, _, _>(
            &mut de,
            prefix_mapped,
            Pair::refine_after_first,
            mode,
        );
        match expected {
            Ok(vals) => assert_eq!(res.expect("expected ok").as_inner(), &vals),
            Err(needle) => {
                let msg = res.expect_err("expected err").to_string();
                assert!(msg.contains("mapped:") && msg.contains(needle), "{msg}");
            }
        }
    }

    // Exercise all three arms of `deserialize_pair_capped_dispatch` in a single
    // `(Vec<i32>, CollectionError<Infallible>, LenItems<0, 2>, LenItems<0, 3>, ...)` monomorphization.
    for (input, mode, expected) in [
        ("[1,2]", PairCapDispatch::Left, Ok(alloc::vec![1, 2])),
        ("[1,2,3]", PairCapDispatch::Left, Err("collection length 3")),
        ("[1,2,3]", PairCapDispatch::Right, Ok(alloc::vec![1, 2, 3])),
        (
            "[1,2,3,4]",
            PairCapDispatch::Right,
            Err("collection length 4"),
        ),
        (
            "[1,2,3,4]",
            PairCapDispatch::Uncapped,
            Ok(alloc::vec![1, 2, 3, 4]),
        ),
    ] {
        let mut de = serde_json::Deserializer::from_str(input);
        let res = deserialize_pair_capped_dispatch::<
            Vec<i32>,
            CollectionError<Infallible>,
            LenItems<0, 2>,
            IdLift,
            LenItems<0, 3>,
            IdLift,
            _,
            _,
            _,
        >(&mut de, prefix_mapped, mode);
        match expected {
            Ok(vals) => assert_eq!(res.expect("expected ok"), vals),
            Err(needle) => {
                let msg = res.expect_err("expected err").to_string();
                assert!(msg.contains("mapped:") && msg.contains(needle), "{msg}");
            }
        }
    }
    const {
        assert!(<BothCapped as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
    }
}

#[test]
fn repro_g1_or_and_any_streaming_caps_abort_at_max_branch_plus_one() {
    type TwoBands = Or<LenItems<0, 3>, LenItems<10, 12>>;
    type ReversedBands = Or<LenItems<10, 12>, LenItems<0, 3>>;
    type ThreeBands = Any<(LenItems<0, 3>, LenItems<5, 7>, LenItems<10, 12>)>;
    type MapBands = Or<LenEntries<0, 1>, LenEntries<2, 3>>;
    type UncappedOr = Or<LenItems<0, 3>, Distinct>;

    const {
        assert!(<TwoBands as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(matches!(
            <TwoBands as DeserializeRule<'_, Vec<i32>>>::STREAMING_CAP,
            Some(StreamingCap::Seq(12))
        ));
        assert!(<TwoBands as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
        assert!(matches!(
            <ReversedBands as DeserializeRule<'_, Vec<i32>>>::STREAMING_CAP,
            Some(StreamingCap::Seq(12))
        ));
        assert!(matches!(
            <ThreeBands as DeserializeRule<'_, Vec<i32>>>::STREAMING_CAP,
            Some(StreamingCap::Seq(12))
        ));
        assert!(matches!(
            <MapBands as DeserializeRule<'_, BTreeMap<i32, i32>>>::STREAMING_CAP,
            Some(StreamingCap::Map(3))
        ));
        assert!(!<UncappedOr as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(<UncappedOr as DeserializeRule<'_, Vec<i32>>>::STREAMING_CAP.is_none());
        assert!(<UncappedOr as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
        assert!(
            !<Or<Distinct, ShrinkRule> as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND
        );
    }

    let pulled_or = Cell::new(0);
    let err_or = Refined::<Vec<i32>, TwoBands>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled_or,
    })
    .expect_err("Or of capped LenItems must abort at loosest MAX + 1");
    assert_eq!(pulled_or.get(), 13);
    assert_eq!(
        err_or.to_string(),
        "none of the branches accepted: collection length 13 is out of allowed range; collection length 13 is out of allowed range",
    );

    let pulled_rev = Cell::new(0);
    let err_rev = Refined::<Vec<i32>, ReversedBands>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled_rev,
    })
    .expect_err("Reversed Or must abort at loosest MAX + 1");
    assert_eq!(pulled_rev.get(), 13);
    assert!(err_rev.to_string().contains("collection length 13"));

    let pulled_any = Cell::new(0);
    let err_any = Refined::<Vec<i32>, ThreeBands>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled_any,
    })
    .expect_err("Any of capped LenItems must abort at loosest MAX + 1");
    assert_eq!(pulled_any.get(), 13);
    assert!(err_any.to_string().contains("collection length 13"));
}

#[test]
fn or_streaming_bands_with_err_maps_and_uncapped_fallback() {
    type TwoBands = Or<LenItems<0, 3>, LenItems<10, 12>>;
    type MapBands = Or<LenEntries<0, 1>, LenEntries<2, 3>>;
    type UncappedOr = Or<LenItems<0, 3>, Distinct>;

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, TwoBands>>("[1,2,3]")
            .expect("first band ok")
            .as_inner(),
        &[1, 2, 3],
    );
    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, TwoBands>>("[1,2,3,4,5,6,7,8,9,10,11]")
            .expect("second band ok")
            .as_inner(),
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    );
    assert_de_err::<Refined<Vec<i32>, TwoBands>>(
        "[1,2,3,4,5]",
        "none of the branches accepted: collection length 5",
    );
    assert_de_err::<Refined<Vec<i32>, TwoBands>>(
        "[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]",
        "none of the branches accepted: collection length 13",
    );

    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, UncappedOr>>("[1,2,3,4,5]")
            .expect("uncapped branch accepts")
            .as_inner(),
        &[1, 2, 3, 4, 5],
    );

    let mut de_mid = serde_json::Deserializer::from_str("[1,2,3,4,5]");
    let mid_err = <TwoBands as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
        &mut de_mid,
        |errs| alloc::format!("or-mapped:{};{}", errs[0], errs[1]),
    )
    .expect_err("between-bands mapped err");
    assert!(
        mid_err
            .to_string()
            .contains("or-mapped:collection length 5")
    );

    let pulled_mapped = Cell::new(0);
    let over_mapped = <TwoBands as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
        BoundedSeqDeserializer {
            limit: 1_000,
            pulled: &pulled_mapped,
        },
        |errs| alloc::format!("or-mapped:{};{}", errs[0], errs[1]),
    )
    .expect_err("overflow mapped err");
    assert_eq!(pulled_mapped.get(), 13);
    assert!(
        over_mapped
            .to_string()
            .contains("or-mapped:collection length 13")
    );

    let k = Cell::new(0);
    let v = Cell::new(0);
    let map_over = Refined::<BTreeMap<i32, i32>, MapBands>::deserialize(BoundedMapDeserializer {
        limit: 1_000,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("Or of capped LenEntries must abort at loosest MAX + 1");
    assert_eq!((k.get(), v.get()), (4, 4));
    assert!(map_over.to_string().contains("map length 4 out of range"));
    assert_eq!(
        serde_json::from_str::<Refined<BTreeMap<i32, i32>, MapBands>>(r#"{"1":10,"2":20}"#)
            .expect("second map band ok")
            .as_inner()
            .len(),
        2,
    );
}

#[test]
fn repro_g8_map_err_preserves_mapped_error_on_streaming_overflow() {
    type MappedLen = MapErr<LenItems<1, 3>, CustomCollectionMapper>;
    type LiftedCustom = LiftErr<LenItems<1, 3>, CustomCollectionLift, CustomCollectionErr>;

    struct SecondMapper;
    impl VerifiedErrorMapper<Vec<i32>, MappedLen> for SecondMapper {
        type Error = CustomCollectionErr;

        fn map_error(rejected: Rejected<Vec<i32>, MappedLen>) -> CustomCollectionErr {
            let _err = rejected.into_err();
            CustomCollectionErr
        }
    }
    type NestedMappedLen = MapErr<MappedLen, SecondMapper>;

    struct OrBandsMapper;
    impl VerifiedErrorMapper<Vec<i32>, Or<LenItems<0, 3>, LenItems<10, 12>>> for OrBandsMapper {
        type Error = CustomCollectionErr;

        fn map_error(
            rejected: Rejected<Vec<i32>, Or<LenItems<0, 3>, LenItems<10, 12>>>,
        ) -> CustomCollectionErr {
            let _errs = rejected.into_err();
            CustomCollectionErr
        }
    }
    type MappedOr = MapErr<Or<LenItems<0, 3>, LenItems<10, 12>>, OrBandsMapper>;

    let pulled = Cell::new(0);
    let err = Refined::<Vec<i32>, MappedLen>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled,
    })
    .expect_err("MapErr<LenItems> must abort at MAX + 1");
    assert_eq!(pulled.get(), 4);
    assert_eq!(err.to_string(), "custom collection domain error");

    // Nested MapErr<MapErr<LenItems>> exercises `MapErr::deserialize_capped_with_witness`.
    let pulled_nested = Cell::new(0);
    let nested_err = Refined::<Vec<i32>, NestedMappedLen>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled_nested,
    })
    .expect_err("Nested MapErr must abort at MAX + 1");
    assert_eq!(pulled_nested.get(), 4);
    assert_eq!(nested_err.to_string(), "custom collection domain error");

    // MapErr<Or<LenItems, LenItems>> works without `R::Error: Display`, streams at cap 12,
    // and emits mapped domain error on both overflow and between-bands rejections.
    let pulled_or = Cell::new(0);
    let mapped_or_err = Refined::<Vec<i32>, MappedOr>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled_or,
    })
    .expect_err("MapErr<Or> must abort at loosest MAX + 1");
    assert_eq!(pulled_or.get(), 13);
    assert_eq!(mapped_or_err.to_string(), "custom collection domain error");
    assert_de_err::<Refined<Vec<i32>, MappedOr>>("[1,2,3,4,5]", "custom collection domain error");

    // Direct `MapErr::deserialize_capped_raw` accepts non-overflow (including underflow)
    // and maps overflow through `M::map_error` + caller `map_err`.
    let mut de_under = serde_json::Deserializer::from_str("[]");
    assert_eq!(
        <MappedLen as DeserializeRule<'_, Vec<i32>>>::deserialize_capped_raw(
            &mut de_under,
            prefix_mapped,
        )
        .expect("underflow allowed by capped raw"),
        Vec::<i32>::new(),
    );
    let mut de_over = serde_json::Deserializer::from_str("[1,2,3,4,5]");
    let raw_over = <MappedLen as DeserializeRule<'_, Vec<i32>>>::deserialize_capped_raw(
        &mut de_over,
        prefix_mapped,
    )
    .expect_err("overflow rejected by MapErr::deserialize_capped_raw");
    assert!(
        raw_over
            .to_string()
            .contains("mapped:custom collection domain error"),
        "{raw_over}",
    );

    // Sibling guard: `LiftErr::deserialize_refined` applies `L::lift` on both
    // streaming overflow and underflow while preserving the streaming cap.
    let pulled_lift = Cell::new(0);
    let lift_over = Refined::<Vec<i32>, LiftedCustom>::deserialize(BoundedSeqDeserializer {
        limit: 1_000,
        pulled: &pulled_lift,
    })
    .expect_err("LiftErr<LenItems> must abort at MAX + 1");
    assert_eq!(pulled_lift.get(), 4);
    assert_eq!(lift_over.to_string(), "custom collection domain error");
    assert_de_err::<Refined<Vec<i32>, LiftedCustom>>("[]", "custom collection domain error");
}

#[test]
fn any_arities_2_through_8_stream_and_map_errors_with_max_branch_cap() {
    fn assert_any_stream<R, const N: usize>()
    where
        R: for<'de> DeserializeRule<'de, Vec<i32>>
            + Rule<Vec<i32>, Error = [CollectionError<Infallible>; N]>,
    {
        const {
            assert!(<R as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
            assert!(matches!(
                <R as DeserializeRule<'_, Vec<i32>>>::STREAMING_CAP,
                Some(StreamingCap::Seq(6))
            ));
            assert!(<R as DeserializeRule<'_, Vec<i32>>>::PRESERVES_STREAMING_BOUND);
        }

        let pulled = Cell::new(0);
        let err = Refined::<Vec<i32>, R>::deserialize(BoundedSeqDeserializer {
            limit: 64,
            pulled: &pulled,
        })
        .expect_err("Any must abort at loosest MAX + 1");
        assert_eq!(pulled.get(), 7);
        assert!(err.to_string().contains("collection length 7"));

        let pulled_w = Cell::new(0);
        let err_w = <R as DeserializeRule<'_, Vec<i32>>>::deserialize_refined_with_err(
            BoundedSeqDeserializer {
                limit: 64,
                pulled: &pulled_w,
            },
            |errs| alloc::format!("any-mapped:{}", errs[0]),
        )
        .expect_err("Any with_err must abort at loosest MAX + 1");
        assert_eq!(pulled_w.get(), 7);
        assert!(err_w.to_string().contains("any-mapped:collection length 7"));

        assert_eq!(
            serde_json::from_str::<Refined<Vec<i32>, R>>("[1,2,3,4,5,6]")
                .expect("max band ok")
                .as_inner(),
            &[1, 2, 3, 4, 5, 6],
        );
    }

    type Y2 = Any<(LenItems<0, 1>, LenItems<5, 6>)>;
    type Y3 = Any<(LenItems<0, 1>, LenItems<5, 6>, LenItems<2, 3>)>;
    type Y4 = Any<(
        LenItems<5, 6>,
        LenItems<0, 1>,
        LenItems<2, 3>,
        LenItems<3, 4>,
    )>;
    type Y5 = Any<(
        LenItems<0, 1>,
        LenItems<1, 2>,
        LenItems<2, 3>,
        LenItems<3, 4>,
        LenItems<5, 6>,
    )>;
    type Y6 = Any<(
        LenItems<0, 1>,
        LenItems<1, 2>,
        LenItems<2, 3>,
        LenItems<5, 6>,
        LenItems<3, 4>,
        LenItems<4, 5>,
    )>;
    type Y7 = Any<(
        LenItems<0, 1>,
        LenItems<1, 2>,
        LenItems<2, 3>,
        LenItems<3, 4>,
        LenItems<4, 5>,
        LenItems<5, 6>,
        LenItems<0, 2>,
    )>;
    type Y8 = Any<(
        LenItems<0, 1>,
        LenItems<1, 2>,
        LenItems<2, 3>,
        LenItems<3, 4>,
        LenItems<4, 5>,
        LenItems<0, 2>,
        LenItems<1, 3>,
        LenItems<5, 6>,
    )>;

    type Y3Uncapped = Any<(LenItems<0, 1>, LenItems<2, 3>, Distinct)>;

    assert_any_stream::<Y2, 2>();
    assert_any_stream::<Y3, 3>();
    assert_any_stream::<Y4, 4>();
    assert_any_stream::<Y5, 5>();
    assert_any_stream::<Y6, 6>();
    assert_any_stream::<Y7, 7>();
    assert_any_stream::<Y8, 8>();

    // Uncapped branch inside Any disables streaming cap.
    const {
        assert!(!<Y3Uncapped as DeserializeRule<'_, Vec<i32>>>::HAS_STREAMING_CAP);
        assert!(<Y3Uncapped as DeserializeRule<'_, Vec<i32>>>::STREAMING_CAP.is_none());
    }
    assert_eq!(
        serde_json::from_str::<Refined<Vec<i32>, Y3Uncapped>>("[1,2,3,4,5]")
            .expect("uncapped Any accepts")
            .as_inner(),
        &[1, 2, 3, 4, 5],
    );
}

#[test]
fn streaming_cap_helper_truth_tables_cover_all_arms() {
    use StreamingCap::{Map, Seq};
    assert_eq!(alloc::format!("{:?}", Seq(3)), "Seq(3)");
    assert_eq!(alloc::format!("{:?}", Map(4)), "Map(4)");
    assert_ne!(Seq(3), Map(3));
    assert_eq!(
        conjunction_streaming_cap(Some(Seq(3)), true, Some(Seq(5))),
        Some(Seq(3)),
    );
    assert_eq!(
        conjunction_streaming_cap(Some(Seq(3)), false, None),
        Some(Seq(3))
    );
    assert_eq!(
        conjunction_streaming_cap(None, true, Some(Map(4))),
        Some(Map(4))
    );
    assert_eq!(conjunction_streaming_cap(None, true, None), None);
    assert_eq!(conjunction_streaming_cap(None, false, Some(Seq(3))), None);

    for (left, right, expected_dispatch, expected_cap) in [
        (
            Some(Seq(12)),
            Some(Seq(3)),
            DisjunctionCapDispatch::Left,
            Some(Seq(12)),
        ),
        (
            Some(Seq(3)),
            Some(Seq(3)),
            DisjunctionCapDispatch::Left,
            Some(Seq(3)),
        ),
        (
            Some(Seq(3)),
            Some(Seq(12)),
            DisjunctionCapDispatch::Right,
            Some(Seq(12)),
        ),
        (
            Some(Map(5)),
            Some(Map(2)),
            DisjunctionCapDispatch::Left,
            Some(Map(5)),
        ),
        (
            Some(Map(2)),
            Some(Map(2)),
            DisjunctionCapDispatch::Left,
            Some(Map(2)),
        ),
        (
            Some(Map(2)),
            Some(Map(5)),
            DisjunctionCapDispatch::Right,
            Some(Map(5)),
        ),
        (
            Some(Seq(3)),
            Some(Map(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (
            Some(Map(3)),
            Some(Seq(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (Some(Seq(3)), None, DisjunctionCapDispatch::Uncapped, None),
        (None, Some(Seq(3)), DisjunctionCapDispatch::Uncapped, None),
        (None, None, DisjunctionCapDispatch::Uncapped, None),
    ] {
        assert_eq!(
            select_disjunction_cap_dispatch(left, right),
            expected_dispatch
        );
        assert_eq!(disjunction_streaming_cap(left, right), expected_cap);
    }
}

#[test]
fn streaming_cap_str_bytes_truth_tables_cover_all_arms() {
    use StreamingCap::{Map, Seq, StrBytes};
    assert_eq!(alloc::format!("{:?}", StrBytes(2048)), "StrBytes(2048)");
    assert_ne!(Seq(3), StrBytes(3));
    assert_ne!(Map(3), StrBytes(3));
    assert_eq!(
        conjunction_streaming_cap(None, true, Some(StrBytes(2048))),
        Some(StrBytes(2048))
    );

    for (left, right, expected_dispatch, expected_cap) in [
        (
            Some(StrBytes(2048)),
            Some(StrBytes(1024)),
            DisjunctionCapDispatch::Left,
            Some(StrBytes(2048)),
        ),
        (
            Some(StrBytes(2048)),
            Some(StrBytes(2048)),
            DisjunctionCapDispatch::Left,
            Some(StrBytes(2048)),
        ),
        (
            Some(StrBytes(1024)),
            Some(StrBytes(2048)),
            DisjunctionCapDispatch::Right,
            Some(StrBytes(2048)),
        ),
        (
            Some(StrBytes(3)),
            Some(Seq(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (
            Some(Seq(3)),
            Some(StrBytes(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (
            Some(StrBytes(3)),
            Some(Map(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (
            Some(Map(3)),
            Some(StrBytes(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (
            Some(StrBytes(3)),
            None,
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
        (
            None,
            Some(StrBytes(3)),
            DisjunctionCapDispatch::Uncapped,
            None,
        ),
    ] {
        assert_eq!(
            select_disjunction_cap_dispatch(left, right),
            expected_dispatch
        );
        assert_eq!(disjunction_streaming_cap(left, right), expected_cap);
    }

    // Pure-filter string rules preserve `StrBytes` streaming bounds while
    // potentially-shrinking transformers stay conservative (`false`).
    const {
        assert!(<LenChars<1, 8> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(<LenBytes<1, 8> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(<NonEmpty as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(
            <EachChar<AsciiAlphanumeric> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
        assert!(<FirstChar<IdentStart> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(<RelativePath as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(<NormalRelativePath as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(!<Trim<NonEmpty> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        // ASCII case folding preserves UTF-8 byte length 1:1, so it delegates
        // `PRESERVES_STREAMING_BOUND` to its inner rule (staying `false` when
        // wrapping shrinking `Trim<_>`).
        assert!(
            <AsciiLowercase<NonEmpty> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            <AsciiUppercase<NonEmpty> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            !<AsciiLowercase<Trim<NonEmpty>> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            !<AsciiUppercase<Trim<NonEmpty>> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
    }
    #[cfg(feature = "hex")]
    const {
        assert!(<HexFixedLower<4> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
        assert!(<HexFixedAny<4> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND);
    }
}

#[test]
fn witness_dispatch_helpers_exercise_all_arms_in_single_monomorphization() {
    let mut de_num = serde_json::Deserializer::from_str("42");
    assert_eq!(
        <Within<1, 10> as DeserializeRule<'_, i32>>::deserialize_capped_with_witness(
            &mut de_num,
            |v| Err::<i32, _>(alloc::format!("unexpected:{v}")),
        )
        .expect("default witness decodes raw"),
        42,
    );

    for (input, mode, expected) in [
        ("[1,2]", PairCapDispatch::Left, Ok(alloc::vec![1, 2])),
        ("[1,2,3]", PairCapDispatch::Left, Err("witness:3")),
        ("[1,2,3]", PairCapDispatch::Right, Ok(alloc::vec![1, 2, 3])),
        ("[1,2,3,4]", PairCapDispatch::Right, Err("witness:4")),
        (
            "[1,2,3,4]",
            PairCapDispatch::Uncapped,
            Ok(alloc::vec![1, 2, 3, 4]),
        ),
    ] {
        let mut de = serde_json::Deserializer::from_str(input);
        let res = deserialize_pair_capped_witness_dispatch::<
            Vec<i32>,
            LenItems<0, 2>,
            LenItems<0, 3>,
            _,
            _,
            _,
        >(
            &mut de,
            |witness| Err(alloc::format!("witness:{}", witness.len())),
            mode,
        );
        match expected {
            Ok(vals) => assert_eq!(res.expect("expected ok"), vals),
            Err(needle) => {
                let msg = res.expect_err("expected err").to_string();
                assert!(msg.contains(needle), "{msg}");
            }
        }
    }

    for (input, mode, expected) in [
        ("[1,2]", DisjunctionCapDispatch::Left, Ok(alloc::vec![1, 2])),
        ("[1,2,3]", DisjunctionCapDispatch::Left, Err("witness:3")),
        (
            "[1,2,3]",
            DisjunctionCapDispatch::Right,
            Ok(alloc::vec![1, 2, 3]),
        ),
        ("[1,2,3,4]", DisjunctionCapDispatch::Right, Err("witness:4")),
        (
            "[1,2,3,4]",
            DisjunctionCapDispatch::Uncapped,
            Ok(alloc::vec![1, 2, 3, 4]),
        ),
    ] {
        let mut de = serde_json::Deserializer::from_str(input);
        let res = deserialize_disjunction_capped_witness_dispatch::<
            Vec<i32>,
            LenItems<0, 2>,
            LenItems<0, 3>,
            _,
            _,
            _,
        >(
            &mut de,
            |witness| Err(alloc::format!("witness:{}", witness.len())),
            mode,
        );
        match expected {
            Ok(vals) => assert_eq!(res.expect("expected ok"), vals),
            Err(needle) => {
                let msg = res.expect_err("expected err").to_string();
                assert!(msg.contains(needle), "{msg}");
            }
        }
    }
}

fn assert_witness_cap_3<R>()
where
    R: for<'de> DeserializeRule<'de, Vec<i32>>,
{
    let pulled = Cell::new(0);
    let err = <R as DeserializeRule<'_, Vec<i32>>>::deserialize_capped_with_witness(
        BoundedSeqDeserializer {
            limit: 32,
            pulled: &pulled,
        },
        |witness| Err(alloc::format!("cap-witness:{}", witness.len())),
    )
    .expect_err("must abort at 4");
    assert_eq!(pulled.get(), 4);
    assert_eq!(err.to_string(), "cap-witness:4");
}

#[test]
fn all_and_lift_combinators_forward_capped_witness_hooks() {
    type E = CollectionError<NumericError>;
    type All4 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        LenItems<0, 3>,
    )>;
    type All5 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        LenItems<0, 3>,
    )>;
    type All6 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        NoneOf<EqPred<97>>,
        LenItems<0, 3>,
    )>;
    type All7 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        NoneOf<EqPred<97>>,
        NoneOf<EqPred<96>>,
        LenItems<0, 3>,
    )>;
    type All8 = All<(
        Distinct,
        Sorted<IdentityKey>,
        NoneOf<EqPred<99>>,
        NoneOf<EqPred<98>>,
        NoneOf<EqPred<97>>,
        NoneOf<EqPred<96>>,
        NoneOf<EqPred<95>>,
        LenItems<0, 3>,
    )>;

    assert_witness_cap_3::<And<Distinct, LenItems<0, 3>>>();
    assert_witness_cap_3::<LiftErr<LenItems<0, 3>, CollectionLenLift, E>>();
    assert_witness_cap_3::<All<(Distinct, LenItems<0, 3>)>>();
    assert_witness_cap_3::<All<(Distinct, Sorted<IdentityKey>, LenItems<0, 3>)>>();
    assert_witness_cap_3::<All4>();
    assert_witness_cap_3::<All5>();
    assert_witness_cap_3::<All6>();
    assert_witness_cap_3::<All7>();
    assert_witness_cap_3::<All8>();
}

#[test]
fn all_lift_arities_2_through_8_forward_capped_witness_hooks() {
    type E = CollectionError<NumericError>;
    type L2 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L3 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L4 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L5 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L6 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (NoneOf<EqPred<98>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L7 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (NoneOf<EqPred<98>>, CollectionLenLift),
            (NoneOf<EqPred<97>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;
    type L8 = AllLift<
        (
            (AllItems<AtLeast<0>>, IdLift),
            (Distinct, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (NoneOf<EqPred<99>>, CollectionLenLift),
            (NoneOf<EqPred<98>>, CollectionLenLift),
            (NoneOf<EqPred<97>>, CollectionLenLift),
            (NoneOf<EqPred<96>>, CollectionLenLift),
            (LenItems<0, 3>, CollectionLenLift),
        ),
        E,
    >;

    assert_witness_cap_3::<L2>();
    assert_witness_cap_3::<L3>();
    assert_witness_cap_3::<L4>();
    assert_witness_cap_3::<L5>();
    assert_witness_cap_3::<L6>();
    assert_witness_cap_3::<L7>();
    assert_witness_cap_3::<L8>();
}

#[test]
fn normal_relative_path_serde_round_trip_and_rejections() {
    struct CustomPathErr;

    impl Model for CustomPathErr {
        type M = Self;
    }

    impl Display for CustomPathErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("custom normal path error")
        }
    }

    struct CustomPathMapper;

    impl VerifiedErrorMapper<String, NormalRelativePath> for CustomPathMapper {
        type Error = CustomPathErr;

        fn map_error(rejected: Rejected<String, NormalRelativePath>) -> CustomPathErr {
            let _err: PathError = rejected.into_err();
            CustomPathErr
        }
    }

    type MappedPath = Refined<String, MapErr<NormalRelativePath, CustomPathMapper>>;

    // Valid normal relative paths round-trip across String, borrowed &str, and Cow<'_, str>.
    for valid in ["dir/file.txt", ".hidden", ".git/HEAD", "..foo/bar.rs", "a"] {
        let json = serde_json::to_string(valid).expect("serialize raw path");
        let owned: Refined<String, NormalRelativePath> =
            serde_json::from_str(&json).expect("deser owned normal path");
        assert_eq!(owned.as_inner(), valid);
        assert_eq!(
            serde_json::to_string(&owned).expect("ser owned normal path"),
            json
        );

        let borrowed: Refined<&str, NormalRelativePath> =
            serde_json::from_str(&json).expect("deser borrowed normal path");
        assert_eq!(*borrowed.as_inner(), valid);
        assert_eq!(
            serde_json::to_string(&borrowed).expect("ser borrowed normal path"),
            json
        );

        let cow: Refined<Cow<'_, str>, NormalRelativePath> =
            serde_json::from_str(&json).expect("deser cow normal path");
        assert_eq!(cow.as_inner().as_ref(), valid);
        assert_eq!(
            serde_json::to_string(&cow).expect("ser cow normal path"),
            json
        );
    }

    // Reject `.`, `a/./b`, `..`, absolute, empty, backslash, and control-char paths.
    for (wire, expected_needle) in [
        (r#"".""#, "current directory"),
        (r#""./a""#, "current directory"),
        (r#""a/./b""#, "current directory"),
        (r#""a/.""#, "current directory"),
        (r#""..""#, "parent"),
        (r#""../x""#, "parent"),
        (r#""/abs/path""#, "absolute"),
        (r#""C:/win/path""#, "absolute"),
        (r#""""#, "empty"),
        (r#""a//b""#, "empty"),
        (r#""a\\b""#, "backslash"),
        (r#""a\u0000b""#, "control"),
    ] {
        assert_de_err::<Refined<String, NormalRelativePath>>(wire, expected_needle);
    }
    for (wire, expected_needle) in [
        (r#"".""#, "current directory"),
        (r#""a/./b""#, "current directory"),
        (r#""..""#, "parent"),
        (r#""/abs/path""#, "absolute"),
        (r#""""#, "empty"),
    ] {
        let err = serde_json::from_str::<Refined<&str, NormalRelativePath>>(wire)
            .expect_err("reject borrowed normal path");
        assert!(err.to_string().contains(expected_needle));
    }

    // Direct `DeserializeRule::deserialize_refined` and `deserialize_refined_with_err`.
    let mut de_ok = serde_json::Deserializer::from_str(r#"".hidden/cfg""#);
    let direct_ok =
        <NormalRelativePath as DeserializeRule<'_, String>>::deserialize_refined(&mut de_ok)
            .expect("direct deserialize_refined ok");
    assert_eq!(direct_ok.as_inner(), ".hidden/cfg");

    let mut de_mapped_ok = serde_json::Deserializer::from_str(r#""src/lib.rs""#);
    let mapped_ok =
        <NormalRelativePath as DeserializeRule<'_, String>>::deserialize_refined_with_err(
            &mut de_mapped_ok,
            |err| format!("mapped: {err}"),
        )
        .expect("direct deserialize_refined_with_err ok");
    assert_eq!(mapped_ok.as_inner(), "src/lib.rs");

    let mut de_mapped_err = serde_json::Deserializer::from_str(r#""a/./b""#);
    let mapped_err =
        <NormalRelativePath as DeserializeRule<'_, String>>::deserialize_refined_with_err(
            &mut de_mapped_err,
            |err| format!("mapped: {err}"),
        )
        .expect_err("direct deserialize_refined_with_err err");
    assert!(
        mapped_err
            .to_string()
            .contains("mapped: path segment 1 is `.` (current directory)")
    );

    // `MapErr<NormalRelativePath, CustomPathMapper>` integration.
    let mapped_valid: MappedPath =
        serde_json::from_str(r#"".hidden""#).expect("MapErr normal path ok");
    assert_eq!(mapped_valid.as_inner(), ".hidden");
    assert_de_err::<MappedPath>(r#"".""#, "custom normal path error");
    assert_de_err::<MappedPath>(r#""a/./b""#, "custom normal path error");
}

struct BoundedDupMapDeserializer<'cell> {
    limit: usize,
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

struct BoundedDupMapAccess<'cell> {
    remaining: usize,
    keys_pulled: &'cell Cell<usize>,
    vals_pulled: &'cell Cell<usize>,
}

impl<'de> serde::de::MapAccess<'de> for BoundedDupMapAccess<'_> {
    type Error = serde::de::value::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: serde::de::DeserializeSeed<'de>,
    {
        let Some(remaining) = self.remaining.checked_sub(1) else {
            return Ok(None);
        };
        self.remaining = remaining;
        let next = self
            .keys_pulled
            .get()
            .checked_add(1)
            .expect("dup map key counter");
        self.keys_pulled.set(next);
        seed.deserialize(serde::de::value::I32Deserializer::new(1))
            .map(Some)
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::DeserializeSeed<'de>,
    {
        let next = self
            .vals_pulled
            .get()
            .checked_add(1)
            .expect("dup map val counter");
        self.vals_pulled.set(next);
        seed.deserialize(serde::de::value::I32Deserializer::new(0))
    }
}

impl<'de> serde::Deserializer<'de> for BoundedDupMapDeserializer<'_> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        visitor.visit_map(BoundedDupMapAccess {
            remaining: self.limit,
            keys_pulled: self.keys_pulled,
            vals_pulled: self.vals_pulled,
        })
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

#[test]
fn repro_af_m1_duplicate_key_flood_aborts_in_bounded_wire_entries() {
    struct LenEntries2Mapper;
    impl VerifiedErrorMapper<BTreeMap<i32, i32>, LenEntries<0, 2>> for LenEntries2Mapper {
        type Error = CustomCollectionErr;

        fn map_error(rejected: Rejected<BTreeMap<i32, i32>, LenEntries<0, 2>>) -> Self::Error {
            let _err = rejected.into_err();
            CustomCollectionErr
        }
    }

    type DirectMap = Refined<BTreeMap<i32, i32>, LenEntries<0, 2>>;
    type AndMap = Refined<
        BTreeMap<i32, i32>,
        AndLift<
            LenEntries<0, 2>,
            MapLenLift,
            AllKeys<AtLeast<0>>,
            IdLift,
            MapError<NumericError, Infallible>,
        >,
    >;
    type MappedMap = Refined<BTreeMap<i32, i32>, MapErr<LenEntries<0, 2>, LenEntries2Mapper>>;
    type OrMap = Refined<BTreeMap<i32, i32>, Or<LenEntries<0, 2>, LenEntries<0, 4>>>;
    type PlainAndMap = Refined<BTreeMap<i32, i32>, And<LenEntries<0, 2>, LenEntries<1, 4>>>;

    let k = Cell::new(0);
    let v = Cell::new(0);
    let err = DirectMap::deserialize(BoundedDupMapDeserializer {
        limit: 10_000,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("direct LenEntries<0, 2> must abort duplicate-key flood");
    assert_eq!((k.get(), v.get()), (5, 4));
    assert!(
        err.to_string().contains("exceeded streaming cap of 4"),
        "unexpected error: {err}",
    );

    let k = Cell::new(0);
    let v = Cell::new(0);
    let err = AndMap::deserialize(BoundedDupMapDeserializer {
        limit: 10_000,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("AndLift<LenEntries<0, 2>, ...> must abort duplicate-key flood");
    assert_eq!((k.get(), v.get()), (5, 4));
    assert!(
        err.to_string().contains("exceeded streaming cap of 4"),
        "unexpected error: {err}",
    );

    let k = Cell::new(0);
    let v = Cell::new(0);
    let err = MappedMap::deserialize(BoundedDupMapDeserializer {
        limit: 10_000,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("MapErr<LenEntries<0, 2>, ...> must abort duplicate-key flood");
    assert_eq!((k.get(), v.get()), (5, 4));
    assert!(
        err.to_string().contains("exceeded streaming cap of 4"),
        "unexpected error: {err}",
    );

    let k = Cell::new(0);
    let v = Cell::new(0);
    let err = OrMap::deserialize(BoundedDupMapDeserializer {
        limit: 10_000,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("Or<LenEntries<0, 2>, LenEntries<0, 4>> must abort duplicate-key flood");
    assert_eq!((k.get(), v.get()), (9, 8));
    assert!(
        err.to_string().contains("exceeded streaming cap of 8"),
        "unexpected error: {err}",
    );

    // Direct LenEntries also bypasses decoding the overflowing value at wire cap + 1.
    assert_de_err::<DirectMap>(
        r#"{"1":1,"1":2,"1":3,"1":4,"1":"not-an-int"}"#,
        "exceeded streaming cap of 4",
    );
    // Plain `And<LenEntries<0, 2>, LenEntries<1, 4>>` aborts at leading wire cap (4).
    let k = Cell::new(0);
    let v = Cell::new(0);
    let err = PlainAndMap::deserialize(BoundedDupMapDeserializer {
        limit: 10_000,
        keys_pulled: &k,
        vals_pulled: &v,
    })
    .expect_err("And<LenEntries<0, 2>, LenEntries<1, 4>> must abort duplicate-key flood");
    assert_eq!((k.get(), v.get()), (5, 4));
    assert!(
        err.to_string().contains("exceeded streaming cap of 4"),
        "unexpected error: {err}",
    );
}

/// Custom deserializer that ONLY serves `&str` via `deserialize_str` (panicking
/// if `deserialize_string` is called), proving string rules inspect byte length
/// pre-allocation via `visit_str` / `visit_borrowed_str` instead of calling
/// `String::deserialize`.
struct StrOnlyDeserializer<'input> {
    raw: &'input str,
    borrowed: bool,
}

impl<'de> serde::Deserializer<'de> for StrOnlyDeserializer<'de> {
    type Error = serde::de::value::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        if self.borrowed {
            visitor.visit_borrowed_str(self.raw)
        } else {
            visitor.visit_str(self.raw)
        }
    }

    fn deserialize_str<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        self.deserialize_any(visitor)
    }

    fn deserialize_string<V>(self, _visitor: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::Visitor<'de>,
    {
        Err(serde::de::Error::custom(
            "unexpected deserialize_string: string rule must enforce StrBytes cap via deserialize_str",
        ))
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char
        bytes byte_buf option unit unit_struct newtype_struct seq tuple
        tuple_struct map struct enum identifier ignored_any
    }
}

#[test]
fn repro_f2_bounded_string_rules_advertise_and_enforce_str_bytes_caps() {
    const {
        assert!(<LenBytes<1, 16> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(<LenChars<1, 4> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
    }
    assert_eq!(
        <LenBytes<1, 16> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(16)),
    );
    assert_eq!(
        <LenChars<1, 4> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(16)),
    );

    #[cfg(feature = "hex")]
    const {
        assert!(<HexFixedLower<8> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(<HexFixedAny<8> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(matches!(
            <HexFixedLower<8> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StreamingCap::StrBytes(8)),
        ));
        assert!(matches!(
            <HexFixedAny<8> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StreamingCap::StrBytes(8)),
        ));
    }

    let huge = "a".repeat(10_000);
    let err = Refined::<String, LenBytes<0, 16>>::deserialize(StrOnlyDeserializer {
        raw: &huge,
        borrowed: false,
    })
    .expect_err("oversized LenBytes must reject pre-allocation");
    assert!(
        err.to_string()
            .contains("byte length 10000 not in admissible range"),
        "unexpected error: {err}",
    );

    let err_chars = Refined::<String, LenChars<0, 4>>::deserialize(StrOnlyDeserializer {
        raw: &huge,
        borrowed: true,
    })
    .expect_err("oversized LenChars must reject pre-allocation");
    assert!(
        err_chars
            .to_string()
            .contains("character count 5 not in admissible range"),
        "unexpected error: {err_chars}",
    );

    #[cfg(feature = "hex")]
    {
        let err_hex_low = Refined::<String, HexFixedLower<8>>::deserialize(StrOnlyDeserializer {
            raw: &huge,
            borrowed: false,
        })
        .expect_err("oversized HexFixedLower must reject pre-allocation");
        assert!(
            err_hex_low
                .to_string()
                .contains("hex string length 10000 does not match expected length"),
            "unexpected error: {err_hex_low}",
        );

        let err_hex_any = Refined::<String, HexFixedAny<8>>::deserialize(StrOnlyDeserializer {
            raw: &huge,
            borrowed: true,
        })
        .expect_err("oversized HexFixedAny must reject pre-allocation");
        assert!(
            err_hex_any
                .to_string()
                .contains("hex string length 10000 does not match expected length"),
            "unexpected error: {err_hex_any}",
        );
    }
}

#[test]
fn str_bytes_caps_const_truth_table_for_leaf_rules() {
    use StreamingCap::StrBytes;

    assert_eq!(max_utf8_bytes_for_chars(0), 0);
    assert_eq!(max_utf8_bytes_for_chars(4), 16);
    assert_eq!(max_utf8_bytes_for_chars(usize::MAX), usize::MAX);

    const {
        assert!(<LenBytes<1, 16> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(matches!(
            <LenBytes<1, 16> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <LenBytes<0, 0> as DeserializeRule<'_, &str>>::STREAMING_CAP,
            Some(StrBytes(0))
        ));
        assert!(matches!(
            <LenBytes<0, { usize::MAX }> as DeserializeRule<'_, Box<str>>>::STREAMING_CAP,
            Some(StrBytes(usize::MAX))
        ));
        assert!(matches!(
            <LenBytes<1, 32> as DeserializeRule<'_, Cow<'_, str>>>::STREAMING_CAP,
            Some(StrBytes(32))
        ));
        assert!(<LenChars<1, 4> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(matches!(
            <LenChars<1, 4> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <LenChars<0, 0> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(0))
        ));
        assert!(matches!(
            <LenChars<0, { usize::MAX }> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(usize::MAX))
        ));
    }

    #[cfg(feature = "hex")]
    const {
        assert!(<HexFixedLower<8> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(matches!(
            <HexFixedLower<8> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(8))
        ));
        assert!(matches!(
            <HexFixedLower<0> as DeserializeRule<'_, &str>>::STREAMING_CAP,
            Some(StrBytes(0))
        ));
        assert!(<HexFixedAny<8> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(matches!(
            <HexFixedAny<8> as DeserializeRule<'_, Box<str>>>::STREAMING_CAP,
            Some(StrBytes(8))
        ));
        assert!(matches!(
            <Or<HexFixedLower<40>, HexFixedLower<64>> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(64))
        ));
    }
}

struct CustomStrErr;
impl Model for CustomStrErr {
    type M = Self;
}
impl Display for CustomStrErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("custom str err")
    }
}
struct StrToCustomLift;
impl ErrorLift<StringError, CustomStrErr> for StrToCustomLift {
    fn lift(_err: StringError) -> CustomStrErr {
        CustomStrErr
    }
}
struct StrLen16Mapper;
impl VerifiedErrorMapper<String, LenBytes<0, 16>> for StrLen16Mapper {
    type Error = CustomStrErr;
    fn map_error(rejected: Rejected<String, LenBytes<0, 16>>) -> CustomStrErr {
        let _err = rejected.into_err();
        CustomStrErr
    }
}

#[test]
fn str_bytes_caps_const_truth_table_for_compositions() {
    use StreamingCap::StrBytes;

    const {
        assert!(matches!(
                <And<EachChar<AsciiAlphanumeric>, LenBytes<0, 64>> as DeserializeRule<
                    '_,
                    String,
                >>::STREAMING_CAP,
                Some(StrBytes(64))
            ));
        assert!(matches!(
            <And<NonEmpty, LenChars<1, 16>> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(64))
        ));
        assert!(matches!(
            <All<(NonEmpty, EachChar<AsciiAlphanumeric>, LenBytes<1, 32>)> as DeserializeRule<
                '_,
                String,
            >>::STREAMING_CAP,
            Some(StrBytes(32))
        ));
        assert!(matches!(
            <LiftErr<LenBytes<1, 16>, StrToCustomLift, CustomStrErr> as DeserializeRule<
                '_,
                String,
            >>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <AndLift<
                NonEmpty,
                StrToCustomLift,
                LenBytes<1, 16>,
                StrToCustomLift,
                CustomStrErr,
            > as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <AllLift<
                (
                    (NonEmpty, StrToCustomLift),
                    (LenBytes<1, 16>, StrToCustomLift)
                ),
                CustomStrErr,
            > as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <MapErr<LenBytes<0, 16>, StrLen16Mapper> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <Or<LenBytes<0, 16>, LenBytes<0, 64>> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(64))
        ));
        assert!(matches!(
            <Or<LenBytes<0, 64>, LenBytes<0, 16>> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(64))
        ));
        assert!(matches!(
            <Or<LenBytes<0, 8>, LenChars<0, 4>> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StrBytes(16))
        ));
        assert!(matches!(
            <Any<(LenBytes<0, 8>, LenBytes<0, 32>, LenBytes<0, 16>)> as DeserializeRule<
                '_,
                String,
            >>::STREAMING_CAP,
            Some(StrBytes(32))
        ));
        assert!(
            <Or<LenBytes<0, 64>, NonEmpty> as DeserializeRule<'_, String>>::STREAMING_CAP.is_none()
        );
        assert!(
            <And<Trim<NonEmpty>, LenBytes<0, 64>> as DeserializeRule<'_, String>>::STREAMING_CAP
                .is_none()
        );
    }
}

#[test]
fn str_bytes_visitors_cover_all_carriers_and_visitor_methods() {
    assert_eq!(overflow_str_prefix("abcdefghij", 4), "abcde");
    assert_eq!(overflow_str_prefix("€€€", 4), "€€");
    assert_eq!(overflow_str_prefix("😀😀", 4), "😀😀");

    let owned: Refined<String, LenBytes<1, 4>> = serde_json::from_str(r#""abcd""#).expect("max ok");
    assert_eq!(owned.as_inner(), "abcd");
    let borrowed: Refined<&str, LenBytes<1, 4>> =
        serde_json::from_str(r#""abcd""#).expect("borrowed max ok");
    assert_eq!(*borrowed.as_inner(), "abcd");
    let boxed: Refined<Box<str>, LenBytes<1, 4>> =
        serde_json::from_str(r#""abcd""#).expect("boxed max ok");
    assert_eq!(&**boxed.as_inner(), "abcd");
    let cow: Refined<Cow<'static, str>, LenBytes<1, 4>> =
        serde_json::from_str(r#""abcd""#).expect("cow static max ok");
    assert_eq!(cow.as_inner().as_ref(), "abcd");

    let escaped: Refined<String, LenBytes<1, 4>> =
        serde_json::from_str(r#""a\nb""#).expect("escaped ok");
    assert_eq!(escaped.as_inner(), "a\nb");
    assert_de_err::<Refined<String, LenBytes<1, 4>>>(
        r#""a\nbcdef""#,
        "byte length 7 not in admissible range",
    );
    let err_borrowed_escaped = serde_json::from_str::<Refined<&str, LenBytes<1, 4>>>(r#""a\nb""#)
        .expect_err("borrowed &str cannot accept escaped string");
    assert!(
        err_borrowed_escaped
            .to_string()
            .contains("expected a borrowed string"),
        "unexpected error: {err_borrowed_escaped}",
    );
    let err_borrowed_oversized_escaped =
        serde_json::from_str::<Refined<&str, LenBytes<1, 4>>>(r#""a\nbcdef""#)
            .expect_err("oversized escaped string must fail byte cap before carrier decode");
    assert!(
        err_borrowed_oversized_escaped
            .to_string()
            .contains("byte length 7 not in admissible range"),
        "unexpected error: {err_borrowed_oversized_escaped}",
    );

    let owned_in_cap =
        Refined::<String, LenBytes<1, 4>>::deserialize(serde::de::value::StringDeserializer::<
            serde::de::value::Error,
        >::new("abcd".to_string()))
        .expect("visit_string in-cap");
    assert_eq!(owned_in_cap.as_inner(), "abcd");
    let owned_over =
        Refined::<String, LenBytes<1, 4>>::deserialize(serde::de::value::StringDeserializer::<
            serde::de::value::Error,
        >::new("abcdef".to_string()))
        .expect_err("visit_string overflow");
    assert!(
        owned_over
            .to_string()
            .contains("byte length 6 not in admissible range")
    );
    assert_de_err::<Refined<String, LenBytes<1, 4>>>("42", "expected a string");

    let empty_bytes: Refined<String, LenBytes<0, 0>> =
        serde_json::from_str(r#""""#).expect("len bytes 0..=0");
    assert_eq!(empty_bytes.as_inner(), "");
    assert_de_err::<Refined<String, LenBytes<0, 0>>>(
        r#""a""#,
        "byte length 1 not in admissible range",
    );
    let max_bytes: Refined<String, LenBytes<0, { usize::MAX }>> =
        serde_json::from_str(r#""hello""#).expect("len bytes usize::MAX");
    assert_eq!(max_bytes.as_inner(), "hello");
}

#[test]
fn str_bytes_len_chars_and_hex_boundaries_preserve_utf8_and_errors() {
    let euro4: Refined<String, LenChars<1, 4>> =
        serde_json::from_str(r#""€€€€""#).expect("4 three-byte chars = 12 bytes <= 16");
    assert_eq!(euro4.as_inner(), "€€€€");
    let emoji4: Refined<&str, LenChars<1, 4>> =
        serde_json::from_str(r#""😀😀😀😀""#).expect("4 four-byte chars = 16 bytes == cap");
    assert_eq!(*emoji4.as_inner(), "😀😀😀😀");
    assert_de_err::<Refined<String, LenChars<1, 4>>>(
        r#""€€€€€""#,
        "character count 5 not in admissible range",
    );
    assert_de_err::<Refined<String, LenChars<1, 4>>>(
        r#""😀😀😀😀a""#,
        "character count 5 not in admissible range",
    );
    let empty_chars: Refined<String, LenChars<0, 0>> =
        serde_json::from_str(r#""""#).expect("len chars 0..=0");
    assert_eq!(empty_chars.as_inner(), "");
    assert_de_err::<Refined<String, LenChars<0, 0>>>(
        r#""a""#,
        "character count 1 not in admissible range",
    );
    let max_chars: Refined<String, LenChars<0, { usize::MAX }>> =
        serde_json::from_str(r#""hello""#).expect("len chars usize::MAX");
    assert_eq!(max_chars.as_inner(), "hello");

    #[cfg(feature = "hex")]
    {
        let hlow: Refined<&str, HexFixedLower<8>> =
            serde_json::from_str(r#""deadbeef""#).expect("borrowed hex lower");
        assert_eq!(*hlow.as_inner(), "deadbeef");
        assert_de_err::<Refined<String, HexFixedLower<8>>>(
            r#""dead""#,
            "hex string length 4 does not match expected length",
        );
        assert_de_err::<Refined<String, HexFixedLower<8>>>(
            r#""deadbeef0""#,
            "hex string length 9 does not match expected length",
        );
        assert_de_err::<Refined<String, HexFixedLower<8>>>(
            r#""deadbee!""#,
            "character at byte offset 7 not admissible",
        );
        let hlow0: Refined<String, HexFixedLower<0>> =
            serde_json::from_str(r#""""#).expect("hex lower 0");
        assert_eq!(hlow0.as_inner(), "");
        assert_de_err::<Refined<String, HexFixedLower<0>>>(
            r#""a""#,
            "hex string length 1 does not match expected length",
        );

        let hany: Refined<Box<str>, HexFixedAny<8>> =
            serde_json::from_str(r#""DeAdBeEf""#).expect("boxed hex any");
        assert_eq!(&**hany.as_inner(), "DeAdBeEf");
        assert_de_err::<Refined<String, HexFixedAny<8>>>(
            r#""DeAdBeEf0""#,
            "hex string length 9 does not match expected length",
        );
        let hany0: Refined<String, HexFixedAny<0>> =
            serde_json::from_str(r#""""#).expect("hex any 0");
        assert_eq!(hany0.as_inner(), "");
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MappedStrOverflowErr(usize);

impl Model for MappedStrOverflowErr {
    type M = Self;
}

impl Display for MappedStrOverflowErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "mapped-str-overflow:{}", self.0)
    }
}

const fn string_error_observed_len(err: StringError) -> usize {
    match err {
        StringError::ByteLenOutOfRange { actual }
        | StringError::CharCountOutOfRange { actual }
        | StringError::BadHexLength { actual } => actual,
        StringError::BadChar { offset } => offset,
        StringError::Empty | StringError::BadFirstChar => 0,
    }
}

#[test]
fn str_bytes_trailing_conjunctions_bypass_leading_filter() {
    static FILTER_CALLS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

    struct CountingStrCheck;
    impl Check<String> for CountingStrCheck {
        type Error = StringError;

        fn check(v: &String) -> Result<(), StringError> {
            FILTER_CALLS.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            if v.starts_with("ok") || v.starts_with('a') {
                Ok(())
            } else {
                Err(StringError::BadFirstChar)
            }
        }
    }

    let huge = format!("!{}", "x".repeat(5_000));
    let huge_json = serde_json::to_string(&huge).expect("ser huge");

    FILTER_CALLS.store(0, core::sync::atomic::Ordering::Relaxed);
    let and_bytes_err = serde_json::from_str::<
        Refined<String, And<Filter<CountingStrCheck>, LenBytes<0, 16>>>,
    >(&huge_json)
    .expect_err("trailing LenBytes must abort before Filter");
    assert_eq!(FILTER_CALLS.load(core::sync::atomic::Ordering::Relaxed), 0);
    assert!(
        and_bytes_err
            .to_string()
            .contains("byte length 5001 not in admissible range"),
        "unexpected error: {and_bytes_err}",
    );

    FILTER_CALLS.store(0, core::sync::atomic::Ordering::Relaxed);
    let and_chars_err = serde_json::from_str::<
        Refined<String, And<Filter<CountingStrCheck>, LenChars<0, 4>>>,
    >(&huge_json)
    .expect_err("trailing LenChars must abort before Filter");
    assert_eq!(FILTER_CALLS.load(core::sync::atomic::Ordering::Relaxed), 0);
    assert!(
        and_chars_err
            .to_string()
            .contains("character count 5 not in admissible range"),
        "unexpected error: {and_chars_err}",
    );

    FILTER_CALLS.store(0, core::sync::atomic::Ordering::Relaxed);
    let and_bad_first = serde_json::from_str::<
        Refined<String, And<Filter<CountingStrCheck>, LenBytes<0, 16>>>,
    >(r#""!ok""#)
    .expect_err("in-cap must run leading Filter");
    assert_eq!(FILTER_CALLS.load(core::sync::atomic::Ordering::Relaxed), 1);
    assert!(
        and_bad_first
            .to_string()
            .contains("first character not admissible"),
    );

    #[cfg(feature = "hex")]
    {
        FILTER_CALLS.store(0, core::sync::atomic::Ordering::Relaxed);
        let and_hex_low = serde_json::from_str::<
            Refined<String, And<Filter<CountingStrCheck>, HexFixedLower<8>>>,
        >(&huge_json)
        .expect_err("trailing HexFixedLower must abort before Filter");
        assert_eq!(FILTER_CALLS.load(core::sync::atomic::Ordering::Relaxed), 0);
        assert!(
            and_hex_low
                .to_string()
                .contains("hex string length 5001 does not match expected length"),
        );

        FILTER_CALLS.store(0, core::sync::atomic::Ordering::Relaxed);
        let and_hex_any = serde_json::from_str::<
            Refined<String, And<Filter<CountingStrCheck>, HexFixedAny<8>>>,
        >(&huge_json)
        .expect_err("trailing HexFixedAny must abort before Filter");
        assert_eq!(FILTER_CALLS.load(core::sync::atomic::Ordering::Relaxed), 0);
        assert!(
            and_hex_any
                .to_string()
                .contains("hex string length 5001 does not match expected length"),
        );
    }
}

#[test]
fn str_bytes_map_err_and_disjunctions_truncate_witnesses() {
    struct LenBytes8Mapper;
    impl VerifiedErrorMapper<String, LenBytes<0, 8>> for LenBytes8Mapper {
        type Error = MappedStrOverflowErr;
        fn map_error(rejected: Rejected<String, LenBytes<0, 8>>) -> Self::Error {
            MappedStrOverflowErr(string_error_observed_len(rejected.into_err()))
        }
    }

    struct LenChars4Mapper;
    impl VerifiedErrorMapper<String, LenChars<0, 4>> for LenChars4Mapper {
        type Error = MappedStrOverflowErr;
        fn map_error(rejected: Rejected<String, LenChars<0, 4>>) -> Self::Error {
            MappedStrOverflowErr(string_error_observed_len(rejected.into_err()))
        }
    }

    type MappedBytes = Refined<String, MapErr<LenBytes<0, 8>, LenBytes8Mapper>>;
    type MappedChars = Refined<String, MapErr<LenChars<0, 4>, LenChars4Mapper>>;
    type OrBytes = Refined<String, Or<LenBytes<0, 4>, LenBytes<0, 8>>>;
    type OrMixed = Refined<String, Or<LenBytes<0, 4>, LenChars<0, 4>>>;

    let huge = format!("!{}", "x".repeat(5_000));
    let huge_json = serde_json::to_string(&huge).expect("ser huge");
    let huge_escaped_json = format!(r#""a\n{}""#, "b".repeat(5_000));

    assert_de_err::<MappedBytes>(&huge_json, "mapped-str-overflow:9");
    assert_de_err::<MappedBytes>(&huge_escaped_json, "mapped-str-overflow:9");
    let mapped_escaped_ok: MappedBytes =
        serde_json::from_str(r#""a\nb""#).expect("escaped in-cap witness ok");
    assert_eq!(mapped_escaped_ok.as_inner(), "a\nb");
    let mapped_owned_ok = MappedBytes::deserialize(serde::de::value::StringDeserializer::<
        serde::de::value::Error,
    >::new("ok".to_string()))
    .expect("visit_string witness in-cap ok");
    assert_eq!(mapped_owned_ok.as_inner(), "ok");
    let mapped_owned_over = MappedBytes::deserialize(serde::de::value::StringDeserializer::<
        serde::de::value::Error,
    >::new(huge))
    .expect_err("visit_string witness must truncate to 9 bytes");
    assert_eq!(mapped_owned_over.to_string(), "mapped-str-overflow:9");
    assert_de_err::<MappedBytes>("42", "expected a string");

    assert_de_err::<MappedChars>(r#""abcde""#, "mapped-str-overflow:5");
    assert_de_err::<MappedChars>(&huge_json, "mapped-str-overflow:17");

    let or_bytes_err = serde_json::from_str::<OrBytes>(&huge_json).expect_err("Or LenBytes");
    assert!(
        or_bytes_err
            .to_string()
            .contains("byte length 9 not in admissible range"),
        "unexpected error: {or_bytes_err}",
    );
    let or_borrowed_escaped_err =
        serde_json::from_str::<Refined<&str, Or<LenBytes<0, 4>, LenBytes<0, 8>>>>(r#""a\nb""#)
            .expect_err("borrowed &str witness on escaped string must fail carrier decode");
    assert!(
        or_borrowed_escaped_err
            .to_string()
            .contains("expected a borrowed string"),
        "unexpected error: {or_borrowed_escaped_err}",
    );

    let mixed_ok: OrMixed = serde_json::from_str(r#""😀😀""#).expect("8 bytes, 2 chars ok");
    assert_eq!(mixed_ok.as_inner(), "😀😀");
    let mixed_over = serde_json::from_str::<OrMixed>(r#""😀😀😀😀😀""#)
        .expect_err("20 bytes, 5 chars must fail both branches");
    assert!(
        mixed_over
            .to_string()
            .contains("character count 5 not in admissible range"),
        "unexpected error: {mixed_over}",
    );

    #[cfg(feature = "hex")]
    {
        struct HexLower8Mapper;
        impl VerifiedErrorMapper<String, HexFixedLower<8>> for HexLower8Mapper {
            type Error = MappedStrOverflowErr;
            fn map_error(rejected: Rejected<String, HexFixedLower<8>>) -> Self::Error {
                MappedStrOverflowErr(string_error_observed_len(rejected.into_err()))
            }
        }
        struct HexAny8Mapper;
        impl VerifiedErrorMapper<String, HexFixedAny<8>> for HexAny8Mapper {
            type Error = MappedStrOverflowErr;
            fn map_error(rejected: Rejected<String, HexFixedAny<8>>) -> Self::Error {
                MappedStrOverflowErr(string_error_observed_len(rejected.into_err()))
            }
        }

        assert_de_err::<Refined<String, MapErr<HexFixedLower<8>, HexLower8Mapper>>>(
            &huge_json,
            "mapped-str-overflow:9",
        );
        assert_de_err::<Refined<String, MapErr<HexFixedAny<8>, HexAny8Mapper>>>(
            &huge_json,
            "mapped-str-overflow:9",
        );
    }
}

#[test]
fn repro_f2_sibling_ascii_case_transformers_forward_str_bytes_caps() {
    const {
        assert!(<AsciiLowercase<LenBytes<2, 8>> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(<AsciiUppercase<LenChars<1, 4>> as DeserializeRule<'_, String>>::HAS_STREAMING_CAP);
        assert!(
            !<AsciiLowercase<Trim<NonEmpty>> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            !<AsciiUppercase<Trim<NonEmpty>> as DeserializeRule<'_, String>>::PRESERVES_STREAMING_BOUND
        );
        assert!(
            <AsciiLowercase<Trim<LenBytes<1, 8>>> as DeserializeRule<'_, String>>::STREAMING_CAP
                .is_none()
        );
        assert!(
            <AsciiUppercase<Trim<LenBytes<1, 8>>> as DeserializeRule<'_, String>>::STREAMING_CAP
                .is_none()
        );
    }
    assert_eq!(
        <AsciiLowercase<LenBytes<2, 8>> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(8)),
    );
    assert_eq!(
        <AsciiUppercase<LenChars<1, 4>> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(16)),
    );
    assert_eq!(
        <And<AsciiLowercase<NonEmpty>, LenBytes<1, 8>> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(8)),
    );
    assert_eq!(
        <And<AsciiUppercase<NonEmpty>, LenBytes<1, 8>> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(8)),
    );
    #[cfg(feature = "hex")]
    assert_eq!(
        <HexFixedNormalized<8> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(8)),
    );

    let huge = "A".repeat(10_000);

    // Pre-allocation rejection via StrOnlyDeserializer (proving deserialize_str, not deserialize_string).
    let err_lower =
        Refined::<String, AsciiLowercase<LenBytes<2, 8>>>::deserialize(StrOnlyDeserializer {
            raw: &huge,
            borrowed: false,
        })
        .expect_err("oversized AsciiLowercase<LenBytes> must reject pre-allocation");
    assert!(
        err_lower
            .to_string()
            .contains("byte length 10000 not in admissible range"),
        "unexpected error: {err_lower}",
    );

    let err_upper =
        Refined::<String, AsciiUppercase<LenChars<1, 4>>>::deserialize(StrOnlyDeserializer {
            raw: &huge,
            borrowed: false,
        })
        .expect_err("oversized AsciiUppercase<LenChars> must reject pre-allocation");
    assert!(
        err_upper
            .to_string()
            .contains("character count 5 not in admissible range"),
        "unexpected error: {err_upper}",
    );

    #[cfg(feature = "hex")]
    {
        let err_hex_norm =
            Refined::<String, HexFixedNormalized<8>>::deserialize(StrOnlyDeserializer {
                raw: &huge,
                borrowed: false,
            })
            .expect_err("oversized HexFixedNormalized must reject pre-allocation");
        assert!(
            err_hex_norm
                .to_string()
                .contains("hex string length 10000 does not match expected length"),
            "unexpected error: {err_hex_norm}",
        );
        let ok_hex_norm: Refined<String, HexFixedNormalized<8>> =
            serde_json::from_str(r#""DeAdBeEf""#).expect("hex norm ok");
        assert_eq!(ok_hex_norm.as_inner(), "deadbeef");
    }
}

#[test]
fn ascii_case_transformers_preserve_capped_raw_witness_and_trim_semantics() {
    let huge_json = serde_json::to_string(&"A".repeat(10_000)).expect("ser huge");

    // Single-monomorphization ok / < MIN / overflow + capped_raw + capped_with_witness for both.
    let ok_lo: Refined<String, AsciiLowercase<LenBytes<2, 4>>> =
        serde_json::from_str(r#""AbC""#).expect("lower ok");
    assert_eq!(ok_lo.as_inner(), "abc");
    assert_de_err::<Refined<String, AsciiLowercase<LenBytes<2, 4>>>>(
        r#""A""#,
        "byte length 1 not in admissible range",
    );
    assert_de_err::<Refined<String, AsciiLowercase<LenBytes<2, 4>>>>(
        &huge_json,
        "byte length 10000 not in admissible range",
    );
    assert_de_err::<Refined<String, And<AsciiLowercase<NonEmpty>, LenBytes<2, 4>>>>(
        &huge_json,
        "byte length 10000 not in admissible range",
    );
    assert_de_err::<Refined<String, Or<LenBytes<2, 4>, AsciiLowercase<LenBytes<2, 6>>>>>(
        &huge_json,
        "byte length 7 not in admissible range",
    );
    let mut de_lo_raw = serde_json::Deserializer::from_str(&huge_json);
    assert!(
        <AsciiLowercase<LenBytes<2, 4>> as DeserializeRule<'_, String>>::deserialize_capped_raw(
            &mut de_lo_raw,
            core::convert::identity,
        )
        .expect_err("AsciiLowercase deserialize_capped_raw must reject")
        .to_string()
        .contains("byte length 10000 not in admissible range"),
    );

    let ok_up: Refined<String, AsciiUppercase<LenBytes<2, 4>>> =
        serde_json::from_str(r#""aBc""#).expect("upper ok");
    assert_eq!(ok_up.as_inner(), "ABC");
    assert_de_err::<Refined<String, AsciiUppercase<LenBytes<2, 4>>>>(
        r#""a""#,
        "byte length 1 not in admissible range",
    );
    assert_de_err::<Refined<String, AsciiUppercase<LenBytes<2, 4>>>>(
        &huge_json,
        "byte length 10000 not in admissible range",
    );
    assert_de_err::<Refined<String, And<AsciiUppercase<NonEmpty>, LenBytes<2, 4>>>>(
        &huge_json,
        "byte length 10000 not in admissible range",
    );
    assert_de_err::<Refined<String, Or<LenBytes<2, 4>, AsciiUppercase<LenBytes<2, 6>>>>>(
        &huge_json,
        "byte length 7 not in admissible range",
    );
    let mut de_up_raw = serde_json::Deserializer::from_str(&huge_json);
    assert!(
        <AsciiUppercase<LenBytes<2, 4>> as DeserializeRule<'_, String>>::deserialize_capped_raw(
            &mut de_up_raw,
            core::convert::identity,
        )
        .expect_err("AsciiUppercase deserialize_capped_raw must reject")
        .to_string()
        .contains("byte length 10000 not in admissible range"),
    );

    // Wrapping Trim preserves uncapped shrinking semantics (raw 11 bytes trims to 5 <= 8).
    let trimmed_lower: Refined<String, AsciiLowercase<Trim<LenBytes<1, 8>>>> =
        serde_json::from_str(r#""   HeLLo   ""#).expect("trimmed lower ok");
    assert_eq!(trimmed_lower.as_inner(), "hello");

    // Exact MAX-byte boundary on `StrByteCapWitnessVisitor` across `visit_str`,
    // `visit_borrowed_str`, and `visit_string` must NOT invoke `on_overflow`.
    let exact = "12345678";
    let ok_str = <LenBytes<0, 8> as DeserializeRule<'_, String>>::deserialize_capped_with_witness(
        StrOnlyDeserializer {
            raw: exact,
            borrowed: false,
        },
        |_| Err::<String, _>("unexpected overflow on exact cap"),
    )
    .expect("visit_str at exact MAX must not overflow");
    assert_eq!(ok_str, exact);
    let ok_borrowed =
        <LenBytes<0, 8> as DeserializeRule<'_, String>>::deserialize_capped_with_witness(
            StrOnlyDeserializer {
                raw: exact,
                borrowed: true,
            },
            |_| Err::<String, _>("unexpected overflow on exact cap"),
        )
        .expect("visit_borrowed_str at exact MAX must not overflow");
    assert_eq!(ok_borrowed, exact);
    let ok_owned =
        <LenBytes<0, 8> as DeserializeRule<'_, String>>::deserialize_capped_with_witness(
            serde::de::value::StringDeserializer::<serde::de::value::Error>::new(exact.to_string()),
            |_| Err::<String, _>("unexpected overflow on exact cap"),
        )
        .expect("visit_string at exact MAX must not overflow");
    assert_eq!(ok_owned, exact);
}
