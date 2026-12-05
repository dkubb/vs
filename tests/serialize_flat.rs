//! End-to-end flat object serialization (`serialize_flat!`), custom rule
//! deserialization (`deserialize_rule!`), and generated `record!` flat serde
//! (`VS-CORE-04`, `VS-CORE-06`, `VS-API-03`, `ARC-L3-02`, `ARC-L4-01`,
//! `ARC-MIG-01`).
//!
//! Covers:
//! 1. Hand-written wrapper over `Refined<..., CustomRule>` using
//!    `serialize_flat!` for flat object egress and `deserialize_rule!` for
//!    custom rule ingress (on both owned `i64` / tuple and borrowed `&'de str`
//!    carriers).
//! 2. Generated `record!` flat object and compact sequence-form codecs
//!    routing through `try_new`, rejecting unknown, duplicate, and missing
//!    fields, and propagating serializer/deserializer errors cleanly.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use std::{fmt, io};

use serde::ser::{self, Impossible, SerializeStruct};
use serde_test::{
    Token as SerdeToken, assert_de_tokens, assert_de_tokens_error, assert_ser_tokens_error,
};
use vs::{Model, Refined, Rule, SpecRule, StableModel, deserialize_rule, record, serialize_flat};

// ─── 1. Hand-written `serialize_flat!` + `deserialize_rule!` types ───────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct NotMultiple {
    value: i64,
    divisor: i64,
}

impl Model for NotMultiple {
    type M = Self;
}

impl StableModel for NotMultiple {}

impl fmt::Display for NotMultiple {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "value {} is not a multiple of {}",
            self.value, self.divisor
        )
    }
}

impl core::error::Error for NotMultiple {}

struct MultipleOf<const N: i64>;

impl<const N: i64> SpecRule<i64> for MultipleOf<N> {
    type Error = NotMultiple;
}

impl<const N: i64> Rule<i64> for MultipleOf<N> {
    fn refine(raw: i64) -> Result<i64, Self::Error> {
        if N != 0 && raw.checked_rem(N) == Some(0) {
            Ok(raw)
        } else {
            Err(NotMultiple {
                value: raw,
                divisor: N,
            })
        }
    }
}

deserialize_rule! {
    impl[const N: i64] DeserializeRule<i64> for MultipleOf<N>
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MissingPrefix;

impl Model for MissingPrefix {
    type M = Self;
}

impl StableModel for MissingPrefix {}

impl fmt::Display for MissingPrefix {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("tag must start with \"vs:\"")
    }
}

impl core::error::Error for MissingPrefix {}

struct PrefixedTag;

impl SpecRule<&str> for PrefixedTag {
    type Error = MissingPrefix;
}

impl Rule<&str> for PrefixedTag {
    fn refine(raw: &str) -> Result<&str, Self::Error> {
        if raw.starts_with("vs:") && raw.len() > 3 {
            Ok(raw)
        } else {
            Err(MissingPrefix)
        }
    }
}

// Non-`'static` borrowed carrier (`VS-CORE-04`) works directly with `deserialize_rule!`.
deserialize_rule! {
    impl[] DeserializeRule<&'de str> for PrefixedTag
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FlatTokenError;

impl Model for FlatTokenError {
    type M = Self;
}

impl StableModel for FlatTokenError {}

impl fmt::Display for FlatTokenError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("flat token expires_in must be greater than zero")
    }
}

impl core::error::Error for FlatTokenError {}

struct FlatTokenRule;

impl SpecRule<(u64, u64, Option<String>)> for FlatTokenRule {
    type Error = FlatTokenError;
}

impl Rule<(u64, u64, Option<String>)> for FlatTokenRule {
    fn refine(raw: (u64, u64, Option<String>)) -> Result<(u64, u64, Option<String>), Self::Error> {
        if raw.1 == 0 {
            Err(FlatTokenError)
        } else {
            Ok(raw)
        }
    }
}

deserialize_rule! {
    impl[] DeserializeRule<(u64, u64, Option<String>)> for FlatTokenRule
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FlatToken(Refined<(u64, u64, Option<String>), FlatTokenRule>);

impl FlatToken {
    fn try_new(
        created_at: u64,
        expires_in: u64,
        refresh_token: Option<String>,
    ) -> Result<Self, FlatTokenError> {
        Refined::try_new((created_at, expires_in, refresh_token)).map(Self)
    }

    const fn as_parts(&self) -> &(u64, u64, Option<String>) {
        self.0.as_inner()
    }
}

serialize_flat! {
    impl Serialize for FlatToken as |token| {
        "created_at" => token.as_parts().0,
        "expires_in" => token.as_parts().1,
        "refresh_token" => token.as_parts().2.as_ref(),
    }
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RawFlatToken {
    created_at: u64,
    expires_in: u64,
    refresh_token: Option<String>,
}

impl<'de> serde::Deserialize<'de> for FlatToken {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = RawFlatToken::deserialize(deserializer)?;
        Self::try_new(raw.created_at, raw.expires_in, raw.refresh_token)
            .map_err(serde::de::Error::custom)
    }
}

// ─── 2. Generated `record!` flat object + sequence codec ─────────────────────

record! {
    #[derive(Debug, Clone, PartialEq, Eq)]
    struct Token {
        created_at: u64,
        expires_in: u64,
        refresh_token: Option<String>,
    }

    rule(created_at, expires_in, refresh_token) {
        let _: (&u64, &Option<String>) = (created_at, refresh_token);

        if *expires_in == 0 {
            Err(TokenError::ZeroLifetime)
        } else {
            Ok(())
        }
    }

    error TokenError {
        ZeroLifetime => "expires_in must be greater than zero",
    }
}

// ─── Fault-injecting writers & serializers ───────────────────────────────────

#[derive(Debug, Default)]
struct JsonBytes {
    bytes: Vec<u8>,
    fail_after: Option<usize>,
}

impl JsonBytes {
    const fn fail_after(limit: usize) -> Self {
        Self {
            bytes: Vec::new(),
            fail_after: Some(limit),
        }
    }

    fn into_string(self) -> String {
        String::from_utf8(self.bytes).unwrap()
    }
}

impl io::Write for JsonBytes {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }

        let Some(limit) = self.fail_after else {
            self.bytes.extend_from_slice(buf);
            return Ok(buf.len());
        };

        let remaining = limit.saturating_sub(self.bytes.len());
        if remaining == 0 {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "configured write failure",
            ));
        }

        let written = remaining.min(buf.len());
        if let Some(head) = buf.get(..written) {
            self.bytes.extend_from_slice(head);
        }
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FieldSerializeError;

impl fmt::Display for FieldSerializeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("field serializer failed")
    }
}

impl core::error::Error for FieldSerializeError {}

impl ser::Error for FieldSerializeError {
    fn custom<T>(_message: T) -> Self
    where
        T: fmt::Display,
    {
        Self
    }
}

struct FailingRecordSerializer<const FAIL_FIELD: bool>;

struct FailingRecordSerializeStruct<const FAIL_FIELD: bool>;

impl<const FAIL_FIELD: bool> SerializeStruct for FailingRecordSerializeStruct<FAIL_FIELD> {
    type Error = FieldSerializeError;
    type Ok = ();

    fn serialize_field<T>(&mut self, _key: &'static str, _value: &T) -> Result<(), Self::Error>
    where
        T: serde::Serialize + ?Sized,
    {
        if FAIL_FIELD {
            Err(FieldSerializeError)
        } else {
            Ok(())
        }
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        if FAIL_FIELD {
            Ok(())
        } else {
            Err(FieldSerializeError)
        }
    }
}

impl<const FAIL_FIELD: bool> ser::Serializer for FailingRecordSerializer<FAIL_FIELD> {
    type Error = FieldSerializeError;
    type Ok = ();
    type SerializeMap = Impossible<(), FieldSerializeError>;
    type SerializeSeq = Impossible<(), FieldSerializeError>;
    type SerializeStruct = FailingRecordSerializeStruct<FAIL_FIELD>;
    type SerializeStructVariant = Impossible<(), FieldSerializeError>;
    type SerializeTuple = Impossible<(), FieldSerializeError>;
    type SerializeTupleStruct = Impossible<(), FieldSerializeError>;
    type SerializeTupleVariant = Impossible<(), FieldSerializeError>;

    fn serialize_bool(self, _value: bool) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_i8(self, _value: i8) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_i16(self, _value: i16) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_i32(self, _value: i32) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_i64(self, _value: i64) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_u8(self, _value: u8) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_u16(self, _value: u16) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_u32(self, _value: u32) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_u64(self, _value: u64) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_f32(self, _value: f32) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_f64(self, _value: f64) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_char(self, _value: char) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_str(self, _value: &str) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_bytes(self, _value: &[u8]) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_none(self) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_some<T>(self, _value: &T) -> Result<Self::Ok, Self::Error>
    where
        T: serde::Serialize + ?Sized,
    {
        Err(FieldSerializeError)
    }

    fn serialize_unit(self) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_unit_struct(self, _name: &'static str) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_unit_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
    ) -> Result<Self::Ok, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_newtype_struct<T>(
        self,
        _name: &'static str,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error>
    where
        T: serde::Serialize + ?Sized,
    {
        Err(FieldSerializeError)
    }

    fn serialize_newtype_variant<T>(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error>
    where
        T: serde::Serialize + ?Sized,
    {
        Err(FieldSerializeError)
    }

    fn serialize_seq(self, _len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_tuple(self, _len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleStruct, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_map(self, _len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        Err(FieldSerializeError)
    }

    fn serialize_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        Ok(FailingRecordSerializeStruct)
    }

    fn serialize_struct_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStructVariant, Self::Error> {
        Err(FieldSerializeError)
    }
}

fn serialize_to_json<T: serde::Serialize>(value: &T) -> String {
    let mut writer = JsonBytes::default();
    serde_json::to_writer(&mut writer, value).unwrap();
    writer.into_string()
}

// ─── Tests for `serialize_flat!` + `deserialize_rule!` ───────────────────────

#[test]
fn deserialize_rule_handles_owned_and_borrowed_custom_rules() {
    // Owned `i64` custom rule with const generic parameter.
    let mult: Refined<i64, MultipleOf<5>> = serde_json::from_str("25").unwrap();
    assert_eq!(*mult.as_inner(), 25);
    assert_eq!(serde_json::to_string(&mult).unwrap(), "25");

    let bad_mult = serde_json::from_str::<Refined<i64, MultipleOf<5>>>("26").unwrap_err();
    assert_eq!(bad_mult.to_string(), "value 26 is not a multiple of 5");

    // Borrowed `&'de str` custom rule (`VS-CORE-04`, zero-copy).
    let wire = String::from(r#""vs:alpha""#);
    let tag: Refined<&str, PrefixedTag> = serde_json::from_str(&wire).unwrap();
    assert_eq!(*tag.as_inner(), "vs:alpha");
    assert_eq!(serde_json::to_string(&tag).unwrap(), r#""vs:alpha""#);

    let bad_tag =
        serde_json::from_str::<Refined<&str, PrefixedTag>>(r#""other:alpha""#).unwrap_err();
    assert_eq!(bad_tag.to_string(), r#"tag must start with "vs:""#);

    // Direct `Refined<(u64, u64, Option<String>), FlatTokenRule>` via `deserialize_rule!`.
    let tuple_ok: Refined<(u64, u64, Option<String>), FlatTokenRule> =
        serde_json::from_str(r#"[1700000000,3600,"rtok"]"#).unwrap();
    assert_eq!(tuple_ok.as_inner().1, 3_600);
    let tuple_bad = serde_json::from_str::<Refined<(u64, u64, Option<String>), FlatTokenRule>>(
        "[1700000000,0,null]",
    )
    .unwrap_err();
    assert!(
        tuple_bad
            .to_string()
            .contains("flat token expires_in must be greater than zero")
    );
}

#[test]
fn direct_serialize_flat_round_trips_and_propagates_errors() {
    let token_none = FlatToken::try_new(1_700_000_000, 3_600, None).unwrap();
    let json_none = serialize_to_json(&token_none);
    assert_eq!(
        json_none,
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":null}"#,
    );
    assert_eq!(
        serde_json::from_str::<FlatToken>(&json_none).unwrap(),
        token_none,
    );

    let token_some = FlatToken::try_new(1_700_000_000, 3_600, Some("rtok".to_string())).unwrap();
    let json_some = serialize_to_json(&token_some);
    assert_eq!(
        json_some,
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":"rtok"}"#,
    );
    assert_eq!(
        serde_json::from_str::<FlatToken>(&json_some).unwrap(),
        token_some,
    );

    // Rejection through `try_new` on flat object ingress.
    let bad = serde_json::from_str::<FlatToken>(
        r#"{"created_at":1700000000,"expires_in":0,"refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(
        bad.to_string()
            .contains("flat token expires_in must be greater than zero")
    );

    // Serializer error propagation on `serialize_flat!` output.
    let mut start_fail = JsonBytes::fail_after(0);
    assert!(
        serde_json::to_writer(&mut start_fail, &token_none)
            .unwrap_err()
            .is_io()
    );
    assert_eq!(
        serde::Serialize::serialize(&token_none, FailingRecordSerializer::<true>).unwrap_err(),
        FieldSerializeError,
    );
    assert_eq!(
        serde::Serialize::serialize(&token_none, FailingRecordSerializer::<false>).unwrap_err(),
        FieldSerializeError,
    );
    assert_ser_tokens_error(
        &token_none,
        &[
            SerdeToken::Struct {
                name: "FlatToken",
                len: 3,
            },
            SerdeToken::Str("created_at"),
            SerdeToken::U64(1_700_000_000),
            SerdeToken::Str("wrong"),
        ],
        r#"expected Token::Str("wrong") but serialized as Str("expires_in")"#,
    );
}

// ─── Tests for generated `record!` flat object + sequence codec ──────────────

#[test]
fn serialize_flat_writes_exact_json_for_refined_tuple_carrier() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();

    let json = serialize_to_json(&token);

    assert_eq!(
        json,
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":null}"#,
    );
}

#[test]
fn serialize_flat_preserves_option_some_projection() {
    let token = Token::try_new(1_700_000_000, 3_600, Some("rtok".to_string())).unwrap();

    let json = serialize_to_json(&token);

    assert_eq!(
        json,
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":"rtok"}"#,
    );
}

#[test]
fn record_accessors_and_into_parts_are_named_tuple_projections() {
    let token = Token::try_new(1_700_000_000, 3_600, Some("rtok".to_string())).unwrap();

    assert_eq!(token.created_at(), &1_700_000_000);
    assert_eq!(token.expires_in(), &3_600);
    assert_eq!(token.refresh_token().as_deref(), Some("rtok"));
    assert_eq!(
        token.into_parts(),
        (1_700_000_000, 3_600, Some("rtok".to_string())),
    );
}

#[test]
fn record_try_new_rejects_cross_field_failure_with_domain_error() {
    let error = Token::try_new(1_700_000_000, 0, None).unwrap_err();

    assert_eq!(error, TokenError::ZeroLifetime);
    assert_eq!(error.to_string(), "expires_in must be greater than zero");
    let _: &dyn core::error::Error = &error;
}

#[test]
fn serialize_flat_propagates_json_struct_start_error() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();
    let mut writer = JsonBytes::fail_after(0);

    let err = serde_json::to_writer(&mut writer, &token).unwrap_err();

    assert!(err.is_io());
}

#[test]
fn serialize_flat_propagates_json_field_error() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();
    let mut writer = JsonBytes::fail_after(1);

    let err = serde_json::to_writer(&mut writer, &token).unwrap_err();

    assert!(err.is_io());
}

#[test]
fn record_serialize_propagates_later_json_field_error() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();
    let mut writer = JsonBytes::fail_after(r#"{"created_at":1700000000"#.len());

    let err = serde_json::to_writer(&mut writer, &token).unwrap_err();

    assert!(err.is_io());
}

#[test]
fn record_serialize_propagates_token_field_error() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();

    assert_ser_tokens_error(
        &token,
        &[
            SerdeToken::Struct {
                name: "Token",
                len: 3,
            },
            SerdeToken::Str("created_at"),
            SerdeToken::U64(1_700_000_000),
            SerdeToken::Str("wrong"),
        ],
        r#"expected Token::Str("wrong") but serialized as Str("expires_in")"#,
    );
}

#[test]
fn record_serialize_propagates_direct_serialize_field_error() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();

    let err = serde::Serialize::serialize(&token, FailingRecordSerializer::<true>).unwrap_err();

    assert_eq!(err, FieldSerializeError);
}

#[test]
fn record_serialize_propagates_direct_serialize_end_error() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();

    let err = serde::Serialize::serialize(&token, FailingRecordSerializer::<false>).unwrap_err();

    assert_eq!(err, FieldSerializeError);
}

#[test]
fn deserialize_still_routes_through_try_new() {
    let token: Token =
        serde_json::from_str(r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":null}"#)
            .unwrap();

    assert_eq!(token.created_at(), &1_700_000_000);
    assert_eq!(token.expires_in(), &3_600);
    assert!(token.refresh_token().is_none());

    let err = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"expires_in":0,"refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(
        err.to_string()
            .contains("expires_in must be greater than zero")
    );
}

#[test]
fn record_deserialize_accepts_sequence_form_structs() {
    let token = Token::try_new(1_700_000_000, 3_600, None).unwrap();

    assert_de_tokens(
        &token,
        &[
            SerdeToken::Seq { len: Some(3) },
            SerdeToken::U64(1_700_000_000),
            SerdeToken::U64(3_600),
            SerdeToken::None,
            SerdeToken::SeqEnd,
        ],
    );
}

#[test]
fn record_deserialize_rejects_short_sequence_form_structs() {
    assert_de_tokens_error::<Token>(
        &[
            SerdeToken::Seq { len: Some(2) },
            SerdeToken::U64(1_700_000_000),
            SerdeToken::U64(3_600),
            SerdeToken::SeqEnd,
        ],
        "invalid length 2, expected struct Token",
    );
}

#[test]
fn record_deserialize_propagates_sequence_field_decode_error() {
    assert_de_tokens_error::<Token>(
        &[SerdeToken::Seq { len: Some(3) }, SerdeToken::Str("bad")],
        "invalid type: string \"bad\", expected u64",
    );

    assert_de_tokens_error::<Token>(
        &[
            SerdeToken::Seq { len: Some(3) },
            SerdeToken::U64(1_700_000_000),
            SerdeToken::Str("bad"),
        ],
        "invalid type: string \"bad\", expected u64",
    );

    assert_de_tokens_error::<Token>(
        &[
            SerdeToken::Seq { len: Some(3) },
            SerdeToken::U64(1_700_000_000),
            SerdeToken::U64(3_600),
            SerdeToken::I32(7),
        ],
        "invalid type: integer `7`, expected option",
    );
}

#[test]
fn record_deserialize_rejects_unknown_duplicate_and_missing_fields() {
    let unknown = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":null,"extra":1}"#,
    )
    .unwrap_err();
    assert!(unknown.to_string().contains("unknown field"));

    let duplicate = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"created_at":1700000001,"expires_in":3600,"refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(duplicate.to_string().contains("duplicate field"));

    let missing =
        serde_json::from_str::<Token>(r#"{"created_at":1700000000,"refresh_token":null}"#)
            .unwrap_err();
    assert!(missing.to_string().contains("missing field"));
}

#[test]
fn record_deserialize_rejects_each_duplicate_field() {
    let duplicate_created_at = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"created_at":1700000001,"expires_in":3600,"refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(duplicate_created_at.to_string().contains("created_at"));

    let duplicate_expires_in = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"expires_in":3600,"expires_in":7200,"refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(duplicate_expires_in.to_string().contains("expires_in"));

    let duplicate_refresh_token = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":null,"refresh_token":"rtok"}"#,
    )
    .unwrap_err();
    assert!(
        duplicate_refresh_token
            .to_string()
            .contains("refresh_token")
    );
}

#[test]
fn record_deserialize_rejects_each_missing_field() {
    let missing_created_at =
        serde_json::from_str::<Token>(r#"{"expires_in":3600,"refresh_token":null}"#).unwrap_err();
    assert!(missing_created_at.to_string().contains("created_at"));

    let missing_refresh_token =
        serde_json::from_str::<Token>(r#"{"created_at":1700000000,"expires_in":3600}"#)
            .unwrap_err();
    assert!(missing_refresh_token.to_string().contains("refresh_token"));
}

#[test]
fn record_deserialize_propagates_each_field_decode_error() {
    let bad_created_at = serde_json::from_str::<Token>(
        r#"{"created_at":"bad","expires_in":3600,"refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(bad_created_at.to_string().contains("invalid type"));

    let bad_expires_in = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"expires_in":"bad","refresh_token":null}"#,
    )
    .unwrap_err();
    assert!(bad_expires_in.to_string().contains("invalid type"));

    let bad_refresh_token = serde_json::from_str::<Token>(
        r#"{"created_at":1700000000,"expires_in":3600,"refresh_token":1}"#,
    )
    .unwrap_err();
    assert!(bad_refresh_token.to_string().contains("invalid type"));
}

#[test]
fn record_deserialize_names_expected_field_and_record_shapes() {
    assert_de_tokens_error::<Token>(
        &[SerdeToken::Map { len: Some(3) }, SerdeToken::I32(1)],
        "invalid type: integer `1`, expected record field",
    );

    let err = serde_json::from_str::<Token>("null").unwrap_err();
    assert!(err.to_string().contains("expected struct Token"));
}
