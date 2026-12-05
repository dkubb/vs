//! String-parsing and wire-ingress boundaries across rule families (`VS-CORE-05`,
//! `VS-CORE-06`, `VS-PRIM-02`, `VS-PRIM-05`, `VS-PRIM-06`, `VS-TEST-01`, `ARC-TEST-01`).
//!
//! Exercises:
//! - `FromStr`, `TryFrom<&str>`, and `TryFrom<String>` returning the exact same
//!   flat domain error via `refinement!`.
//! - `closed_set!` string parsing (`parse`, `FromStr`, `TryFrom<&str>`) and
//!   bounded `ClosedSetError` diagnostics.
//! - Feature-gated string/wire boundaries: `parse_then_refine` + `serde`,
//!   `HttpUrl::parse`, and `decimal!` / `date!` string parsing & round-trips.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on string/wire ingress boundaries"
)]

use core::str::FromStr;
use vs::primitive::{AsciiAlphanumeric, EachChar, LenChars, StringError};
use vs::{And, ClosedSet, closed_set, refinement};

refinement! {
    /// Flight code: 3..=8 ASCII alphanumeric characters.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub FlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error shared across `try_new`, `FromStr`, and `TryFrom`.
    #[derive(Clone, Copy)]
    error StringError => pub FlightCodeError {
        /// Character count outside `3..=8`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count.
            actual: usize,
        }: "flight code length {actual} not in 3..=8",
        /// Non-ASCII-alphanumeric character at byte `offset`.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of offending character.
            offset: usize,
        }: "flight code character at byte offset {offset} is not ASCII alphanumeric",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}

impl FromStr for FlightCode {
    type Err = FlightCodeError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::try_from(s)
    }
}

closed_set! {
    /// Wire-string closed set for transport protocols.
    pub enum TransportMode {
        /// Plain HTTP/1.1 or HTTP/2.
        Http = "http",
        /// gRPC over HTTP/2.
        Grpc = "grpc",
        /// WebSocket stream.
        WebSocket = "ws",
    }
}

#[test]
fn from_str_try_from_str_and_try_from_string_share_one_flat_error() {
    let via_parse: FlightCode = "BA117".parse().unwrap();
    let via_slice = FlightCode::try_from("BA117").unwrap();
    let via_owned = FlightCode::try_from(String::from("BA117")).unwrap();
    assert_eq!(via_parse, via_slice);
    assert_eq!(via_slice, via_owned);
    assert_eq!(via_parse.to_string(), "BA117");

    let err_parse = "BA".parse::<FlightCode>().unwrap_err();
    let err_slice = FlightCode::try_from("BA").unwrap_err();
    let err_owned = FlightCode::try_from(String::from("BA")).unwrap_err();
    assert_eq!(err_parse, FlightCodeError::Length { actual: 2 });
    assert_eq!(err_slice, err_parse);
    assert_eq!(err_owned, err_parse);

    let bad_char = "BA 17".parse::<FlightCode>().unwrap_err();
    assert_eq!(bad_char, FlightCodeError::BadChar { offset: 2 });
}

#[test]
fn closed_set_parses_wire_strings_and_rejects_unknown_inputs() {
    let mode: TransportMode = "grpc".parse().unwrap();
    assert_eq!(mode, TransportMode::Grpc);
    assert_eq!(
        TransportMode::try_from("ws").unwrap(),
        TransportMode::WebSocket
    );
    assert_eq!(mode.as_str(), "grpc");
    assert_eq!(mode.to_string(), "grpc");

    let err = "ftp".parse::<TransportMode>().unwrap_err();
    assert_eq!(err.value(), "ftp");
    assert_eq!(err.expected(), TransportMode::members());
}

#[cfg(feature = "serde")]
mod serde_ingress {
    use super::{FlightCode, TransportMode};
    use core::fmt::{self, Display, Formatter};
    use vs::{Model, Refined, Rule, SpecRule, parse_then_refine};

    /// Custom hand-written rule demonstrating `deserialize_rule!` / `parse_then_refine`.
    struct PrefixId;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct MissingPrefix;

    impl Model for MissingPrefix {
        type M = Self;
    }

    impl Display for MissingPrefix {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("identifier must start with \"id_\"")
        }
    }

    impl SpecRule<String> for PrefixId {
        type Error = MissingPrefix;
    }

    impl Rule<String> for PrefixId {
        fn refine(raw: String) -> Result<String, Self::Error> {
            if raw.starts_with("id_") && raw.len() > 3 {
                Ok(raw)
            } else {
                Err(MissingPrefix)
            }
        }
    }

    vs::deserialize_rule! {
        impl[] DeserializeRule<String> for PrefixId
    }

    #[derive(Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct WireEnvelope {
        flight: FlightCode,
        mode: TransportMode,
        correlation_id: Refined<String, PrefixId>,
    }

    #[test]
    fn parse_then_refine_and_serde_wire_envelope_round_trip_and_reject() {
        let raw = r#"{"flight":"LH401","mode":"grpc","correlation_id":"id_99"}"#;
        let env: WireEnvelope = serde_json::from_str(raw).unwrap();
        assert_eq!(env.flight.as_inner(), "LH401");
        assert_eq!(env.mode, TransportMode::Grpc);
        assert_eq!(env.correlation_id.as_inner(), "id_99");
        assert_eq!(serde_json::to_string(&env).unwrap(), raw);

        // Direct `parse_then_refine` invocation through a serde deserializer.
        let mut de = serde_json::Deserializer::from_str(r#""id_abc""#);
        let direct: Refined<String, PrefixId> =
            parse_then_refine::<String, PrefixId, _>(&mut de).unwrap();
        assert_eq!(direct.as_inner(), "id_abc");

        let mut bad_de = serde_json::Deserializer::from_str(r#""bad""#);
        let err = parse_then_refine::<String, PrefixId, _>(&mut bad_de).unwrap_err();
        assert!(err.to_string().contains("must start with"));

        drop(
            serde_json::from_str::<WireEnvelope>(
                r#"{"flight":"LH","mode":"grpc","correlation_id":"id_99"}"#,
            )
            .unwrap_err(),
        );
        drop(
            serde_json::from_str::<WireEnvelope>(
                r#"{"flight":"LH401","mode":"ssh","correlation_id":"id_99"}"#,
            )
            .unwrap_err(),
        );
    }
}

#[cfg(feature = "url")]
#[test]
fn http_url_parse_string_boundary_admits_and_rejects() {
    use vs::{HttpUrl, HttpUrlError};

    let parsed = HttpUrl::parse("https://api.example.com/v1/flights?limit=10").unwrap();
    assert_eq!(parsed.as_inner().host_str(), Some("api.example.com"));
    assert_eq!(parsed.as_inner().path(), "/v1/flights");

    assert_eq!(HttpUrl::parse(""), Err(HttpUrlError::Empty));
    assert_eq!(
        HttpUrl::parse("ftp://api.example.com/file"),
        Err(HttpUrlError::UnsupportedScheme),
    );
    assert_eq!(
        HttpUrl::parse("https://api.example.com/path#frag"),
        Err(HttpUrlError::HasFragment),
    );
}

#[cfg(all(feature = "decimal", feature = "literals"))]
#[test]
fn decimal_string_parsing_boundary_round_trips_and_rejects() {
    use rust_decimal::Decimal;
    use vs::{DecimalError, Refined, decimal};

    type UnitFare = decimal!(0.01..=9999.99);

    let parsed: Decimal = "149.95".parse().unwrap();
    let fare = Refined::<Decimal, UnitFare>::try_new(parsed).unwrap();
    assert_eq!(fare.as_inner().to_string(), "149.95");

    let zero: Decimal = "0.00".parse().unwrap();
    assert_eq!(
        Refined::<Decimal, UnitFare>::try_new(zero),
        Err(DecimalError::OutOfRange { value: zero }),
    );
    drop("not-a-decimal".parse::<Decimal>().unwrap_err());
}

#[cfg(all(feature = "chrono", feature = "literals"))]
#[test]
fn date_string_parsing_boundary_round_trips_and_rejects() {
    use chrono::NaiveDate;
    use vs::{DateError, Refined, date};

    type BookingDate = date!(2025 - 01 - 01..=2035 - 12 - 31);

    let parsed: NaiveDate = "2026-07-04".parse().unwrap();
    let date_val = Refined::<NaiveDate, BookingDate>::try_new(parsed).unwrap();
    assert_eq!(date_val.as_inner().to_string(), "2026-07-04");

    let too_early: NaiveDate = "2024-12-31".parse().unwrap();
    assert_eq!(
        Refined::<NaiveDate, BookingDate>::try_new(too_early),
        Err(DateError::OutOfRange { value: too_early }),
    );
    let parse_err = "2026-02-30".parse::<NaiveDate>().unwrap_err();
    assert_ne!(parse_err.to_string(), "");
}
