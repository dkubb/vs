//! End-to-end `serde` round-trips for `refinement!` and `record!` domain types
//! (`VS-ID-03`, `VS-CORE-06`, `VS-API-03`, `ARC-L3-01`, `ARC-L3-02`,
//! `ARC-L4-01`).
//!
//! Covers:
//! 1. `refinement!` simple form, error-block form, and canonicalising
//!    transformer form (transparent wire shape, domain error text on ingress
//!    rejection, and ingress canonicalisation stability).
//! 2. `record!` pure single-source (`rule(...)`) and split (`exec_rule` /
//!    `spec_rule` / `proof_equiv`) forms with nested `refinement!` domain types
//!    embedded as fields, plus flat struct serde rejecting unknown, duplicate,
//!    and missing fields alongside compact sequence-form decoding.
//! 3. External named domain types constructed, borrowed, formatted, serialized,
//!    and deserialized in a consumer module without naming any underlying rule
//!    or primitive error type (`VS-ID-03`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the public macro + serde API"
)]

use core::error::Error;

use serde::{Deserialize, Serialize};
use vs::primitive::{
    AsciiDigit, AsciiLowercase as AsciiLowerChar, CharEither, EachChar, LenChars, NumericError,
    StringError, Within,
};
use vs::transform::{AsciiLowercase, Trim};
use vs::{And, record, refinement};

// ─── Domain module: producer owns the rules; consumers see only domain types ─

mod domain {
    use super::*;

    // Simple-form `refinement!` (`const try_new` + `Display`).
    refinement! {
        /// Network port in `1..=60000`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub Port: u16, Within<1, 60_000>;
        const try_new;
        impl Display;
        verified(Clone, Eq, Ord);
    }

    // Error-block `refinement!` over `LenChars<3, 32>`.
    refinement! {
        /// Nominal display-name newtype. The inner `Refined<...>` field is
        /// private so callers cannot bypass `try_new`.
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub UserName: String, LenChars<3, 32>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;

        /// Flat domain error for [`UserName`].
        error StringError => pub UserNameError {
            /// Length (in characters) outside `3..=32`.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count of the offending string.
                actual: usize,
            }: "user name length {actual} not in 3..=32",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadChar { .. }
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    // Error-block `refinement!` over `Within<0, 150>` (total error mapping).
    refinement! {
        /// Nominal age newtype. The inner `Refined<...>` is private.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub Age: u8, Within<0, 150>;
        impl Display;

        /// Flat domain error for [`Age`].
        error NumericError => pub AgeError {
            /// Value outside `0..=150`.
            NumericError::OutOfRange { value } => OutOfRange {
                /// Offending value widened losslessly into `i128`.
                value: i128,
            }: "age {value} not in 0..=150",
        }
    }

    // Canonicalising `refinement!` (`Trim<AsciiLowercase<...>>`) with error block.
    refinement! {
        /// Normalized lowercase alphanumeric slug (`2..=16` chars after trimming
        /// and ASCII case folding).
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub Slug: String, Trim<AsciiLowercase<And<LenChars<2, 16>, EachChar<CharEither<AsciiLowerChar, AsciiDigit>>>>>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;
        no_proptest;

        /// Flat domain error for [`Slug`].
        error StringError => pub SlugError {
            /// Trimmed character count outside `2..=16`.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed trimmed character count.
                actual: usize,
            }: "slug length {actual} not in 2..=16",
            /// Character outside `[a-z0-9]` after case folding.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of the offending character.
                offset: usize,
            }: "slug character at byte offset {offset} is not alphanumeric",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    // Calendar year embedded inside a split-form `record!`.
    refinement! {
        /// Calendar year in `2000..=2100`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub Year: u16, Within<2000, 2100>;
        const try_new;
        impl Display;
        verified(Clone, Eq, Ord);
    }

    // Pure single-source `record!` (`rule(...)`) embedding a `refinement!` field.
    record! {
        /// Closed port range where `start <= end`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub struct PortRange {
            /// Inclusive lower port.
            start: Port,
            /// Inclusive upper port.
            end: Port,
        }

        rule(start, end) {
            if *start <= *end {
                Ok(())
            } else {
                Err(PortRangeError::Inverted)
            }
        }

        /// Error returned by [`PortRange::try_new`].
        #[derive(Clone, Copy)]
        error PortRangeError {
            /// Upper port precedes lower port.
            Inverted => "port range start must be <= end",
        }
    }

    // Split `exec_rule` / `spec_rule` / `proof_equiv` `record!` with nested
    // `refinement!` fields (`Year`).
    record! {
        /// Closed calendar year window where `start <= end`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub struct YearWindow {
            /// Inclusive start year.
            start: Year,
            /// Inclusive end year.
            end: Year,
        }

        exec_rule(start, end) {
            if *start.as_inner() <= *end.as_inner() {
                Ok(())
            } else {
                Err(YearWindowError::EndBeforeStart {
                    start: *start.as_inner(),
                    end: *end.as_inner(),
                })
            }
        }

        spec_rule(start, end) {
            if start <= end {
                Ok(())
            } else {
                Err(YearWindowError::EndBeforeStart {
                    start: start as u16,
                    end: end as u16,
                })
            }
        }

        proof_equiv(start, end) {
            let _ = (start, end);
        }

        /// Error returned by [`YearWindow::try_new`].
        #[derive(Clone, Copy)]
        error YearWindowError {
            /// End year precedes start year.
            EndBeforeStart {
                /// Supplied start year.
                start: u16,
                /// Supplied end year.
                end: u16,
            } => "end year {end} precedes start year {start}",
        }
    }
}

/// Consumer module (`VS-ID-03`): imports ONLY the external named domain types
/// and error enums — zero imports of `vs`, any `Rule`, `Within`, `LenChars`,
/// `Trim`, `Refined`, or primitive error types.
mod consumer {
    use super::domain::{Age, Port, PortRange, Slug, SlugError, UserName, YearWindow};
    use serde::{Deserialize, Serialize};

    #[derive(Debug, Serialize, Deserialize, PartialEq, Eq)]
    #[serde(deny_unknown_fields)]
    pub struct ServiceProfile {
        pub name: UserName,
        pub slug: Slug,
        pub age: Age,
        pub port: Port,
        pub ports: PortRange,
        pub window: YearWindow,
    }

    pub fn parse_and_format_slug(raw: &str) -> Result<String, SlugError> {
        let slug = Slug::try_from(raw)?;
        let borrowed: &str = slug.as_ref();
        Ok(format!("{slug} ({})", borrowed.len()))
    }

    pub fn deserialize_profile(json: &str) -> Result<ServiceProfile, serde_json::Error> {
        serde_json::from_str(json)
    }

    pub fn serialize_profile(profile: &ServiceProfile) -> Result<String, serde_json::Error> {
        serde_json::to_string(profile)
    }
}

use domain::{
    Age, AgeError, Port, PortRange, Slug, SlugError, UserName, UserNameError, Year, YearWindow,
};

// ─── Outer payload. `deny_unknown_fields` is the struct's job. ───────────────

#[derive(Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct UserInput {
    name: UserName,
    age: Age,
}

#[test]
fn user_input_round_trips_through_json_transparently() {
    let original = UserInput {
        name: UserName::try_new("Alice".to_string()).unwrap(),
        age: Age::try_new(30).unwrap(),
    };
    let json = serde_json::to_string(&original).unwrap();
    assert_eq!(json, r#"{"name":"Alice","age":30}"#);
    let parsed: UserInput = serde_json::from_str(&json).unwrap();
    assert_eq!(parsed, original);
    assert_eq!(parsed.name.as_inner(), "Alice");
    assert_eq!(*parsed.age.as_inner(), 30);
}

#[test]
fn deserialize_rejects_invalid_name_with_domain_text() {
    let bad_name = serde_json::from_str::<UserInput>(r#"{"name":"AB","age":30}"#).unwrap_err();
    assert_eq!(
        bad_name.to_string(),
        "user name length 2 not in 3..=32 at line 1 column 12",
    );
}

#[test]
fn deserialize_rejects_out_of_range_age_with_domain_text() {
    let bad_age = serde_json::from_str::<UserInput>(r#"{"name":"Alice","age":200}"#).unwrap_err();
    assert_eq!(
        bad_age.to_string(),
        "age 200 not in 0..=150 at line 1 column 26",
    );
}

#[test]
fn deny_unknown_fields_rejects_extra_keys_on_outer_struct() {
    let unknown_field: Result<UserInput, _> =
        serde_json::from_str(r#"{"name":"Alice","age":30,"email":"x"}"#);
    unknown_field.unwrap_err();
}

#[test]
fn flat_domain_errors_implement_display_and_error_traits() {
    let _: &dyn Error = &UserNameError::Length { actual: 1 };
    let _: &dyn Error = &AgeError::OutOfRange { value: 200 };
    let _: &dyn Error = &SlugError::BadChar { offset: 3 };
    assert_eq!(
        UserNameError::Length { actual: 1 }.to_string(),
        "user name length 1 not in 3..=32",
    );
}

#[test]
fn simple_and_canonicalising_refinements_round_trip_and_stabilise_at_ingress() {
    // Simple `refinement!` (`const try_new`) round-trip & rejection.
    let port = Port::try_new(8080).unwrap();
    assert_eq!(serde_json::to_string(&port).unwrap(), "8080");
    let port_round: Port = serde_json::from_str("8080").unwrap();
    assert_eq!(port_round, port);
    let zero_port = serde_json::from_str::<Port>("0").unwrap_err();
    assert!(zero_port.to_string().contains("not in admissible range"));

    // Canonicalising `refinement!`: ingress normalizes and satisfies
    // `decode(encode(decode(r))) == decode(r)` (`VS-CORE-06`).
    let raw_json = r#""  HeLLo42  ""#;
    let first: Slug = serde_json::from_str(raw_json).unwrap();
    assert_eq!(first.as_inner(), "hello42");
    let encoded = serde_json::to_string(&first).unwrap();
    assert_eq!(encoded, r#""hello42""#);
    let second: Slug = serde_json::from_str(&encoded).unwrap();
    assert_eq!(second, first);

    // Rejects after trimming when trimmed length is too short, using domain text.
    let blank = serde_json::from_str::<Slug>(r#""   a   ""#).unwrap_err();
    assert_eq!(blank.to_string(), "slug length 1 not in 2..=16");

    // Rejects non-alphanumeric character with trimmed offset and domain text.
    let bad_char = serde_json::from_str::<Slug>(r#""  ab-cd  ""#).unwrap_err();
    assert_eq!(
        bad_char.to_string(),
        "slug character at byte offset 2 is not alphanumeric",
    );
}

#[test]
fn pure_and_split_records_with_nested_refinements_round_trip_and_gate_wire_shapes() {
    // Pure `record!` (`rule(...)`) with nested `Port`.
    let ports =
        PortRange::try_new(Port::try_new(8000).unwrap(), Port::try_new(8080).unwrap()).unwrap();
    let ports_json = serde_json::to_string(&ports).unwrap();
    assert_eq!(ports_json, r#"{"start":8000,"end":8080}"#);
    assert_eq!(
        serde_json::from_str::<PortRange>(&ports_json).unwrap(),
        ports
    );
    assert_eq!(
        serde_json::from_str::<PortRange>("[8000,8080]").unwrap(),
        ports
    );

    // Inner `Port` failure surfaces before cross-field rule.
    let bad_inner_port =
        serde_json::from_str::<PortRange>(r#"{"start":0,"end":8080}"#).unwrap_err();
    assert!(
        bad_inner_port
            .to_string()
            .contains("not in admissible range")
    );

    // Cross-field failure surfaces `PortRangeError` text.
    let inverted_ports =
        serde_json::from_str::<PortRange>(r#"{"start":9000,"end":8080}"#).unwrap_err();
    assert!(
        inverted_ports
            .to_string()
            .contains("port range start must be <= end")
    );

    // Split `record!` (`exec_rule` / `spec_rule` / `proof_equiv`) with nested `Year`.
    let window =
        YearWindow::try_new(Year::try_new(2020).unwrap(), Year::try_new(2025).unwrap()).unwrap();
    let window_json = serde_json::to_string(&window).unwrap();
    assert_eq!(window_json, r#"{"start":2020,"end":2025}"#);
    assert_eq!(
        serde_json::from_str::<YearWindow>(&window_json).unwrap(),
        window
    );
    assert_eq!(
        serde_json::from_str::<YearWindow>("[2020,2025]").unwrap(),
        window
    );

    // Inner `Year` out-of-range rejection.
    let bad_year = serde_json::from_str::<YearWindow>(r#"{"start":1999,"end":2025}"#).unwrap_err();
    assert!(bad_year.to_string().contains("not in admissible range"));

    // Cross-field rejection on both object and sequence inputs.
    for input in [r#"{"start":2025,"end":2020}"#, "[2025,2020]"] {
        let err = serde_json::from_str::<YearWindow>(input).unwrap_err();
        assert!(
            err.to_string()
                .contains("end year 2020 precedes start year 2025")
        );
    }

    // Flat struct serde rejects unknown, duplicate, and missing fields.
    let unknown =
        serde_json::from_str::<YearWindow>(r#"{"start":2020,"end":2025,"extra":1}"#).unwrap_err();
    assert!(unknown.to_string().contains("unknown field `extra`"));

    let dup = serde_json::from_str::<YearWindow>(r#"{"start":2020,"start":2021,"end":2025}"#)
        .unwrap_err();
    assert!(dup.to_string().contains("duplicate field `start`"));

    let missing = serde_json::from_str::<YearWindow>(r#"{"start":2020}"#).unwrap_err();
    assert!(missing.to_string().contains("missing field `end`"));
}

#[test]
fn external_consumer_operates_on_domain_types_without_naming_rules() {
    assert_eq!(
        consumer::parse_and_format_slug("  Alpha9  ").unwrap(),
        "alpha9 (6)",
    );
    assert_eq!(
        consumer::parse_and_format_slug("x").unwrap_err(),
        SlugError::Length { actual: 1 },
    );

    let wire = r#"{
        "name": "Alice",
        "slug": "  Svc01  ",
        "age": 30,
        "port": 443,
        "ports": {"start": 8000, "end": 8080},
        "window": {"start": 2024, "end": 2026}
    }"#;

    let profile = consumer::deserialize_profile(wire).unwrap();
    assert_eq!(profile.name.to_string(), "Alice");
    assert_eq!(profile.slug.to_string(), "svc01");
    assert_eq!(profile.age.to_string(), "30");
    assert_eq!(profile.port.to_string(), "443");
    assert_eq!(*profile.ports.start().as_inner(), 8000);
    assert_eq!(*profile.window.end().as_inner(), 2026);

    let canonical_json = consumer::serialize_profile(&profile).unwrap();
    assert_eq!(
        canonical_json,
        r#"{"name":"Alice","slug":"svc01","age":30,"port":443,"ports":{"start":8000,"end":8080},"window":{"start":2024,"end":2026}}"#,
    );
    assert_eq!(
        consumer::deserialize_profile(&canonical_json).unwrap(),
        profile,
    );
}
