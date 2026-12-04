//! End-to-end introductory showcase of `vs` (`VS-ID-03`, `VS-TEST-01`, `ARC-TEST-01`).
//!
//! Walks the hero user journey from a minimal hand-written `Rule<i32>` and
//! `Check<T>` / `Filter<P>` up through `refinement!`, `record!`, zero-cost
//! `weaken`, `admitted_set!`, and optional `serde` + `proptest` boundaries.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the public facade API"
)]

use core::error::Error;
use core::fmt::{self, Display, Formatter};
use vs::primitive::{
    AsciiDigit, AsciiLowercase, CharEither, EachChar, LenChars, StringError, Within,
};
use vs::{And, Check, Filter, Model, Refined, Rule, SpecRule, admitted_set, record, refinement};

// ─── 1. Minimal hand-written `SpecRule` + `Rule` ────────────────────────────

/// Uninhabited marker type identifying a custom strictly-positive rule.
enum CustomPositive {}

/// Structured rejection error carrying the offending value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct NotPositive {
    value: i32,
}

impl Model for NotPositive {
    type M = Self;
}

impl Display for NotPositive {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "expected positive integer, got {}", self.value)
    }
}

impl Error for NotPositive {}

impl SpecRule<i32> for CustomPositive {
    type Error = NotPositive;
}

impl Rule<i32> for CustomPositive {
    fn refine(raw: i32) -> Result<i32, Self::Error> {
        if raw > 0 {
            Ok(raw)
        } else {
            Err(NotPositive { value: raw })
        }
    }
}

// ─── 2. Borrowed predicate via `Check<T>` + library-owned `Filter<P>` ───────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OddNumber {
    value: i32,
}

impl Model for OddNumber {
    type M = Self;
}

impl Display for OddNumber {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "expected even integer, got {}", self.value)
    }
}

impl Error for OddNumber {}

struct EvenCheck;

impl Check<i32> for EvenCheck {
    type Error = OddNumber;

    fn check(v: &i32) -> Result<(), Self::Error> {
        if (*v & 1) == 0 {
            Ok(())
        } else {
            Err(OddNumber { value: *v })
        }
    }
}

// ─── 3. Declarative `refinement!` with `const try_new`, `weaken`, flat error ─

refinement! {
    /// Any port number in `0..=60000`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub AnyPort: u16, Within<0, 60_000>;
    const try_new;
    impl Display;
    verified(Clone, Eq, Ord);
}

refinement! {
    /// Unprivileged TCP port (`1024..=60000`) weakening to [`AnyPort`].
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub AppPort: u16, Within<1024, 60_000>;
    const try_new;
    impl Display;
    verified(Clone, Eq, Ord);
    weaken into_any_port => AnyPort;
}

refinement! {
    /// Lowercase alphanumeric user handle (`3..=16` chars).
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub UserHandle: String, And<LenChars<3, 16>, EachChar<CharEither<AsciiLowercase, AsciiDigit>>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error for [`UserHandle`].
    #[derive(Clone, Copy)]
    error StringError => pub UserHandleError {
        /// Character count outside `3..=16`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count.
            actual: usize,
        }: "user handle length {actual} not in 3..=16",
        /// Disallowed character in handle.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of offending character.
            offset: usize,
        }: "user handle has disallowed character at byte offset {offset}",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}

// ─── 4. Cross-field invariant via `record!` ─────────────────────────────────

record! {
    /// Inclusive port range enforcing `start <= end` over [`AppPort`] fields.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub struct PortRange {
        /// Inclusive start port.
        start: AppPort,
        /// Inclusive end port.
        end: AppPort,
    }

    exec_rule(start, end) {
        if *start.as_inner() <= *end.as_inner() {
            Ok(())
        } else {
            Err(PortRangeError::Inverted {
                start: *start.as_inner(),
                end: *end.as_inner(),
            })
        }
    }

    spec_rule(start, end) {
        if start <= end {
            Ok(())
        } else {
            Err(PortRangeError::Inverted {
                start: start as u16,
                end: end as u16,
            })
        }
    }

    proof_equiv(start, end) {
        let _ = (start, end);
    }

    /// Error returned when `start > end`.
    #[derive(Clone, Copy)]
    error PortRangeError {
        /// Start port exceeds end port.
        Inverted {
            /// Supplied start port.
            start: u16,
            /// Supplied end port.
            end: u16,
        } => "port range start {start} exceeds end {end}",
    }
}

#[test]
fn hand_written_rule_and_filter_admit_and_reject_cleanly() {
    let refined: Refined<i32, CustomPositive> = Refined::try_new(7).unwrap();
    assert_eq!(*refined.as_inner(), 7);
    assert!(CustomPositive::accepts(7));
    assert!(!CustomPositive::accepts(0));

    let doubled: Refined<i32, Filter<EvenCheck>> =
        refined.try_map(|v| v.checked_mul(2).unwrap()).unwrap();
    assert_eq!(doubled.into_inner(), 14);

    assert_eq!(
        Refined::<i32, CustomPositive>::try_new(-1),
        Err(NotPositive { value: -1 }),
    );
    assert_eq!(
        Refined::<i32, Filter<EvenCheck>>::try_new(3),
        Err(OddNumber { value: 3 }),
    );
}

#[test]
fn refinement_record_weaken_and_admitted_set_work_end_to_end() {
    const HTTP_ALT: AppPort = match AppPort::try_new(8080) {
        Ok(p) => p,
        Err(_) => panic!("8080 is an admissible app port"),
    };
    const HIGH_PORT: AppPort = match AppPort::try_new(8443) {
        Ok(p) => p,
        Err(_) => panic!("8443 is an admissible app port"),
    };

    let any_port: AnyPort = HTTP_ALT.into_any_port();
    assert_eq!(*any_port.as_inner(), 8080);
    assert_eq!(any_port.to_string(), "8080");

    let range = PortRange::try_new(HTTP_ALT, HIGH_PORT).unwrap();
    assert_eq!(*range.start(), HTTP_ALT);
    assert_eq!(*range.end(), HIGH_PORT);
    assert_eq!(
        PortRange::try_new(HIGH_PORT, HTTP_ALT),
        Err(PortRangeError::Inverted {
            start: 8443,
            end: 8080,
        }),
    );

    let handle = UserHandle::try_from("ada42").unwrap();
    assert_eq!(<UserHandle as AsRef<str>>::as_ref(&handle), "ada42");
    assert_eq!(handle.to_string(), "ada42");
    assert_eq!(
        UserHandle::try_from("ab"),
        Err(UserHandleError::Length { actual: 2 }),
    );
    assert_eq!(
        UserHandle::try_from("ada_42"),
        Err(UserHandleError::BadChar { offset: 3 }),
    );

    // Structural schema reflection vs opaque hand-written fallback.
    assert_eq!(
        admitted_set!(u16, Within<1024, 60_000>),
        "int in 1024..=60000"
    );
    assert_eq!(
        admitted_set!(i32, CustomPositive),
        "opaque (hand-written refine)",
    );
    assert_eq!(
        admitted_set!(i32, Filter<EvenCheck>),
        "opaque (hand-written refine)",
    );
}

#[cfg(feature = "serde")]
#[test]
fn hero_domain_types_round_trip_and_reject_invalid_wire_inputs() {
    let handle = UserHandle::try_from("grace99").unwrap();
    let json = serde_json::to_string(&handle).unwrap();
    assert_eq!(json, r#""grace99""#);
    assert_eq!(serde_json::from_str::<UserHandle>(&json).unwrap(), handle);
    drop(serde_json::from_str::<UserHandle>(r#""UPPER""#).unwrap_err());

    let start = AppPort::try_new(3000).unwrap();
    let end = AppPort::try_new(3010).unwrap();
    let range = PortRange::try_new(start, end).unwrap();
    let range_json = serde_json::to_string(&range).unwrap();
    assert_eq!(range_json, r#"{"start":3000,"end":3010}"#);
    assert_eq!(
        serde_json::from_str::<PortRange>(&range_json).unwrap(),
        range,
    );
    drop(serde_json::from_str::<PortRange>(r#"{"start":4000,"end":3000}"#).unwrap_err());
    drop(serde_json::from_str::<PortRange>(r#"{"start":80,"end":3000}"#).unwrap_err());
}

#[cfg(feature = "proptest")]
proptest::proptest! {
    #[test]
    fn hero_domain_types_generate_admissible_values(
        handle in proptest::arbitrary::any::<UserHandle>(),
        port in proptest::arbitrary::any::<AppPort>(),
        range in proptest::arbitrary::any::<PortRange>(),
    ) {
        let len = handle.as_inner().chars().count();
        proptest::prop_assert!((3..=16).contains(&len));
        proptest::prop_assert!(handle.as_inner().chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit()));
        proptest::prop_assert!((1024..=60_000).contains(port.as_inner()));
        proptest::prop_assert!(*range.start().as_inner() <= *range.end().as_inner());
    }
}
