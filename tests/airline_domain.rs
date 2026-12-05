//! Multi-module, cross-family airline booking domain model (`VS-ID-03`,
//! `VS-PRIM-02`, `VS-PRIM-03`, `VS-PRIM-05`, `VS-PRIM-06`, `VS-TEST-01`,
//! `ARC-TEST-01`).
//!
//! Combines:
//! - `closed_set!` enums (`CabinClass`, `AirlineCarrier`)
//! - `refinement!` string, numeric, decimal (`decimal!`), date (`date!`), and
//!   UTC `DateTime` domain types with flat domain error enums
//! - `record!` cross-field invariants (`FlightRoute` rejecting identical origin
//!   and destination; `FlightScheduleWindow` enforcing `departure < arrival`)
//! - `TotalMap<CabinClass, TicketPrice>` total fare tables
//! - `serde` round-trips and `proptest` invariants across module boundaries

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps focus on cross-family domain composition"
)]

/// Domain boundary module encapsulating all airline refinement rules and errors.
mod domain {
    use chrono::{DateTime, NaiveDate, Utc};
    use rust_decimal::Decimal;
    use vs::primitive::{
        AsciiAlphanumeric, AsciiDigit, AsciiUppercase, CharEither, EachChar, FirstChar, LenChars,
        StringError, Within,
    };
    use vs::transform::AsciiUppercase as AsciiUppercaseTransform;
    use vs::{
        All, And, DateError, DateTimeError, DateTimeInRange, DecimalError, TotalMap, closed_set,
        date, decimal, record, refinement,
    };

    closed_set! {
        /// Cabin fare class across every scheduled flight.
        pub enum CabinClass {
            /// Standard economy cabin.
            Economy = "economy",
            /// Premium economy cabin.
            PremiumEconomy = "premium_economy",
            /// Business cabin.
            Business = "business",
            /// First-class cabin.
            First = "first",
        }
    }

    closed_set! {
        /// Operating alliance carrier codes.
        pub enum AirlineCarrier {
            /// British Airways.
            Ba = "BA",
            /// Lufthansa.
            Lh = "LH",
            /// All Nippon Airways.
            Nh = "NH",
            /// United Airlines.
            Ua = "UA",
        }
    }

    refinement! {
        /// Three-letter IATA airport code (e.g., `"LHR"`, `"JFK"`).
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub IataAirportCode: String, And<LenChars<3, 3>, EachChar<AsciiUppercase>>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;
        verified(Clone, Eq, Ord);

        /// Flat domain error for [`IataAirportCode`].
        #[derive(Clone, Copy)]
        error StringError => pub IataError {
            /// Code does not have exactly 3 characters.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count.
                actual: usize,
            }: "IATA airport code length {actual} must be 3",
            /// Character at byte `offset` is not an ASCII uppercase letter.
            StringError::BadChar { offset } => NotUppercase {
                /// UTF-8 byte offset of offending character.
                offset: usize,
            }: "IATA airport code character at byte offset {offset} must be A-Z",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    refinement! {
        /// Six-character passenger name record (PNR), stored uppercase.
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub BookingReference: String,
            AsciiUppercaseTransform<And<LenChars<6, 6>, EachChar<AsciiAlphanumeric>>>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;

        /// Flat domain error for [`BookingReference`].
        #[derive(Clone, Copy)]
        error StringError => pub PnrError {
            /// PNR does not have exactly 6 characters.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count.
                actual: usize,
            }: "booking reference length {actual} must be 6",
            /// PNR contains a non-alphanumeric character.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of offending character.
                offset: usize,
            }: "booking reference has invalid character at byte offset {offset}",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    /// Uppercase ASCII letter or digit (`A-Z`, `0-9`) for flight code bodies.
    type UpperAlnum = CharEither<AsciiUppercase, AsciiDigit>;

    refinement! {
        /// Flight designator: 3..=7 characters, uppercase letter head, uppercase
        /// alphanumeric body (e.g., `"BA117"`).
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub FlightCode: String, All<(
            LenChars<3, 7>,
            FirstChar<AsciiUppercase>,
            EachChar<UpperAlnum>,
        )>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;

        /// Flat domain error for [`FlightCode`].
        #[derive(Clone, Copy)]
        error StringError => pub FlightCodeError {
            /// Flight code length outside `3..=7`.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count.
                actual: usize,
            }: "flight code length {actual} not in 3..=7",
            /// First character is not an uppercase ASCII letter.
            StringError::BadFirstChar => BadFirstChar:
                "flight code must start with an uppercase ASCII letter",
            /// Body character is not an uppercase ASCII letter or digit.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of offending character.
                offset: usize,
            }: "flight code has invalid character at byte offset {offset}",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadHexLength { .. },
        }
    }

    refinement! {
        /// Aircraft seat capacity (`1..=853`, A380 single-class certified ceiling).
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub SeatCount: u16, Within<1, 853>;
        const try_new;
        impl Display;
        verified(Clone, Eq, Ord);
    }

    type TicketPriceRule = decimal!(1.00..=50000.00);

    refinement! {
        /// Ticket fare in USD (`1.00..=50000.00`).
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub TicketPrice: Decimal, TicketPriceRule;
        impl Display;

        /// Flat domain error for [`TicketPrice`].
        #[derive(Clone, Copy)]
        error DecimalError => pub TicketPriceError {
            /// Fare outside `1.00..=50000.00`.
            DecimalError::OutOfRange { value } => OutOfRange {
                /// Offending fare amount.
                value: Decimal,
            }: "ticket price {value} must be in 1.00..=50000.00",
            unreachable DecimalError::NotPositive { .. }
                | DecimalError::ScaleMismatch { .. }
                | DecimalError::PrecisionExceeded { .. },
        }
    }

    type OperatingDateRule = date!(2025 - 01 - 01..=2035 - 12 - 31);

    refinement! {
        /// Operating calendar date in `2025-01-01..=2035-12-31`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub OperatingDate: NaiveDate, OperatingDateRule;
        impl Display;

        /// Flat domain error for [`OperatingDate`].
        #[derive(Clone, Copy)]
        error DateError => pub OperatingDateError {
            /// Date outside the active 2025..=2035 operating horizon.
            DateError::OutOfRange { value } => OutOfHorizon {
                /// Offending date.
                value: NaiveDate,
            }: "operating date {value} outside 2025-01-01..=2035-12-31",
        }
    }

    /// UTC timestamp in `2025-01-01T00:00:00Z..=2035-12-31T23:59:59Z`.
    type ScheduleInstantRule = DateTimeInRange<1_735_689_600, 2_082_758_399>;

    refinement! {
        /// Scheduled UTC departure or arrival instant.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub ScheduleInstant: DateTime<Utc>, ScheduleInstantRule;
        impl Display;
        verified(Clone, Eq, Ord);

        /// Flat domain error for [`ScheduleInstant`].
        #[derive(Clone, Copy)]
        error DateTimeError => pub ScheduleInstantError {
            /// Timestamp outside the 2025..=2035 schedule window.
            DateTimeError::OutOfRange { value } => OutOfWindow {
                /// Offending UTC timestamp.
                value: DateTime<Utc>,
            }: "schedule instant {value} outside active window",
        }
    }

    record! {
        /// Non-trivial flight route requiring distinct origin and destination airports.
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub struct FlightRoute {
            /// Departure airport IATA code.
            origin: IataAirportCode,
            /// Arrival airport IATA code.
            destination: IataAirportCode,
        }

        exec_rule(origin, destination) {
            if origin.as_inner() == destination.as_inner() {
                Err(FlightRouteError::SameAirport)
            } else {
                Ok(())
            }
        }

        spec_rule(origin, destination) {
            if origin == destination {
                Err(FlightRouteError::SameAirport)
            } else {
                Ok(())
            }
        }

        proof_equiv(origin, destination) {
            let _ = (origin, destination);
        }

        /// Error returned when a route's origin equals its destination.
        #[derive(Clone, Copy)]
        error FlightRouteError {
            /// Origin and destination IATA codes matched.
            SameAirport => "flight route origin and destination must differ",
        }
    }

    record! {
        /// Scheduled flight time window enforcing strict `departure < arrival`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub struct FlightWindow {
            /// Scheduled UTC departure instant.
            departure: ScheduleInstant,
            /// Scheduled UTC arrival instant.
            arrival: ScheduleInstant,
        }

        exec_rule(departure, arrival) {
            if *departure.as_inner() < *arrival.as_inner() {
                Ok(())
            } else {
                Err(FlightWindowError::ArrivalNotAfterDeparture)
            }
        }

        spec_rule(departure, arrival) {
            if departure < arrival {
                Ok(())
            } else {
                Err(FlightWindowError::ArrivalNotAfterDeparture)
            }
        }

        proof_equiv(departure, arrival) {
            let _ = (departure, arrival);
        }

        /// Error returned when arrival is not strictly after departure.
        #[derive(Clone, Copy)]
        error FlightWindowError {
            /// Arrival timestamp is at or before departure timestamp.
            ArrivalNotAfterDeparture => "arrival instant must be strictly after departure",
        }
    }

    /// Total fare table guaranteeing a valid [`TicketPrice`] for every [`CabinClass`].
    pub type FareTable = TotalMap<CabinClass, TicketPrice>;

    /// Complete itinerary composed purely from verified domain types.
    #[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Itinerary {
        /// Operating carrier.
        pub carrier: AirlineCarrier,
        /// Flight designator.
        pub flight: FlightCode,
        /// Validated non-loop route.
        pub route: FlightRoute,
        /// Operating calendar date.
        pub operating_date: OperatingDate,
        /// Scheduled departure-to-arrival window.
        pub window: FlightWindow,
        /// Certified aircraft seat count.
        pub seats: SeatCount,
        /// Canonical uppercase passenger name record.
        pub pnr: BookingReference,
        /// Total fare table across all four cabin classes.
        pub fares: FareTable,
    }
}

/// Consumer module importing only domain types (zero rule types imported).
mod booking {
    use super::domain::{CabinClass, FareTable, Itinerary, TicketPrice};

    /// Read the economy fare directly with total, panic-free lookup.
    #[must_use]
    pub fn economy_fare(itinerary: &Itinerary) -> TicketPrice {
        *itinerary.fares.get(CabinClass::Economy)
    }

    /// Inspect total fare table completeness for all cabin classes.
    #[must_use]
    pub const fn has_all_cabins(fares: &FareTable) -> bool {
        fares.len() == 4
    }
}

use chrono::{NaiveDate, TimeZone as _, Utc};
use proptest::prelude::*;
use rust_decimal::Decimal;

use crate::domain::{
    AirlineCarrier, BookingReference, CabinClass, FareTable, FlightCode, FlightCodeError,
    FlightRoute, FlightRouteError, FlightWindow, FlightWindowError, IataAirportCode, IataError,
    Itinerary, OperatingDate, OperatingDateError, PnrError, ScheduleInstant, SeatCount,
    TicketPrice, TicketPriceError,
};

fn sample_itinerary() -> Itinerary {
    let origin = IataAirportCode::try_from("LHR").unwrap();
    let destination = IataAirportCode::try_from("JFK").unwrap();
    let route = FlightRoute::try_new(origin, destination).unwrap();
    let operating_date =
        OperatingDate::try_new(NaiveDate::from_ymd_opt(2026, 7, 15).unwrap()).unwrap();
    let dep =
        ScheduleInstant::try_new(Utc.with_ymd_and_hms(2026, 7, 15, 9, 30, 0).unwrap()).unwrap();
    let arr =
        ScheduleInstant::try_new(Utc.with_ymd_and_hms(2026, 7, 15, 17, 15, 0).unwrap()).unwrap();
    let window = FlightWindow::try_new(dep, arr).unwrap();

    let fares = FareTable::try_new([
        (
            CabinClass::Economy,
            TicketPrice::try_new(Decimal::new(54_900, 2)).unwrap(),
        ),
        (
            CabinClass::PremiumEconomy,
            TicketPrice::try_new(Decimal::new(119_900, 2)).unwrap(),
        ),
        (
            CabinClass::Business,
            TicketPrice::try_new(Decimal::new(349_900, 2)).unwrap(),
        ),
        (
            CabinClass::First,
            TicketPrice::try_new(Decimal::new(799_900, 2)).unwrap(),
        ),
    ])
    .unwrap();

    Itinerary {
        carrier: AirlineCarrier::Ba,
        flight: FlightCode::try_from("BA117").unwrap(),
        route,
        operating_date,
        window,
        seats: SeatCount::try_new(299).unwrap(),
        // Mixed-case input canonicalises to uppercase on construction.
        pnr: BookingReference::try_from("ab12CD").unwrap(),
        fares,
    }
}

#[test]
fn itinerary_composes_all_domain_families_and_total_fare_table() {
    let it = sample_itinerary();

    assert_eq!(it.carrier, AirlineCarrier::Ba);
    assert_eq!(it.pnr.as_inner(), "AB12CD");
    assert_eq!(it.route.origin().as_inner(), "LHR");
    assert_eq!(it.route.destination().as_inner(), "JFK");
    assert_eq!(it.flight.as_inner(), "BA117");
    assert_eq!(*it.seats.as_inner(), 299);
    assert!(booking::has_all_cabins(&it.fares));
    assert_eq!(
        *booking::economy_fare(&it).as_inner(),
        Decimal::new(54_900, 2)
    );
}

#[test]
fn airline_domain_types_reject_invalid_inputs_with_exact_flat_errors() {
    assert_eq!(
        IataAirportCode::try_from("LH"),
        Err(IataError::Length { actual: 2 }),
    );
    assert_eq!(
        IataAirportCode::try_from("LhR"),
        Err(IataError::NotUppercase { offset: 1 }),
    );

    // PNR: length check runs before character predicate on 7-char bad input.
    assert_eq!(
        BookingReference::try_from("AB-12CD"),
        Err(PnrError::Length { actual: 7 }),
    );
    assert_eq!(
        BookingReference::try_from("AB-2CD"),
        Err(PnrError::BadChar { offset: 2 }),
    );

    // Flight code: bounds (3..=7), uppercase head, uppercase alnum body.
    assert_eq!(FlightCode::try_from("AA1").unwrap().as_inner(), "AA1");
    assert_eq!(
        FlightCode::try_from("BA12345").unwrap().as_inner(),
        "BA12345"
    );
    assert_eq!(
        FlightCode::try_from("B"),
        Err(FlightCodeError::Length { actual: 1 }),
    );
    assert_eq!(
        FlightCode::try_from("BA123456"),
        Err(FlightCodeError::Length { actual: 8 }),
    );
    assert_eq!(
        FlightCode::try_from("ba117"),
        Err(FlightCodeError::BadFirstChar),
    );
    assert_eq!(
        FlightCode::try_from("BA-117"),
        Err(FlightCodeError::BadChar { offset: 2 }),
    );

    // Cross-field record invariants.
    let lhr = IataAirportCode::try_from("LHR").unwrap();
    assert_eq!(
        FlightRoute::try_new(lhr.clone(), lhr),
        Err(FlightRouteError::SameAirport),
    );

    let t = ScheduleInstant::try_new(Utc.with_ymd_and_hms(2026, 7, 15, 12, 0, 0).unwrap()).unwrap();
    assert_eq!(
        FlightWindow::try_new(t, t),
        Err(FlightWindowError::ArrivalNotAfterDeparture),
    );

    // Decimal and Date boundaries.
    let zero = Decimal::ZERO;
    assert_eq!(
        TicketPrice::try_new(zero),
        Err(TicketPriceError::OutOfRange { value: zero }),
    );
    let old_date = NaiveDate::from_ymd_opt(2024, 12, 31).unwrap();
    assert_eq!(
        OperatingDate::try_new(old_date),
        Err(OperatingDateError::OutOfHorizon { value: old_date }),
    );
}

#[test]
fn itinerary_round_trips_through_serde_and_rejects_broken_invariants() {
    let it = sample_itinerary();
    let json = serde_json::to_string(&it).unwrap();
    let back: Itinerary = serde_json::from_str(&json).unwrap();
    assert_eq!(back, it);

    // Same-airport route rejected on deserialization.
    let same_route = json.replace(r#""destination":"JFK""#, r#""destination":"LHR""#);
    drop(serde_json::from_str::<Itinerary>(&same_route).unwrap_err());

    // Unknown closed-set carrier rejected on deserialization.
    let bad_carrier = json.replace(r#""carrier":"BA""#, r#""carrier":"ZZ""#);
    drop(serde_json::from_str::<Itinerary>(&bad_carrier).unwrap_err());

    // Missing fare cabin key rejected by TotalMap deserializer.
    let missing_cabin = json.replace(r#","first":"7999.00""#, "");
    drop(serde_json::from_str::<Itinerary>(&missing_cabin).unwrap_err());
}

proptest! {
    #[test]
    fn airline_domain_generators_satisfy_every_cross_family_invariant(
        route in any::<FlightRoute>(),
        pnr in any::<BookingReference>(),
        flight in any::<FlightCode>(),
        seats in any::<SeatCount>(),
        window in any::<FlightWindow>(),
        fares in any::<FareTable>(),
    ) {
        prop_assert_ne!(route.origin(), route.destination());
        prop_assert_eq!(pnr.as_inner().len(), 6);
        prop_assert_eq!(pnr.as_inner(), &pnr.as_inner().to_ascii_uppercase());
        prop_assert!((3..=7).contains(&flight.as_inner().len()));
        prop_assert!((1..=853).contains(seats.as_inner()));
        prop_assert!(*window.departure().as_inner() < *window.arrival().as_inner());
        prop_assert_eq!(fares.len(), 4);
    }
}
