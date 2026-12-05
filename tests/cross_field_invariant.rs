//! Cross-field invariant pattern using numeric refinements.
//!
//! Each field stays orthogonal and reusable; the parent struct owns the
//! cross-field `end >= start` invariant and exposes a flat domain error.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    clippy::missing_errors_doc,
    missing_docs,
    reason = "integration test: unwrap keeps the focus on the API; pedagogical try_new omits doc"
)]

use vs::Refined;
use vs::primitive::{NumericError, Within};

/// Year in `2000..=2100`. Private inner `Refined<...>` forces construction
/// through `try_new`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Year(Refined<u16, Within<2000, 2100>>);

/// Flat domain error for `Year` — one variant for the single range-check rule.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum YearError {
    #[error("year {value} is not in 2000..=2100")]
    OutOfRange { value: u16 },
}

impl Year {
    pub fn try_new(raw: u16) -> Result<Self, YearError> {
        Refined::try_new(raw)
            .map(Self)
            .map_err(|err: NumericError| match err {
                NumericError::OutOfRange { value: _offending } => {
                    YearError::OutOfRange { value: raw }
                }
            })
    }

    #[must_use]
    pub const fn get(self) -> u16 {
        *self.0.as_inner()
    }
}

/// A closed date range. Each field is a refined `Year`; the parent enforces
/// the cross-field `end >= start` invariant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DateRange {
    start: Year,
    end: Year,
}

/// Flat domain error for `DateRange`.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum DateRangeError {
    #[error("invalid start year: {0}")]
    InvalidStart(#[source] YearError),
    #[error("invalid end year: {0}")]
    InvalidEnd(#[source] YearError),
    #[error("end year {end} is before start year {start}")]
    EndBeforeStart { start: u16, end: u16 },
}

impl DateRange {
    pub fn try_new(start: u16, end: u16) -> Result<Self, DateRangeError> {
        let start = Year::try_new(start).map_err(DateRangeError::InvalidStart)?;
        let end = Year::try_new(end).map_err(DateRangeError::InvalidEnd)?;

        if end < start {
            return Err(DateRangeError::EndBeforeStart {
                start: start.get(),
                end: end.get(),
            });
        }

        Ok(Self { start, end })
    }

    #[must_use]
    pub const fn start(self) -> Year {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> Year {
        self.end
    }
}

#[test]
fn date_range_admits_valid_ordered_endpoints() {
    let range = DateRange::try_new(2020, 2025).unwrap();
    assert_eq!(range.start().get(), 2020);
    assert_eq!(range.end().get(), 2025);
}

#[test]
fn date_range_admits_equal_endpoints_as_single_year_window() {
    let range = DateRange::try_new(2024, 2024).unwrap();
    assert_eq!(range.start().get(), 2024);
    assert_eq!(range.end().get(), 2024);
}

#[test]
fn date_range_rejects_end_before_start_with_cross_field_variant() {
    let err = DateRange::try_new(2025, 2020).unwrap_err();
    assert_eq!(
        err,
        DateRangeError::EndBeforeStart {
            start: 2025,
            end: 2020,
        },
    );
}

#[test]
fn date_range_rejects_invalid_start_with_wrapped_field_error() {
    let err = DateRange::try_new(1999, 2025).unwrap_err();
    assert_eq!(
        err,
        DateRangeError::InvalidStart(YearError::OutOfRange { value: 1999 }),
    );
}

#[test]
fn date_range_rejects_invalid_end_with_wrapped_field_error() {
    let err = DateRange::try_new(2025, 2200).unwrap_err();
    assert_eq!(
        err,
        DateRangeError::InvalidEnd(YearError::OutOfRange { value: 2200 }),
    );
}
