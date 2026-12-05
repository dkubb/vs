//! Cross-field invariants via the Layer 3 `record!` macro (`VS-API-03`,
//! `VS-VERUS-03`, `ARC-L3-02`).
//!
//! Covers pure single-source `rule(...)`, split `exec_rule`/`spec_rule`/
//! `proof_equiv`, nested `refinement!` field types, all Rust visibilities
//! (`pub`, `pub(crate)`, `pub(in ...)`, private), `from_refined`/`as_inner`/
//! `into_inner`/`into_parts`/getters, `verified(Clone, Eq, Ord)`, and arities
//! 2 through 8.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the public record! API"
)]

use core::cmp::Ordering;
use core::error::Error;

use vs::primitive::Within;
use vs::{
    Filter, Model, Refined, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd, record, refinement,
};

refinement! {
    /// Calendar year in `2000..=2100`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub Year: u16, Within<2000, 2100>;
    const try_new;
    verified(Clone, Eq, Ord);
}

record! {
    /// Closed year window enforcing `start <= end` over nested `refinement!` fields.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

    verified(Clone, Eq, Ord)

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

mod scoped_vis {
    use vs::record;

    record! {
        /// Restricted `pub(super)` record exercising pure `rule(...)`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(super) struct ScopedBounds {
            /// Lower bound.
            lo: i32,
            /// Upper bound.
            hi: i32,
        }

        rule(lo, hi) {
            if *lo <= *hi {
                Ok(())
            } else {
                Err(ScopedBoundsError::Inverted)
            }
        }

        /// Error returned by [`ScopedBounds::try_new`].
        #[derive(Clone, Copy)]
        error ScopedBoundsError {
            /// Endpoints are inverted.
            Inverted => "lo must be <= hi",
        }
    }
}

record! {
    /// Private 8-field record exercising maximum supported arity.
    #[derive(Debug, PartialEq, Eq)]
    struct MonotoneOctet {
        f0: u8,
        f1: u8,
        f2: u8,
        f3: u8,
        f4: u8,
        f5: u8,
        f6: u8,
        f7: u8,
    }

    rule(f0, f1, f2, f3, f4, f5, f6, f7) {
        if *f0 <= *f1
            && *f1 <= *f2
            && *f2 <= *f3
            && *f3 <= *f4
            && *f4 <= *f5
            && *f5 <= *f6
            && *f6 <= *f7
        {
            Ok(())
        } else {
            Err(MonotoneOctetError::NotMonotone)
        }
    }

    error MonotoneOctetError {
        NotMonotone => "octet must be non-decreasing",
    }
}

const fn assert_model_stable<T: Model + StableModel>() {}

#[test]
fn year_window_composes_refined_fields_and_carrier_bridges() {
    assert_model_stable::<YearWindow>();

    let y2020 = Year::try_new(2020).unwrap();
    let y2025 = Year::try_new(2025).unwrap();
    let y2030 = Year::try_new(2030).unwrap();

    let w1 = YearWindow::try_new(y2020, y2025).unwrap();
    let w2 = YearWindow::try_new(y2020, y2030).unwrap();

    assert_eq!(*w1.start(), y2020);
    assert_eq!(*w1.end(), y2025);
    assert_eq!(*w1.as_inner(), (y2020, y2025));
    assert_eq!(w1.verified_clone(), w1);
    assert!(w1.verified_eq(&w1));
    assert!(!w1.verified_eq(&w2));
    assert_eq!(w1.verified_cmp(&w2), Ordering::Less);
    assert_eq!(w1.into_parts(), (y2020, y2025));

    let refined =
        Refined::<(Year, Year), Filter<YearWindowError>>::try_new((y2020, y2025)).unwrap();
    let rebuilt = YearWindow::from_refined(refined);
    assert_eq!(rebuilt.into_inner(), (y2020, y2025));

    let err = YearWindow::try_new(y2025, y2020).unwrap_err();
    let _: &dyn Error = &err;
    assert_eq!(
        err,
        YearWindowError::EndBeforeStart {
            start: 2025,
            end: 2020,
        },
    );
    assert_eq!(err.to_string(), "end year 2020 precedes start year 2025");
}

#[test]
fn scoped_and_max_arity_records_enforce_invariants() {
    let bounds = scoped_vis::ScopedBounds::try_new(-5, 10).unwrap();
    assert_eq!((*bounds.lo(), *bounds.hi()), (-5, 10));
    assert_eq!(*bounds.as_inner(), (-5, 10));
    assert_eq!(bounds.into_inner(), (-5, 10));
    let refined_bounds =
        Refined::<(i32, i32), Filter<scoped_vis::ScopedBoundsError>>::try_new((-2, 4)).unwrap();
    assert_eq!(
        scoped_vis::ScopedBounds::from_refined(refined_bounds).into_parts(),
        (-2, 4),
    );
    assert_eq!(
        scoped_vis::ScopedBounds::try_new(10, -5),
        Err(scoped_vis::ScopedBoundsError::Inverted),
    );

    let ok = MonotoneOctet::try_new(0, 1, 1, 2, 3, 5, 8, 13).unwrap();
    assert_eq!((*ok.f0(), *ok.f7()), (0, 13));
    assert_eq!(*ok.as_inner(), (0, 1, 1, 2, 3, 5, 8, 13));
    assert_eq!(ok.into_parts(), (0, 1, 1, 2, 3, 5, 8, 13));
    let refined_octet =
        Refined::<(u8, u8, u8, u8, u8, u8, u8, u8), Filter<MonotoneOctetError>>::try_new((
            0, 1, 2, 3, 4, 5, 6, 7,
        ))
        .unwrap();
    assert_eq!(
        MonotoneOctet::from_refined(refined_octet).into_inner(),
        (0, 1, 2, 3, 4, 5, 6, 7),
    );
    assert_eq!(
        MonotoneOctet::try_new(0, 1, 2, 1, 3, 5, 8, 13),
        Err(MonotoneOctetError::NotMonotone),
    );
}

#[cfg(feature = "serde")]
#[test]
fn record_visit_seq_rejects_trailing_elements_on_lenient_seq_access() {
    serde_test::assert_de_tokens_error::<YearWindow>(
        &[
            serde_test::Token::Seq { len: Some(3) },
            serde_test::Token::U16(2020),
            serde_test::Token::U16(2025),
            serde_test::Token::U16(2030),
        ],
        "invalid length 3, expected struct YearWindow",
    );

    serde_test::assert_de_tokens_error::<MonotoneOctet>(
        &[
            serde_test::Token::Seq { len: Some(9) },
            serde_test::Token::U8(0),
            serde_test::Token::U8(1),
            serde_test::Token::U8(1),
            serde_test::Token::U8(2),
            serde_test::Token::U8(3),
            serde_test::Token::U8(5),
            serde_test::Token::U8(8),
            serde_test::Token::U8(13),
            serde_test::Token::U8(21),
        ],
        "invalid length 9, expected struct MonotoneOctet",
    );
}
