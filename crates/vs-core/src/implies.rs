//! Layer 1 sealed [`Implies`] edges, compile-time edge gates, and
//! single-sided conjunction projection/weakening (`ARC-L1-05`, `VS-API-02`,
//! `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Provides zero-check, proof-preserving upcasts via [`Refined::weaken`] for
//! library-proved rule implications, paired with sealed compile-time [`Gate`]
//! assertions so invalid bounds, inverted ranges, and carrier-width mismatches
//! fail at monomorphisation (`E0080`) in ordinary Rust builds while Verus
//! verifies `edge_valid`, target `rule_wf`, admissibility containment, and
//! carried fixed-point preservation.
//!
//! # Library-Supplied Sealed Edges
//!
//! - **Numeric range narrowings (`T: Numeric`)**: `Within -> Within`,
//!   `Within -> AtLeast`, `Within -> AtMost`, `Within -> GreaterThan`,
//!   `Within -> LessThan`, `AtLeast -> AtLeast`, `AtMost -> AtMost`,
//!   `GreaterThan -> GreaterThan`, `LessThan -> LessThan`.
//! - **Cross-shape numeric narrowings (`T: Numeric`)**:
//!   `GreaterThan<A> -> AtLeast<B>` (including `Positive -> AtLeast<1>`),
//!   `LessThan<A> -> AtMost<B>` (including `Negative -> AtMost<-1>`),
//!   `AtLeast<A> -> GreaterThan<B>` (including `AtLeast<1> -> Positive`),
//!   `AtMost<A> -> LessThan<B>` (including `AtMost<-1> -> Negative`). Every
//!   numeric edge gate enforces BOTH target carrier-width bounds and
//!   overflow-safe bound comparison (`checked_sub(1)` / `checked_add(1)`).
//! - **Numeric exclusion and singleton narrowings**:
//!   `GreaterThan`/`LessThan`/`AtLeast`/`AtMost`/`Within`/`EqualTo` to
//!   `Not<EqualTo<N>>` (including `Positive -> NonZero`, `Negative -> NonZero`),
//!   and `EqualTo<A>` to `Within`/`AtLeast`/`AtMost`/`GreaterThan`/`LessThan`.
//! - **String length & non-empty edges (`S: StrCarrier`)**:
//!   `LenChars -> LenChars`, `LenBytes -> LenBytes`,
//!   `LenChars<A, B> -> NonEmpty` (`A >= 1`), `LenBytes<A, B> -> NonEmpty`
//!   (`A >= 1`).
//! - **Transformer congruence**: `Trim<R> -> Trim<W>`,
//!   `AsciiLowercase<R> -> AsciiLowercase<W>`,
//!   `AsciiUppercase<R> -> AsciiUppercase<W>`.
//! - **Collection & map edges**: `LenItems -> LenItems`,
//!   `AllItems<R> -> AllItems<W>` (pure or canonicalising),
//!   `LenEntries -> LenEntries`, `AllKeys<R> -> AllKeys<W>`,
//!   `AllValues<R> -> AllValues<W>` (pure or canonicalising).
//! - **Duration edges**: `DurationInRange -> DurationInRange`,
//!   `DurationInRange -> DurationAtLeast`, `DurationInRange -> DurationAtMost`,
//!   `DurationAtLeast -> DurationAtLeast`, `DurationAtMost -> DurationAtMost`.
//! - **Conjunction congruence & single-sided operations**:
//!   pure `And<A, B> -> And<A2, B2>` and `AndLift -> AndLift` congruence, plus
//!   unconditional `project_left` / `project_right` and single-sided
//!   `weaken_left` / `weaken_right` on `Refined<T, And<A, B>>` and
//!   `Refined<T, AndLift<A, LA, B, LB, E>>`.
//!
//! # Sealing and Compile-Time Gate Checks
//!
//! External crates cannot forge custom [`Implies`] edges because the supertrait
//! is sealed inside `vs-core` (custom user rules use [`Refined::try_weaken`]):
//!
//! ```compile_fail
//! use vs_core::{Check, Filter, Implies, Model};
//!
//! #[derive(Debug, PartialEq, Eq)]
//! struct ErrTag;
//! impl Model for ErrTag { type M = Self; }
//!
//! struct Even;
//! impl Check<i32> for Even {
//!     type Error = ErrTag;
//!     fn check(v: &i32) -> Result<(), ErrTag> {
//!         if *v % 2 == 0 { Ok(()) } else { Err(ErrTag) }
//!     }
//! }
//!
//! struct MultipleOfFour;
//! impl Check<i32> for MultipleOfFour {
//!     type Error = ErrTag;
//!     fn check(v: &i32) -> Result<(), ErrTag> {
//!         if *v % 4 == 0 { Ok(()) } else { Err(ErrTag) }
//!     }
//! }
//!
//! impl Implies<i32, Filter<Even>> for Filter<MultipleOfFour> {
//!     type EdgeGate = vs_core::trusted_std::AlwaysValidGate;
//! }
//! ```
//!
//! Whole-pipeline idempotence (`ARC-L1-05`): `And<Trim<NonEmpty>, LenChars<3, 3>>`
//! compiles and verifies, while reversing the operands fails to compile:
//!
//! ```
//! use vs_core::primitive::{LenChars, NonEmpty};
//! use vs_core::{And, Refined, Trim};
//!
//! let ok: Refined<String, And<Trim<NonEmpty>, LenChars<3, 3>>> =
//!     Refined::try_new("  abc  ".to_string()).unwrap();
//! assert_eq!(ok.as_inner(), "abc");
//! let left: Refined<String, Trim<NonEmpty>> = ok.project_left();
//! assert_eq!(left.as_inner(), "abc");
//! ```
//!
//! ```compile_fail
//! use vs_core::primitive::{LenChars, NonEmpty};
//! use vs_core::{And, Refined, Trim};
//!
//! let _ = Refined::<String, And<LenChars<3, 3>, Trim<NonEmpty>>>::try_new("  abc  ".to_string());
//! ```
//!
//! ## Compile-Time Edge Rejections (`E0080`) with Positive Controls
//!
//! Valid numeric, cross-shape, carrier-width, string, collection, map, and
//! conjunction edges compile and preserve values:
//!
//! ```
//! use std::collections::BTreeMap;
//! use vs_core::primitive::{
//!     AtLeast, AtMost, EachChar, GreaterThan, IdentChar, LenBytes, LenChars, LenEntries,
//!     LenItems, LessThan, NonEmpty, NonZero, Positive, Within,
//! };
//! use vs_core::{And, Refined};
//!
//! let w: Refined<u8, Within<10, 20>> = Refined::try_new(15_u8).unwrap();
//! let w_wide: Refined<u8, Within<0, 255>> = w.weaken();
//! assert_eq!(*w_wide.as_inner(), 15_u8);
//!
//! let pos: Refined<i32, Positive> = Refined::try_new(1).unwrap();
//! let at_least_one: Refined<i32, AtLeast<1>> = pos.weaken();
//! assert_eq!(*at_least_one.as_inner(), 1);
//! let nz: Refined<i32, NonZero> = Refined::<i32, Positive>::try_new(7).unwrap().weaken();
//! assert_eq!(*nz.as_inner(), 7);
//!
//! let gt_u8: Refined<u8, GreaterThan<254>> = Refined::try_new(255_u8).unwrap();
//! let ge_u8: Refined<u8, AtLeast<255>> = gt_u8.weaken();
//! assert_eq!(*ge_u8.as_inner(), 255_u8);
//!
//! let lt: Refined<i32, LessThan<0>> = Refined::try_new(-1).unwrap();
//! let le: Refined<i32, AtMost<-1>> = lt.weaken();
//! assert_eq!(*le.as_inner(), -1);
//!
//! let s_chars: Refined<String, LenChars<1, 5>> = Refined::try_new("ok".to_string()).unwrap();
//! let s_ne: Refined<String, NonEmpty> = s_chars.weaken();
//! assert_eq!(s_ne.as_inner(), "ok");
//!
//! let s_bytes: Refined<&str, LenBytes<1, 8>> = Refined::try_new("é").unwrap();
//! let s_ne2: Refined<&str, NonEmpty> = s_bytes.weaken();
//! assert_eq!(*s_ne2.as_inner(), "é");
//!
//! let v: Refined<Vec<i32>, LenItems<2, 4>> = Refined::try_new(vec![1, 2]).unwrap();
//! let v_wide: Refined<Vec<i32>, LenItems<1, 8>> = v.weaken();
//! assert_eq!(v_wide.as_inner(), &[1, 2]);
//!
//! let mut m = BTreeMap::new();
//! m.insert(1_i32, "a");
//! let rm: Refined<BTreeMap<i32, &str>, LenEntries<1, 2>> = Refined::try_new(m).unwrap();
//! let rm_wide: Refined<BTreeMap<i32, &str>, LenEntries<0, 4>> = rm.weaken();
//! assert_eq!(rm_wide.as_inner().len(), 1);
//!
//! let ident: Refined<String, And<LenChars<3, 8>, EachChar<IdentChar>>> =
//!     Refined::try_new("abc_1".to_string()).unwrap();
//! let wider_ident: Refined<String, And<LenChars<1, 16>, EachChar<IdentChar>>> =
//!     ident.weaken_left();
//! assert_eq!(wider_ident.as_inner(), "abc_1");
//! ```
//!
//! Narrowing `Within<0, 100>` into `Within<10, 50>` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{Refined, Within};
//!
//! let wide: Refined<i32, Within<0, 100>> = Refined::try_new(42).unwrap();
//! let _bad: Refined<i32, Within<10, 50>> = wide.weaken();
//! ```
//!
//! Widening `Within<10, 20>` on `u8` to `Within<0, 300>` exceeds `u8::MAX` and
//! fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{Refined, Within};
//!
//! let tight: Refined<u8, Within<10, 20>> = Refined::try_new(15_u8).unwrap();
//! let _bad: Refined<u8, Within<0, 300>> = tight.weaken();
//! ```
//!
//! Off-by-one cross-shape `GreaterThan<0>` -> `AtLeast<2>` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{AtLeast, GreaterThan, Refined};
//!
//! let pos: Refined<i32, GreaterThan<0>> = Refined::try_new(5).unwrap();
//! let _bad: Refined<i32, AtLeast<2>> = pos.weaken();
//! ```
//!
//! Cross-shape `GreaterThan<10>` -> `AtLeast<-1>` on `u8` violates `u8`'s
//! carrier width and fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{AtLeast, GreaterThan, Refined};
//!
//! let gt: Refined<u8, GreaterThan<10>> = Refined::try_new(20_u8).unwrap();
//! let _bad: Refined<u8, AtLeast<-1>> = gt.weaken();
//! ```
//!
//! Off-by-one cross-shape `LessThan<0>` -> `AtMost<-2>` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{AtMost, LessThan, Refined};
//!
//! let neg: Refined<i32, LessThan<0>> = Refined::try_new(-5).unwrap();
//! let _bad: Refined<i32, AtMost<-2>> = neg.weaken();
//! ```
//!
//! Cross-shape `LessThan<10>` -> `AtMost<256>` on `u8` violates `u8`'s carrier
//! width and fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{AtMost, LessThan, Refined};
//!
//! let lt: Refined<u8, LessThan<10>> = Refined::try_new(5_u8).unwrap();
//! let _bad: Refined<u8, AtMost<256>> = lt.weaken();
//! ```
//!
//! Strictness violation `AtLeast<10>` -> `GreaterThan<10>` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{AtLeast, GreaterThan, Refined};
//!
//! let ge: Refined<i32, AtLeast<10>> = Refined::try_new(10).unwrap();
//! let _bad: Refined<i32, GreaterThan<10>> = ge.weaken();
//! ```
//!
//! Carrier-width violation `AtMost<255>` -> `LessThan<256>` on `u8` fails with
//! `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{AtMost, LessThan, Refined};
//!
//! let le: Refined<u8, AtMost<255>> = Refined::try_new(255_u8).unwrap();
//! let _bad: Refined<u8, LessThan<256>> = le.weaken();
//! ```
//!
//! Exclusion violation `GreaterThan<-1>` -> `NonZero` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{GreaterThan, NonZero, Refined};
//!
//! let ge0: Refined<i32, GreaterThan<-1>> = Refined::try_new(0).unwrap();
//! let _bad: Refined<i32, NonZero> = ge0.weaken();
//! ```
//!
//! `LenChars<0, 5>` -> `NonEmpty` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::Refined;
//! use vs_core::primitive::{LenChars, NonEmpty};
//!
//! let maybe_empty: Refined<String, LenChars<0, 5>> = Refined::try_new(String::new()).unwrap();
//! let _bad: Refined<String, NonEmpty> = maybe_empty.weaken();
//! ```
//!
//! `LenBytes<0, 5>` -> `NonEmpty` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::Refined;
//! use vs_core::primitive::{LenBytes, NonEmpty};
//!
//! let maybe_empty: Refined<&str, LenBytes<0, 5>> = Refined::try_new("").unwrap();
//! let _bad: Refined<&str, NonEmpty> = maybe_empty.weaken();
//! ```
//!
//! Invalid `LenItems` narrowing fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{LenItems, Refined};
//!
//! let v: Refined<Vec<i32>, LenItems<1, 5>> = Refined::try_new(vec![1]).unwrap();
//! let _bad: Refined<Vec<i32>, LenItems<2, 5>> = v.weaken();
//! ```
//!
//! Invalid `LenEntries` narrowing fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use std::collections::BTreeMap;
//! use vs_core::{LenEntries, Refined};
//!
//! let m: Refined<BTreeMap<i32, i32>, LenEntries<0, 5>> = Refined::try_new(BTreeMap::new()).unwrap();
//! let _bad: Refined<BTreeMap<i32, i32>, LenEntries<1, 5>> = m.weaken();
//! ```
//!
//! Invalid `And` congruence fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::{And, AtLeast, Refined, Within};
//!
//! let r: Refined<i32, And<Within<10, 20>, AtLeast<15>>> = Refined::try_new(18).unwrap();
//! let _bad: Refined<i32, And<Within<12, 60>, AtLeast<10>>> = r.weaken();
//! ```
//!
//! Invalid single-sided `weaken_left` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::primitive::{EachChar, IdentChar, LenChars};
//! use vs_core::{And, Refined};
//!
//! let ident: Refined<String, And<LenChars<3, 8>, EachChar<IdentChar>>> =
//!     Refined::try_new("abc".to_string()).unwrap();
//! let _bad: Refined<String, And<LenChars<4, 8>, EachChar<IdentChar>>> = ident.weaken_left();
//! ```
//!
//! Invalid single-sided `weaken_right` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use vs_core::primitive::{LenChars, NonEmpty};
//! use vs_core::{And, Refined, Trim};
//!
//! let r: Refined<String, And<Trim<NonEmpty>, LenChars<2, 8>>> =
//!     Refined::try_new("  ab  ".to_string()).unwrap();
//! let _bad: Refined<String, And<Trim<NonEmpty>, LenChars<3, 8>>> = r.weaken_right();
//! ```

use crate::composition::{And, AndLift, ErrorLift, MapErr, PipelineCompatible};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{Implies, PureFilter, VerifiedErrorMapper};
use crate::kernel::sealed::EdgeSealed;
use crate::kernel::traits::{Model, SpecRule, StableModel};
use crate::primitive::collection::{AllItems, LenItems};
use crate::primitive::duration::{
    DURATION_MAX_NANOS, DurationAtLeast, DurationAtMost, DurationInRange,
};
use crate::primitive::map::{AllKeys, AllValues, LenEntries, VerifiedBTreeKey};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Not, Numeric, Within,
};
use crate::primitive::string::{LenBytes, LenChars, NonEmpty, StrCarrier};
use crate::transform::{
    AsciiLowercase, AsciiUppercase, PreservesAsciiLowercase, PreservesAsciiUppercase,
    PreservesTrimmed, Trim,
};
#[cfg(verus_only)]
use crate::transform::{
    lemma_ascii_lowercase_idempotent, lemma_ascii_uppercase_idempotent, lemma_trimmed_idempotent,
};
use crate::trusted_std::{AlwaysValidGate, Gate, RuleMarker, force_gate, sealed::GateSealed};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::time::Duration;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::encode_utf8;

verus! {

// ─── Sealed compile-time edge gates ─────────────────────────────────────────
/// Sealed compile-time gate combining two [`Gate`] assertions (`ARC-L1-05`).
#[verifier::reject_recursive_types(G1)]
#[verifier::reject_recursive_types(G2)]
pub struct PairGate<G1, G2>(RuleMarker<(G1, G2)>);

impl<G1: Gate, G2: Gate> GateSealed for PairGate<G1, G2> {

}

impl<G1: Gate, G2: Gate> Gate for PairGate<G1, G2> {
    #[verifier::external_body]
    const VALID: () = {
        let ((), ()) = (G1::VALID, G2::VALID);
    };

    open spec fn gate_wf() -> bool {
        G1::gate_wf() && G2::gate_wf()
    }
}

/// Sealed compile-time gate for `Within<A, B> -> Within<C, D>` over `T: Numeric`.
#[verifier::reject_recursive_types(T)]
pub struct NumericWithinToWithinGate<T, const A: i128, const B: i128, const C: i128, const D: i128>(
    RuleMarker<T>,
);

impl<
    T: Numeric,
    const A: i128,
    const B: i128,
    const C: i128,
    const D: i128,
> GateSealed for NumericWithinToWithinGate<T, A, B, C, D> {

}

impl<
    T: Numeric,
    const A: i128,
    const B: i128,
    const C: i128,
    const D: i128,
> Gate for NumericWithinToWithinGate<T, A, B, C, D> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A && B <= D,
            "Within -> Within: target range must contain source range",
        );
        assert!(C <= D, "Within -> Within: target range must be non-empty");
        assert!(
            C >= T::NATIVE_MIN && D <= T::NATIVE_MAX,
            "Within -> Within: target bounds must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        C <= A && B <= D && C <= D && T::spec_native_min() <= C as int && D as int
            <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for lower-bound widening `-> AtLeast<C>` over `T: Numeric`.
#[verifier::reject_recursive_types(T)]
pub struct NumericLowerToAtLeastGate<T, const A: i128, const C: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const C: i128> GateSealed for NumericLowerToAtLeastGate<T, A, C> {

}

impl<T: Numeric, const A: i128, const C: i128> Gate for NumericLowerToAtLeastGate<T, A, C> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A,
            "numeric -> AtLeast: target lower bound must be <= source lower bound",
        );
        assert!(
            C >= T::NATIVE_MIN && C <= T::NATIVE_MAX,
            "numeric -> AtLeast: target bound must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        C <= A && T::spec_native_min() <= C as int && C as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for upper-bound widening `-> AtMost<D>` over `T: Numeric`.
#[verifier::reject_recursive_types(T)]
pub struct NumericUpperToAtMostGate<T, const B: i128, const D: i128>(RuleMarker<T>);

impl<T: Numeric, const B: i128, const D: i128> GateSealed for NumericUpperToAtMostGate<T, B, D> {

}

impl<T: Numeric, const B: i128, const D: i128> Gate for NumericUpperToAtMostGate<T, B, D> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            B <= D,
            "numeric -> AtMost: target upper bound must be >= source upper bound",
        );
        assert!(
            D >= T::NATIVE_MIN && D <= T::NATIVE_MAX,
            "numeric -> AtMost: target bound must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        B <= D && T::spec_native_min() <= D as int && D as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `GreaterThan<A> -> GreaterThan<C>` over `T: Numeric`.
#[verifier::reject_recursive_types(T)]
pub struct NumericGreaterToGreaterGate<T, const A: i128, const C: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const C: i128> GateSealed for NumericGreaterToGreaterGate<T, A, C> {

}

impl<T: Numeric, const A: i128, const C: i128> Gate for NumericGreaterToGreaterGate<T, A, C> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A,
            "GreaterThan -> GreaterThan: target bound must be <= source bound",
        );
        assert!(
            C >= T::NATIVE_MIN && C < T::NATIVE_MAX,
            "GreaterThan -> GreaterThan: target bound must leave an admissible carrier value",
        );
    };

    open spec fn gate_wf() -> bool {
        C <= A && T::spec_native_min() <= C as int && (C as int) < T::spec_native_max()
    }
}

/// Sealed compile-time gate for `LessThan<B> -> LessThan<D>` over `T: Numeric`.
#[verifier::reject_recursive_types(T)]
pub struct NumericLessToLessGate<T, const B: i128, const D: i128>(RuleMarker<T>);

impl<T: Numeric, const B: i128, const D: i128> GateSealed for NumericLessToLessGate<T, B, D> {

}

impl<T: Numeric, const B: i128, const D: i128> Gate for NumericLessToLessGate<T, B, D> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            B <= D,
            "LessThan -> LessThan: target bound must be >= source bound",
        );
        assert!(
            D > T::NATIVE_MIN && D <= T::NATIVE_MAX,
            "LessThan -> LessThan: target bound must leave an admissible carrier value",
        );
    };

    open spec fn gate_wf() -> bool {
        B <= D && T::spec_native_min() < D as int && D as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for cross-shape `GreaterThan<A> -> AtLeast<B>`
/// over `T: Numeric`, enforcing target carrier width and overflow-safe
/// `B <= A + 1` via `match B.checked_sub(1)` (`ARC-L1-05`).
#[verifier::reject_recursive_types(T)]
pub struct NumericGreaterToAtLeastGate<T, const A: i128, const B: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const B: i128> GateSealed for NumericGreaterToAtLeastGate<T, A, B> {

}

impl<T: Numeric, const A: i128, const B: i128> Gate for NumericGreaterToAtLeastGate<T, A, B> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            match B.checked_sub(1) {
                None => true,
                Some(pred) => pred <= A,
            },
            "GreaterThan -> AtLeast: target lower bound must be <= source bound + 1",
        );
        assert!(
            B >= T::NATIVE_MIN && B <= T::NATIVE_MAX,
            "GreaterThan -> AtLeast: target bound must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        (B as int) <= (A as int) + 1 && T::spec_native_min() <= B as int && B as int
            <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for cross-shape `LessThan<A> -> AtMost<B>`
/// over `T: Numeric`, enforcing target carrier width and overflow-safe
/// `A - 1 <= B` via `match B.checked_add(1)` (`ARC-L1-05`).
#[verifier::reject_recursive_types(T)]
pub struct NumericLessToAtMostGate<T, const A: i128, const B: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const B: i128> GateSealed for NumericLessToAtMostGate<T, A, B> {

}

impl<T: Numeric, const A: i128, const B: i128> Gate for NumericLessToAtMostGate<T, A, B> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            match B.checked_add(1) {
                None => true,
                Some(succ) => A <= succ,
            },
            "LessThan -> AtMost: target upper bound must be >= source bound - 1",
        );
        assert!(
            B >= T::NATIVE_MIN && B <= T::NATIVE_MAX,
            "LessThan -> AtMost: target bound must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        (A as int) - 1 <= (B as int) && T::spec_native_min() <= B as int && B as int
            <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for cross-shape inclusive lower bound `>= A` to
/// strict `GreaterThan<B>` (`B < A`, `ARC-L1-05`).
#[verifier::reject_recursive_types(T)]
pub struct NumericAtLeastToGreaterGate<T, const A: i128, const B: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const B: i128> GateSealed for NumericAtLeastToGreaterGate<T, A, B> {

}

impl<T: Numeric, const A: i128, const B: i128> Gate for NumericAtLeastToGreaterGate<T, A, B> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            B < A,
            "numeric -> GreaterThan: target strict bound must be < source inclusive bound",
        );
        assert!(
            B >= T::NATIVE_MIN && B < T::NATIVE_MAX,
            "numeric -> GreaterThan: target bound must leave an admissible carrier value",
        );
    };

    open spec fn gate_wf() -> bool {
        B < A && T::spec_native_min() <= B as int && (B as int) < T::spec_native_max()
    }
}

/// Sealed compile-time gate for cross-shape inclusive upper bound `<= A` to
/// strict `LessThan<B>` (`A < B`, `ARC-L1-05`).
#[verifier::reject_recursive_types(T)]
pub struct NumericAtMostToLessGate<T, const A: i128, const B: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const B: i128> GateSealed for NumericAtMostToLessGate<T, A, B> {

}

impl<T: Numeric, const A: i128, const B: i128> Gate for NumericAtMostToLessGate<T, A, B> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            A < B,
            "numeric -> LessThan: target strict bound must be > source inclusive bound",
        );
        assert!(
            B > T::NATIVE_MIN && B <= T::NATIVE_MAX,
            "numeric -> LessThan: target bound must leave an admissible carrier value",
        );
    };

    open spec fn gate_wf() -> bool {
        A < B && T::spec_native_min() < B as int && B as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `GreaterThan<A> -> Not<EqualTo<N>>` (`N <= A`,
/// covering `Positive -> NonZero`).
#[verifier::reject_recursive_types(T)]
pub struct NumericGreaterToNotEqualGate<T, const A: i128, const N: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const N: i128> GateSealed for NumericGreaterToNotEqualGate<
    T,
    A,
    N,
> {

}

impl<T: Numeric, const A: i128, const N: i128> Gate for NumericGreaterToNotEqualGate<T, A, N> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            N <= A,
            "GreaterThan -> NotEqualTo: excluded value must be <= source strict lower bound",
        );
        assert!(
            N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
            "GreaterThan -> NotEqualTo: excluded value must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        N <= A && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `LessThan<B> -> Not<EqualTo<N>>` (`B <= N`,
/// covering `Negative -> NonZero`).
#[verifier::reject_recursive_types(T)]
pub struct NumericLessToNotEqualGate<T, const B: i128, const N: i128>(RuleMarker<T>);

impl<T: Numeric, const B: i128, const N: i128> GateSealed for NumericLessToNotEqualGate<T, B, N> {

}

impl<T: Numeric, const B: i128, const N: i128> Gate for NumericLessToNotEqualGate<T, B, N> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            B <= N,
            "LessThan -> NotEqualTo: excluded value must be >= source strict upper bound",
        );
        assert!(
            N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
            "LessThan -> NotEqualTo: excluded value must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        B <= N && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `AtLeast<A> -> Not<EqualTo<N>>` (`N < A`).
#[verifier::reject_recursive_types(T)]
pub struct NumericAtLeastToNotEqualGate<T, const A: i128, const N: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const N: i128> GateSealed for NumericAtLeastToNotEqualGate<
    T,
    A,
    N,
> {

}

impl<T: Numeric, const A: i128, const N: i128> Gate for NumericAtLeastToNotEqualGate<T, A, N> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            N < A,
            "AtLeast -> NotEqualTo: excluded value must be < source lower bound",
        );
        assert!(
            N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
            "AtLeast -> NotEqualTo: excluded value must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        N < A && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `AtMost<B> -> Not<EqualTo<N>>` (`B < N`).
#[verifier::reject_recursive_types(T)]
pub struct NumericAtMostToNotEqualGate<T, const B: i128, const N: i128>(RuleMarker<T>);

impl<T: Numeric, const B: i128, const N: i128> GateSealed for NumericAtMostToNotEqualGate<T, B, N> {

}

impl<T: Numeric, const B: i128, const N: i128> Gate for NumericAtMostToNotEqualGate<T, B, N> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            B < N,
            "AtMost -> NotEqualTo: excluded value must be > source upper bound",
        );
        assert!(
            N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
            "AtMost -> NotEqualTo: excluded value must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        B < N && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `Within<A, B> -> Not<EqualTo<N>>`
/// (`N < A || B < N`).
#[verifier::reject_recursive_types(T)]
pub struct NumericWithinToNotEqualGate<T, const A: i128, const B: i128, const N: i128>(
    RuleMarker<T>,
);

impl<
    T: Numeric,
    const A: i128,
    const B: i128,
    const N: i128,
> GateSealed for NumericWithinToNotEqualGate<T, A, B, N> {

}

impl<T: Numeric, const A: i128, const B: i128, const N: i128> Gate for NumericWithinToNotEqualGate<
    T,
    A,
    B,
    N,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            N < A || B < N,
            "Within -> NotEqualTo: excluded value must lie outside the source range",
        );
        assert!(
            N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
            "Within -> NotEqualTo: excluded value must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        (N < A || B < N) && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `EqualTo<A> -> Within<C, D>` (`C <= A <= D`).
#[verifier::reject_recursive_types(T)]
pub struct NumericEqualToWithinGate<T, const A: i128, const C: i128, const D: i128>(RuleMarker<T>);

impl<
    T: Numeric,
    const A: i128,
    const C: i128,
    const D: i128,
> GateSealed for NumericEqualToWithinGate<T, A, C, D> {

}

impl<T: Numeric, const A: i128, const C: i128, const D: i128> Gate for NumericEqualToWithinGate<
    T,
    A,
    C,
    D,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A && A <= D,
            "EqualTo -> Within: singleton value must lie within target range",
        );
        assert!(C <= D, "EqualTo -> Within: target range must be non-empty");
        assert!(
            C >= T::NATIVE_MIN && D <= T::NATIVE_MAX,
            "EqualTo -> Within: target bounds must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        C <= A && A <= D && C <= D && T::spec_native_min() <= C as int && D as int
            <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for `EqualTo<A> -> Not<EqualTo<N>>` (`A != N`).
#[verifier::reject_recursive_types(T)]
pub struct NumericEqualToNotEqualGate<T, const A: i128, const N: i128>(RuleMarker<T>);

impl<T: Numeric, const A: i128, const N: i128> GateSealed for NumericEqualToNotEqualGate<T, A, N> {

}

impl<T: Numeric, const A: i128, const N: i128> Gate for NumericEqualToNotEqualGate<T, A, N> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(A != N, "EqualTo -> NotEqualTo: target value must differ from singleton");
        assert!(
            N >= T::NATIVE_MIN && N <= T::NATIVE_MAX,
            "EqualTo -> NotEqualTo: target value must fit in the carrier type",
        );
    };

    open spec fn gate_wf() -> bool {
        A != N && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }
}

/// Sealed compile-time gate for length range widening `[A, B] ⊆ [C, D]` shared
/// across [`LenChars`], [`LenBytes`], [`LenItems`], and [`LenEntries`].
pub struct LenNarrowGate<const A: usize, const B: usize, const C: usize, const D: usize>;

impl<const A: usize, const B: usize, const C: usize, const D: usize> GateSealed for LenNarrowGate<
    A,
    B,
    C,
    D,
> {

}

impl<const A: usize, const B: usize, const C: usize, const D: usize> Gate for LenNarrowGate<
    A,
    B,
    C,
    D,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A && B <= D,
            "length widening requires the target range to contain the source range",
        );
        assert!(C <= D, "length widening requires a non-empty target range");
    };

    open spec fn gate_wf() -> bool {
        C <= A && B <= D && C <= D
    }
}

/// Sealed compile-time gate enforcing `A >= 1` for length-to-[`NonEmpty`]
/// widening.
pub struct LenNonEmptyGate<const A: usize>;

impl<const A: usize> GateSealed for LenNonEmptyGate<A> {

}

impl<const A: usize> Gate for LenNonEmptyGate<A> {
    #[verifier::external_body]
    const VALID: () = assert!(A >= 1, "NonEmpty requires the length floor to be at least 1");

    open spec fn gate_wf() -> bool {
        A >= 1
    }
}

/// Sealed compile-time gate for `DurationInRange<A, B> -> DurationInRange<C, D>`.
pub struct DurationRangeNarrowGate<const A: u128, const B: u128, const C: u128, const D: u128>;

impl<
    const A: u128,
    const B: u128,
    const C: u128,
    const D: u128,
> GateSealed for DurationRangeNarrowGate<A, B, C, D> {

}

impl<const A: u128, const B: u128, const C: u128, const D: u128> Gate for DurationRangeNarrowGate<
    A,
    B,
    C,
    D,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A && B <= D,
            "DurationInRange widening requires the target range to contain the source range",
        );
        assert!(C <= D, "DurationInRange widening requires a non-empty target range");
        assert!(
            D <= DURATION_MAX_NANOS,
            "DurationInRange widening: target upper bound exceeds core::time::Duration::MAX",
        );
    };

    open spec fn gate_wf() -> bool {
        C <= A && B <= D && C <= D && D <= DURATION_MAX_NANOS
    }
}

/// Sealed compile-time gate for duration lower-bound widening `-> DurationAtLeast<C>`.
pub struct DurationLowerNarrowGate<const A: u128, const C: u128>;

impl<const A: u128, const C: u128> GateSealed for DurationLowerNarrowGate<A, C> {

}

impl<const A: u128, const C: u128> Gate for DurationLowerNarrowGate<A, C> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            C <= A,
            "Duration -> DurationAtLeast: target lower bound must be <= source lower bound",
        );
        assert!(
            C <= DURATION_MAX_NANOS,
            "Duration -> DurationAtLeast: target bound exceeds core::time::Duration::MAX",
        );
    };

    open spec fn gate_wf() -> bool {
        C <= A && C <= DURATION_MAX_NANOS
    }
}

/// Sealed compile-time gate for duration upper-bound widening `-> DurationAtMost<D>`.
pub struct DurationUpperNarrowGate<const B: u128, const D: u128>;

impl<const B: u128, const D: u128> GateSealed for DurationUpperNarrowGate<B, D> {

}

impl<const B: u128, const D: u128> Gate for DurationUpperNarrowGate<B, D> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            B <= D,
            "Duration -> DurationAtMost: target upper bound must be >= source upper bound",
        );
        assert!(
            D <= DURATION_MAX_NANOS,
            "Duration -> DurationAtMost: target bound exceeds core::time::Duration::MAX",
        );
    };

    open spec fn gate_wf() -> bool {
        B <= D && D <= DURATION_MAX_NANOS
    }
}

// ─── Numeric range narrowings (`T: Numeric`) ────────────────────────────────
impl<T: Numeric, const A: i128, const B: i128, const C: i128, const D: i128> EdgeSealed<
    T,
    Within<C, D>,
> for Within<A, B> {

}

impl<T: Numeric, const A: i128, const B: i128, const C: i128, const D: i128> Implies<
    T,
    Within<C, D>,
> for Within<A, B> {
    type EdgeGate = NumericWithinToWithinGate<T, A, B, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && B <= D && C <= D && T::spec_native_min() <= C as int && D as int
            <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128, const C: i128> EdgeSealed<T, AtLeast<C>> for Within<
    A,
    B,
> {

}

impl<T: Numeric, const A: i128, const B: i128, const C: i128> Implies<T, AtLeast<C>> for Within<
    A,
    B,
> {
    type EdgeGate = NumericLowerToAtLeastGate<T, A, C>;

    open spec fn edge_valid() -> bool {
        C <= A && T::spec_native_min() <= C as int && C as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128, const D: i128> EdgeSealed<T, AtMost<D>> for Within<
    A,
    B,
> {

}

impl<T: Numeric, const A: i128, const B: i128, const D: i128> Implies<T, AtMost<D>> for Within<
    A,
    B,
> {
    type EdgeGate = NumericUpperToAtMostGate<T, B, D>;

    open spec fn edge_valid() -> bool {
        B <= D && T::spec_native_min() <= D as int && D as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128, const C: i128> EdgeSealed<
    T,
    GreaterThan<C>,
> for Within<A, B> {

}

impl<T: Numeric, const A: i128, const B: i128, const C: i128> Implies<T, GreaterThan<C>> for Within<
    A,
    B,
> {
    type EdgeGate = NumericAtLeastToGreaterGate<T, A, C>;

    open spec fn edge_valid() -> bool {
        C < A && T::spec_native_min() <= C as int && (C as int) < T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128, const D: i128> EdgeSealed<T, LessThan<D>> for Within<
    A,
    B,
> {

}

impl<T: Numeric, const A: i128, const B: i128, const D: i128> Implies<T, LessThan<D>> for Within<
    A,
    B,
> {
    type EdgeGate = NumericAtMostToLessGate<T, B, D>;

    open spec fn edge_valid() -> bool {
        B < D && T::spec_native_min() < D as int && D as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const C: i128> EdgeSealed<T, AtLeast<C>> for AtLeast<A> {

}

impl<T: Numeric, const A: i128, const C: i128> Implies<T, AtLeast<C>> for AtLeast<A> {
    type EdgeGate = NumericLowerToAtLeastGate<T, A, C>;

    open spec fn edge_valid() -> bool {
        C <= A && T::spec_native_min() <= C as int && C as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const B: i128, const D: i128> EdgeSealed<T, AtMost<D>> for AtMost<B> {

}

impl<T: Numeric, const B: i128, const D: i128> Implies<T, AtMost<D>> for AtMost<B> {
    type EdgeGate = NumericUpperToAtMostGate<T, B, D>;

    open spec fn edge_valid() -> bool {
        B <= D && T::spec_native_min() <= D as int && D as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const C: i128> EdgeSealed<T, GreaterThan<C>> for GreaterThan<A> {

}

impl<T: Numeric, const A: i128, const C: i128> Implies<T, GreaterThan<C>> for GreaterThan<A> {
    type EdgeGate = NumericGreaterToGreaterGate<T, A, C>;

    open spec fn edge_valid() -> bool {
        C <= A && T::spec_native_min() <= C as int && (C as int) < T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const B: i128, const D: i128> EdgeSealed<T, LessThan<D>> for LessThan<B> {

}

impl<T: Numeric, const B: i128, const D: i128> Implies<T, LessThan<D>> for LessThan<B> {
    type EdgeGate = NumericLessToLessGate<T, B, D>;

    open spec fn edge_valid() -> bool {
        B <= D && T::spec_native_min() < D as int && D as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

// ─── Cross-shape numeric narrowings (`ARC-L1-05`) ───────────────────────────
impl<T: Numeric, const A: i128, const B: i128> EdgeSealed<T, AtLeast<B>> for GreaterThan<A> {

}

impl<T: Numeric, const A: i128, const B: i128> Implies<T, AtLeast<B>> for GreaterThan<A> {
    type EdgeGate = NumericGreaterToAtLeastGate<T, A, B>;

    open spec fn edge_valid() -> bool {
        (B as int) <= (A as int) + 1 && T::spec_native_min() <= B as int && B as int
            <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128> EdgeSealed<T, AtMost<B>> for LessThan<A> {

}

impl<T: Numeric, const A: i128, const B: i128> Implies<T, AtMost<B>> for LessThan<A> {
    type EdgeGate = NumericLessToAtMostGate<T, A, B>;

    open spec fn edge_valid() -> bool {
        (A as int) - 1 <= (B as int) && T::spec_native_min() <= B as int && B as int
            <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128> EdgeSealed<T, GreaterThan<B>> for AtLeast<A> {

}

impl<T: Numeric, const A: i128, const B: i128> Implies<T, GreaterThan<B>> for AtLeast<A> {
    type EdgeGate = NumericAtLeastToGreaterGate<T, A, B>;

    open spec fn edge_valid() -> bool {
        B < A && T::spec_native_min() <= B as int && (B as int) < T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const B: i128> EdgeSealed<T, LessThan<B>> for AtMost<A> {

}

impl<T: Numeric, const A: i128, const B: i128> Implies<T, LessThan<B>> for AtMost<A> {
    type EdgeGate = NumericAtMostToLessGate<T, A, B>;

    open spec fn edge_valid() -> bool {
        A < B && T::spec_native_min() < B as int && B as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

// ─── Numeric exclusion (`Not<EqualTo<N>>` / `NonZero`) & singleton edges ────
impl<T: Numeric + Copy, const A: i128, const N: i128> EdgeSealed<
    T,
    Not<EqualTo<N>>,
> for GreaterThan<A> {

}

impl<T: Numeric + Copy, const A: i128, const N: i128> Implies<T, Not<EqualTo<N>>> for GreaterThan<
    A,
> {
    type EdgeGate = NumericGreaterToNotEqualGate<T, A, N>;

    open spec fn edge_valid() -> bool {
        N <= A && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric + Copy, const B: i128, const N: i128> EdgeSealed<T, Not<EqualTo<N>>> for LessThan<
    B,
> {

}

impl<T: Numeric + Copy, const B: i128, const N: i128> Implies<T, Not<EqualTo<N>>> for LessThan<B> {
    type EdgeGate = NumericLessToNotEqualGate<T, B, N>;

    open spec fn edge_valid() -> bool {
        B <= N && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric + Copy, const A: i128, const N: i128> EdgeSealed<T, Not<EqualTo<N>>> for AtLeast<
    A,
> {

}

impl<T: Numeric + Copy, const A: i128, const N: i128> Implies<T, Not<EqualTo<N>>> for AtLeast<A> {
    type EdgeGate = NumericAtLeastToNotEqualGate<T, A, N>;

    open spec fn edge_valid() -> bool {
        N < A && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric + Copy, const B: i128, const N: i128> EdgeSealed<T, Not<EqualTo<N>>> for AtMost<B> {

}

impl<T: Numeric + Copy, const B: i128, const N: i128> Implies<T, Not<EqualTo<N>>> for AtMost<B> {
    type EdgeGate = NumericAtMostToNotEqualGate<T, B, N>;

    open spec fn edge_valid() -> bool {
        B < N && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric + Copy, const A: i128, const B: i128, const N: i128> EdgeSealed<
    T,
    Not<EqualTo<N>>,
> for Within<A, B> {

}

impl<T: Numeric + Copy, const A: i128, const B: i128, const N: i128> Implies<
    T,
    Not<EqualTo<N>>,
> for Within<A, B> {
    type EdgeGate = NumericWithinToNotEqualGate<T, A, B, N>;

    open spec fn edge_valid() -> bool {
        (N < A || B < N) && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const C: i128, const D: i128> EdgeSealed<
    T,
    Within<C, D>,
> for EqualTo<A> {

}

impl<T: Numeric, const A: i128, const C: i128, const D: i128> Implies<T, Within<C, D>> for EqualTo<
    A,
> {
    type EdgeGate = NumericEqualToWithinGate<T, A, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && A <= D && C <= D && T::spec_native_min() <= C as int && D as int
            <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const C: i128> EdgeSealed<T, AtLeast<C>> for EqualTo<A> {

}

impl<T: Numeric, const A: i128, const C: i128> Implies<T, AtLeast<C>> for EqualTo<A> {
    type EdgeGate = NumericLowerToAtLeastGate<T, A, C>;

    open spec fn edge_valid() -> bool {
        C <= A && T::spec_native_min() <= C as int && C as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const D: i128> EdgeSealed<T, AtMost<D>> for EqualTo<A> {

}

impl<T: Numeric, const A: i128, const D: i128> Implies<T, AtMost<D>> for EqualTo<A> {
    type EdgeGate = NumericUpperToAtMostGate<T, A, D>;

    open spec fn edge_valid() -> bool {
        A <= D && T::spec_native_min() <= D as int && D as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const C: i128> EdgeSealed<T, GreaterThan<C>> for EqualTo<A> {

}

impl<T: Numeric, const A: i128, const C: i128> Implies<T, GreaterThan<C>> for EqualTo<A> {
    type EdgeGate = NumericAtLeastToGreaterGate<T, A, C>;

    open spec fn edge_valid() -> bool {
        C < A && T::spec_native_min() <= C as int && (C as int) < T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric, const A: i128, const D: i128> EdgeSealed<T, LessThan<D>> for EqualTo<A> {

}

impl<T: Numeric, const A: i128, const D: i128> Implies<T, LessThan<D>> for EqualTo<A> {
    type EdgeGate = NumericAtMostToLessGate<T, A, D>;

    open spec fn edge_valid() -> bool {
        A < D && T::spec_native_min() < D as int && D as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<T: Numeric + Copy, const A: i128, const N: i128> EdgeSealed<T, Not<EqualTo<N>>> for EqualTo<
    A,
> {

}

impl<T: Numeric + Copy, const A: i128, const N: i128> Implies<T, Not<EqualTo<N>>> for EqualTo<A> {
    type EdgeGate = NumericEqualToNotEqualGate<T, A, N>;

    open spec fn edge_valid() -> bool {
        A != N && T::spec_native_min() <= N as int && N as int <= T::spec_native_max()
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

// ─── String length & NonEmpty narrowings (`S: StrCarrier`) ──────────────────
impl<S: StrCarrier, const A: usize, const B: usize, const C: usize, const D: usize> EdgeSealed<
    S,
    LenChars<C, D>,
> for LenChars<A, B> {

}

impl<S: StrCarrier, const A: usize, const B: usize, const C: usize, const D: usize> Implies<
    S,
    LenChars<C, D>,
> for LenChars<A, B> {
    type EdgeGate = LenNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && B <= D && C <= D
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: Seq<char>) {
    }

    proof fn lemma_implies_carried(_x: Seq<char>) {
    }
}

impl<S: StrCarrier, const A: usize, const B: usize, const C: usize, const D: usize> EdgeSealed<
    S,
    LenBytes<C, D>,
> for LenBytes<A, B> {

}

impl<S: StrCarrier, const A: usize, const B: usize, const C: usize, const D: usize> Implies<
    S,
    LenBytes<C, D>,
> for LenBytes<A, B> {
    type EdgeGate = LenNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && B <= D && C <= D
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: Seq<char>) {
    }

    proof fn lemma_implies_carried(_x: Seq<char>) {
    }
}

impl<S: StrCarrier, const A: usize, const B: usize> EdgeSealed<S, NonEmpty> for LenChars<A, B> {

}

impl<S: StrCarrier, const A: usize, const B: usize> Implies<S, NonEmpty> for LenChars<A, B> {
    type EdgeGate = LenNonEmptyGate<A>;

    open spec fn edge_valid() -> bool {
        A >= 1
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: Seq<char>) {
    }

    proof fn lemma_implies_carried(_x: Seq<char>) {
    }
}

impl<S: StrCarrier, const A: usize, const B: usize> EdgeSealed<S, NonEmpty> for LenBytes<A, B> {

}

impl<S: StrCarrier, const A: usize, const B: usize> Implies<S, NonEmpty> for LenBytes<A, B> {
    type EdgeGate = LenNonEmptyGate<A>;

    open spec fn edge_valid() -> bool {
        A >= 1
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: Seq<char>) {
        if x.len() == 0 {
            assert(x =~= Seq::<char>::empty());
            assert(encode_utf8(x).len() == 0);
        }
    }

    proof fn lemma_implies_carried(x: Seq<char>) {
        if x.len() == 0 {
            assert(x =~= Seq::<char>::empty());
            assert(encode_utf8(x).len() == 0);
        }
    }
}

// ─── Collection length & element congruence (`Vec<T>`) ──────────────────────
impl<T: StableModel, const A: usize, const B: usize, const C: usize, const D: usize> EdgeSealed<
    Vec<T>,
    LenItems<C, D>,
> for LenItems<A, B> {

}

impl<T: StableModel, const A: usize, const B: usize, const C: usize, const D: usize> Implies<
    Vec<T>,
    LenItems<C, D>,
> for LenItems<A, B> {
    type EdgeGate = LenNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && B <= D && C <= D
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: Seq<T::M>) {
    }

    proof fn lemma_implies_carried(_x: Seq<T::M>) {
    }
}

impl<T: StableModel, R: Implies<T, W>, W: SpecRule<T>> EdgeSealed<Vec<T>, AllItems<W>> for AllItems<
    R,
> {

}

impl<T: StableModel, R: Implies<T, W>, W: SpecRule<T>> Implies<Vec<T>, AllItems<W>> for AllItems<
    R,
> {
    type EdgeGate = R::EdgeGate;

    open spec fn edge_valid() -> bool {
        R::edge_valid()
    }

    proof fn lemma_gate_implies_edge() {
        R::lemma_gate_implies_edge();
    }

    proof fn lemma_implies_wf() {
        R::lemma_implies_wf();
    }

    proof fn lemma_implies_admits(x: Seq<T::M>) {
        assert forall|i: int| 0 <= i < x.len() implies W::spec_admits(#[trigger] x[i]) by {
            assert(R::spec_admits(x[i]));
            R::lemma_implies_admits(x[i]);
        }
    }

    proof fn lemma_implies_carried(x: Seq<T::M>) {
        assert forall|i: int| 0 <= i < x.len() implies W::spec_carried(#[trigger] x[i])
            && W::spec_canon(x[i]) == x[i] by {
            assert(R::spec_carried(x[i]));
            R::lemma_implies_carried(x[i]);
        }
        assert(<AllItems<W> as SpecRule<Vec<T>>>::spec_canon(x) =~= x);
    }
}

// ─── Map length, key, and value narrowings (`BTreeMap<K, V>`) ───────────────
impl<
    K: VerifiedBTreeKey,
    V: StableModel,
    const A: usize,
    const B: usize,
    const C: usize,
    const D: usize,
> EdgeSealed<BTreeMap<K, V>, LenEntries<C, D>> for LenEntries<A, B> {

}

impl<
    K: VerifiedBTreeKey,
    V: StableModel,
    const A: usize,
    const B: usize,
    const C: usize,
    const D: usize,
> Implies<BTreeMap<K, V>, LenEntries<C, D>> for LenEntries<A, B> {
    type EdgeGate = LenNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && B <= D && C <= D
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: Map<K::M, V::M>) {
    }

    proof fn lemma_implies_carried(_x: Map<K::M, V::M>) {
    }
}

impl<
    K: VerifiedBTreeKey,
    V: StableModel,
    R: PureFilter<K> + Implies<K, W>,
    W: PureFilter<K>,
> EdgeSealed<BTreeMap<K, V>, AllKeys<W>> for AllKeys<R> {

}

impl<
    K: VerifiedBTreeKey,
    V: StableModel,
    R: PureFilter<K> + Implies<K, W>,
    W: PureFilter<K>,
> Implies<BTreeMap<K, V>, AllKeys<W>> for AllKeys<R> {
    type EdgeGate = R::EdgeGate;

    open spec fn edge_valid() -> bool {
        R::edge_valid()
    }

    proof fn lemma_gate_implies_edge() {
        R::lemma_gate_implies_edge();
    }

    proof fn lemma_implies_wf() {
        R::lemma_implies_wf();
    }

    proof fn lemma_implies_admits(x: Map<K::M, V::M>) {
        assert forall|k: K::M| #[trigger] x.contains_key(k) implies W::spec_admits(k) by {
            assert(R::spec_admits(k));
            R::lemma_implies_admits(k);
        }
    }

    proof fn lemma_implies_carried(x: Map<K::M, V::M>) {
        assert forall|k: K::M| #[trigger] x.contains_key(k) implies W::spec_admits(k) by {
            assert(R::spec_admits(k));
            R::lemma_implies_admits(k);
        }
    }
}

impl<K: VerifiedBTreeKey, V: StableModel, R: Implies<V, W>, W: SpecRule<V>> EdgeSealed<
    BTreeMap<K, V>,
    AllValues<W>,
> for AllValues<R> {

}

impl<K: VerifiedBTreeKey, V: StableModel, R: Implies<V, W>, W: SpecRule<V>> Implies<
    BTreeMap<K, V>,
    AllValues<W>,
> for AllValues<R> {
    type EdgeGate = R::EdgeGate;

    open spec fn edge_valid() -> bool {
        R::edge_valid()
    }

    proof fn lemma_gate_implies_edge() {
        R::lemma_gate_implies_edge();
    }

    proof fn lemma_implies_wf() {
        R::lemma_implies_wf();
    }

    proof fn lemma_implies_admits(x: Map<K::M, V::M>) {
        assert forall|k: K::M| #[trigger] x.contains_key(k) implies W::spec_admits(x[k]) by {
            assert(R::spec_admits(x[k]));
            R::lemma_implies_admits(x[k]);
        }
    }

    proof fn lemma_implies_carried(x: Map<K::M, V::M>) {
        assert forall|k: K::M| #[trigger] x.contains_key(k) implies W::spec_carried(x[k])
            && W::spec_canon(x[k]) == x[k] by {
            assert(R::spec_carried(x[k]));
            R::lemma_implies_carried(x[k]);
        }
        assert(<AllValues<W> as SpecRule<BTreeMap<K, V>>>::spec_canon(x) =~= x);
    }
}

// ─── Duration range narrowings (`core::time::Duration`) ─────────────────────
impl<const A: u128, const B: u128, const C: u128, const D: u128> EdgeSealed<
    Duration,
    DurationInRange<C, D>,
> for DurationInRange<A, B> {

}

impl<const A: u128, const B: u128, const C: u128, const D: u128> Implies<
    Duration,
    DurationInRange<C, D>,
> for DurationInRange<A, B> {
    type EdgeGate = DurationRangeNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        C <= A && B <= D && C <= D && D <= DURATION_MAX_NANOS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const A: u128, const B: u128, const C: u128> EdgeSealed<
    Duration,
    DurationAtLeast<C>,
> for DurationInRange<A, B> {

}

impl<const A: u128, const B: u128, const C: u128> Implies<
    Duration,
    DurationAtLeast<C>,
> for DurationInRange<A, B> {
    type EdgeGate = DurationLowerNarrowGate<A, C>;

    open spec fn edge_valid() -> bool {
        C <= A && C <= DURATION_MAX_NANOS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const A: u128, const B: u128, const D: u128> EdgeSealed<
    Duration,
    DurationAtMost<D>,
> for DurationInRange<A, B> {

}

impl<const A: u128, const B: u128, const D: u128> Implies<
    Duration,
    DurationAtMost<D>,
> for DurationInRange<A, B> {
    type EdgeGate = DurationUpperNarrowGate<B, D>;

    open spec fn edge_valid() -> bool {
        B <= D && D <= DURATION_MAX_NANOS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const A: u128, const C: u128> EdgeSealed<Duration, DurationAtLeast<C>> for DurationAtLeast<A> {

}

impl<const A: u128, const C: u128> Implies<Duration, DurationAtLeast<C>> for DurationAtLeast<A> {
    type EdgeGate = DurationLowerNarrowGate<A, C>;

    open spec fn edge_valid() -> bool {
        C <= A && C <= DURATION_MAX_NANOS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const B: u128, const D: u128> EdgeSealed<Duration, DurationAtMost<D>> for DurationAtMost<B> {

}

impl<const B: u128, const D: u128> Implies<Duration, DurationAtMost<D>> for DurationAtMost<B> {
    type EdgeGate = DurationUpperNarrowGate<B, D>;

    open spec fn edge_valid() -> bool {
        B <= D && D <= DURATION_MAX_NANOS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

// ─── Pure And and AndLift congruence ────────────────────────────────────────
impl<
    T: StableModel,
    E: Model,
    A: PureFilter<T, Error = E> + Implies<T, A2>,
    B: PureFilter<T, Error = E> + Implies<T, B2>,
    A2: PureFilter<T, Error = E>,
    B2: PureFilter<T, Error = E>,
> EdgeSealed<T, And<A2, B2>> for And<A, B> {

}

impl<
    T: StableModel,
    E: Model,
    A: PureFilter<T, Error = E> + Implies<T, A2>,
    B: PureFilter<T, Error = E> + Implies<T, B2>,
    A2: PureFilter<T, Error = E>,
    B2: PureFilter<T, Error = E>,
> Implies<T, And<A2, B2>> for And<A, B> {
    type EdgeGate = PairGate<A::EdgeGate, B::EdgeGate>;

    open spec fn edge_valid() -> bool {
        A::edge_valid() && B::edge_valid()
    }

    proof fn lemma_gate_implies_edge() {
        A::lemma_gate_implies_edge();
        B::lemma_gate_implies_edge();
    }

    proof fn lemma_implies_wf() {
        A::lemma_implies_wf();
        B::lemma_implies_wf();
    }

    proof fn lemma_implies_admits(x: T::M) {
        A::lemma_pure_filter(x);
        A::lemma_implies_wf();
        A::lemma_implies_admits(x);
        B::lemma_implies_admits(x);
        A2::lemma_pure_filter(x);
    }

    proof fn lemma_implies_carried(x: T::M) {
        A::lemma_implies_carried(x);
        B::lemma_implies_carried(x);
    }
}

impl<
    T: StableModel,
    E: Model,
    E2: Model,
    A: PureFilter<T> + Implies<T, A2>,
    LA: ErrorLift<A::Error, E>,
    B: PureFilter<T> + Implies<T, B2>,
    LB: ErrorLift<B::Error, E>,
    A2: PureFilter<T>,
    LA2: ErrorLift<A2::Error, E2>,
    B2: PureFilter<T>,
    LB2: ErrorLift<B2::Error, E2>,
> EdgeSealed<T, AndLift<A2, LA2, B2, LB2, E2>> for AndLift<A, LA, B, LB, E> {

}

impl<
    T: StableModel,
    E: Model,
    E2: Model,
    A: PureFilter<T> + Implies<T, A2>,
    LA: ErrorLift<A::Error, E>,
    B: PureFilter<T> + Implies<T, B2>,
    LB: ErrorLift<B::Error, E>,
    A2: PureFilter<T>,
    LA2: ErrorLift<A2::Error, E2>,
    B2: PureFilter<T>,
    LB2: ErrorLift<B2::Error, E2>,
> Implies<T, AndLift<A2, LA2, B2, LB2, E2>> for AndLift<A, LA, B, LB, E> {
    type EdgeGate = PairGate<A::EdgeGate, B::EdgeGate>;

    open spec fn edge_valid() -> bool {
        A::edge_valid() && B::edge_valid()
    }

    proof fn lemma_gate_implies_edge() {
        A::lemma_gate_implies_edge();
        B::lemma_gate_implies_edge();
    }

    proof fn lemma_implies_wf() {
        A::lemma_implies_wf();
        B::lemma_implies_wf();
    }

    proof fn lemma_implies_admits(x: T::M) {
        A::lemma_pure_filter(x);
        A::lemma_implies_wf();
        A::lemma_implies_admits(x);
        B::lemma_implies_admits(x);
        A2::lemma_pure_filter(x);
    }

    proof fn lemma_implies_carried(x: T::M) {
        A::lemma_implies_carried(x);
        B::lemma_implies_carried(x);
    }
}

// ─── Single-sided projection & weakening on Refined<T, And<A, B>> ───────────
impl<
    T: StableModel,
    E: Model,
    A: SpecRule<T, Error = E> + PipelineCompatible<T, B>,
    B: SpecRule<T, Error = E>,
> Refined<T, And<A, B>> {
    /// Unconditionally project the left operand of a conjunction
    /// (`VS-API-02`, `ARC-L1-05`).
    ///
    /// Sound even when `A` canonicalises because `PipelineCompatible<T, B>`
    /// already proves every carried output of `And<A, B>` remains carried by
    /// `A`.
    #[inline]
    #[must_use]
    pub fn project_left(self) -> (out: Refined<T, A>)
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            A::rule_wf(),
            A::spec_carried(out.model()),
    {
        let inner = self.into_inner();
        Refined::<T, A>::from_proven(inner)
    }

    /// Unconditionally project the right operand of a conjunction
    /// (`VS-API-02`, `ARC-L1-05`).
    #[inline]
    #[must_use]
    pub fn project_right(self) -> (out: Refined<T, B>)
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            B::rule_wf(),
            B::spec_carried(out.model()),
    {
        let inner = self.into_inner();
        Refined::<T, B>::from_proven(inner)
    }

    /// Single-sided left weakening on a pure conjunction without requiring an
    /// identity edge on `B` (`VS-API-02`, `ARC-L1-05`).
    #[inline]
    #[must_use]
    pub fn weaken_left<A2: PureFilter<T, Error = E>>(self) -> (out: Refined<T, And<A2, B>>) where
        A: PureFilter<T, Error = E> + Implies<T, A2>,
        B: PureFilter<T, Error = E>,

        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            And::<A2, B>::rule_wf(),
            And::<A2, B>::spec_carried(out.model()),
    {
        force_gate::<A::EdgeGate>();
        let inner = self.into_inner();
        proof {
            A::lemma_gate_implies_edge();
            A::lemma_implies_wf();
            A::lemma_implies_carried(inner.model());
        }
        Refined::<T, And<A2, B>>::from_proven(inner)
    }

    /// Single-sided right weakening on a conjunction without requiring an
    /// identity edge on `A` (`VS-API-02`, `ARC-L1-05`).
    ///
    /// Sound even when `A` canonicalises (for example
    /// `And<Trim<NonEmpty>, LenChars<3, 8>>`) because `B2: PureFilter<T>`
    /// preserves `A: PipelineCompatible<T, B2>`.
    #[inline]
    #[must_use]
    pub fn weaken_right<B2: PureFilter<T, Error = E>>(self) -> (out: Refined<T, And<A, B2>>) where
        B: PureFilter<T, Error = E> + Implies<T, B2>,

        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            And::<A, B2>::rule_wf(),
            And::<A, B2>::spec_carried(out.model()),
    {
        force_gate::<B::EdgeGate>();
        let inner = self.into_inner();
        proof {
            B::lemma_gate_implies_edge();
            B::lemma_implies_wf();
            B::lemma_implies_carried(inner.model());
        }
        Refined::<T, And<A, B2>>::from_proven(inner)
    }
}

// ─── Single-sided projection & weakening on Refined<T, AndLift<...>> ────────
impl<
    T: StableModel,
    E: Model,
    A: SpecRule<T> + PipelineCompatible<T, B>,
    LA: ErrorLift<A::Error, E>,
    B: SpecRule<T>,
    LB: ErrorLift<B::Error, E>,
> Refined<T, AndLift<A, LA, B, LB, E>> {
    /// Unconditionally project the left operand of a heterogeneous conjunction
    /// (`VS-API-02`, `ARC-L1-05`).
    #[inline]
    #[must_use]
    pub fn project_left(self) -> (out: Refined<T, A>)
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            A::rule_wf(),
            A::spec_carried(out.model()),
    {
        let inner = self.into_inner();
        Refined::<T, A>::from_proven(inner)
    }

    /// Unconditionally project the right operand of a heterogeneous conjunction
    /// (`VS-API-02`, `ARC-L1-05`).
    #[inline]
    #[must_use]
    pub fn project_right(self) -> (out: Refined<T, B>)
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            B::rule_wf(),
            B::spec_carried(out.model()),
    {
        let inner = self.into_inner();
        Refined::<T, B>::from_proven(inner)
    }

    /// Single-sided left weakening on a heterogeneous conjunction (such as
    /// `AndCollection<LenItems<A, B>, AllItems<R>, EI>`), preserving `B`
    /// unchanged (`VS-API-02`, `ARC-L1-05`).
    #[inline]
    #[must_use]
    pub fn weaken_left<A2: PureFilter<T> + PipelineCompatible<T, B>>(self) -> (out: Refined<
        T,
        AndLift<A2, LA, B, LB, E>,
    >) where A: PureFilter<T> + Implies<T, A2>, LA: ErrorLift<A2::Error, E>
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            AndLift::<A2, LA, B, LB, E>::rule_wf(),
            AndLift::<A2, LA, B, LB, E>::spec_carried(out.model()),
    {
        force_gate::<A::EdgeGate>();
        let inner = self.into_inner();
        proof {
            A::lemma_gate_implies_edge();
            A::lemma_implies_wf();
            A::lemma_implies_carried(inner.model());
        }
        Refined::<T, AndLift<A2, LA, B, LB, E>>::from_proven(inner)
    }

    /// Single-sided right weakening on a heterogeneous conjunction (such as
    /// `AndCollection<LenItems<MIN, MAX>, AllItems<R>, EI>`), preserving `A`
    /// unchanged (`VS-API-02`, `ARC-L1-05`).
    #[inline]
    #[must_use]
    pub fn weaken_right<B2: SpecRule<T>>(self) -> (out: Refined<
        T,
        AndLift<A, LA, B2, LB, E>,
    >) where B: Implies<T, B2>, A: PipelineCompatible<T, B2>, LB: ErrorLift<B2::Error, E>
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            AndLift::<A, LA, B2, LB, E>::rule_wf(),
            AndLift::<A, LA, B2, LB, E>::spec_carried(out.model()),
    {
        force_gate::<B::EdgeGate>();
        let inner = self.into_inner();
        proof {
            B::lemma_gate_implies_edge();
            B::lemma_implies_wf();
            B::lemma_implies_carried(inner.model());
        }
        Refined::<T, AndLift<A, LA, B2, LB, E>>::from_proven(inner)
    }
}

} // verus!

// ─── Transformer congruence (`Trim`, `AsciiLowercase`, `AsciiUppercase`) ────
macro_rules! impl_trim_implies_for_carrier {
    ([$($lt:lifetime,)?] $Carrier:ty) => {
        verus! {
        impl<$($lt,)? R: PreservesTrimmed<$Carrier> + Implies<$Carrier, W>, W: PreservesTrimmed<$Carrier>>
            EdgeSealed<$Carrier, Trim<W>> for Trim<R>
        {
        }

        impl<$($lt,)? R: PreservesTrimmed<$Carrier> + Implies<$Carrier, W>, W: PreservesTrimmed<$Carrier>>
            Implies<$Carrier, Trim<W>> for Trim<R>
        {
            type EdgeGate = R::EdgeGate;

            open spec fn edge_valid() -> bool {
                R::edge_valid()
            }

            proof fn lemma_gate_implies_edge() {
                R::lemma_gate_implies_edge();
            }

            proof fn lemma_implies_wf() {
                R::lemma_implies_wf();
            }

            proof fn lemma_implies_admits(x: Seq<char>) {
                R::lemma_implies_admits(crate::transform::spec_trim(x));
            }

            proof fn lemma_implies_carried(x: Seq<char>) {
                lemma_trimmed_idempotent(x);
                R::lemma_implies_carried(x);
            }
        }
        }
    };
}

macro_rules! impl_case_implies_for_carrier {
    (
        struct: $Struct:ident;
        preserves: $Preserves:ident;
        spec_canon_fn: $spec_canon:ident;
        lemma_idem: $lemma_idem:ident;
        carrier: [$($lt:lifetime,)?] $Carrier:ty;
    ) => {
        verus! {
        impl<$($lt,)? R: $Preserves<$Carrier> + Implies<$Carrier, W>, W: $Preserves<$Carrier>>
            EdgeSealed<$Carrier, $Struct<W>> for $Struct<R>
        {
        }

        impl<$($lt,)? R: $Preserves<$Carrier> + Implies<$Carrier, W>, W: $Preserves<$Carrier>>
            Implies<$Carrier, $Struct<W>> for $Struct<R>
        {
            type EdgeGate = R::EdgeGate;

            open spec fn edge_valid() -> bool {
                R::edge_valid()
            }

            proof fn lemma_gate_implies_edge() {
                R::lemma_gate_implies_edge();
            }

            proof fn lemma_implies_wf() {
                R::lemma_implies_wf();
            }

            proof fn lemma_implies_admits(x: Seq<char>) {
                R::lemma_implies_admits(crate::transform::$spec_canon(x));
            }

            proof fn lemma_implies_carried(x: Seq<char>) {
                $lemma_idem(x);
                R::lemma_implies_carried(x);
            }
        }
        }
    };
}

impl_trim_implies_for_carrier!([] String);
impl_trim_implies_for_carrier!(['src,] &'src str);
impl_trim_implies_for_carrier!([] Box<str>);
impl_trim_implies_for_carrier!(['src,] Cow<'src, str>);

impl_case_implies_for_carrier! {
    struct: AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    spec_canon_fn: spec_ascii_lowercase;
    lemma_idem: lemma_ascii_lowercase_idempotent;
    carrier: [] String;
}
impl_case_implies_for_carrier! {
    struct: AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    spec_canon_fn: spec_ascii_lowercase;
    lemma_idem: lemma_ascii_lowercase_idempotent;
    carrier: [] Box<str>;
}
impl_case_implies_for_carrier! {
    struct: AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    spec_canon_fn: spec_ascii_lowercase;
    lemma_idem: lemma_ascii_lowercase_idempotent;
    carrier: ['src,] Cow<'src, str>;
}

impl_case_implies_for_carrier! {
    struct: AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    spec_canon_fn: spec_ascii_uppercase;
    lemma_idem: lemma_ascii_uppercase_idempotent;
    carrier: [] String;
}
impl_case_implies_for_carrier! {
    struct: AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    spec_canon_fn: spec_ascii_uppercase;
    lemma_idem: lemma_ascii_uppercase_idempotent;
    carrier: [] Box<str>;
}
impl_case_implies_for_carrier! {
    struct: AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    spec_canon_fn: spec_ascii_uppercase;
    lemma_idem: lemma_ascii_uppercase_idempotent;
    carrier: ['src,] Cow<'src, str>;
}

verus! {

// ─── MapErr<R, M> -> R (error-mapping erasure) ──────────────────────────────
impl<T: StableModel, R: SpecRule<T>, M: VerifiedErrorMapper<T, R>> EdgeSealed<T, R> for MapErr<
    R,
    M,
> {

}

impl<T: StableModel, R: SpecRule<T>, M: VerifiedErrorMapper<T, R>> Implies<T, R> for MapErr<R, M> {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: T::M) {
    }

    proof fn lemma_implies_carried(x: T::M) {
        R::lemma_carried_idempotent(x);
    }
}

} // verus!
