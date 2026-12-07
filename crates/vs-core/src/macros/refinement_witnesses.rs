//! Layer 3 Verus proof and runtime execution witnesses for `refinement!`
//! (`L3-01`, `ARC-L3-01`, `VS-VERUS-03`, `VS-VERUS-05`, `VS-API-02`).
//!
//! Compiled ONLY under `cfg(any(test, verus_only))` so `scripts/verify`
//! discharges every generated flat spec, equivalence lemma, broadcast ASCII
//! lemma, dead-arm error-mapping proof, and cross-module `weaken`/`try_weaken`
//! bridge with Z3, while unit tests exercise every reachable runtime branch for
//! 100% 4-axis coverage.

#![expect(
    clippy::redundant_pub_crate,
    reason = "witness module deliberately exercises `pub(crate)` visibility inside `refinement!`"
)]

use crate::composition::{All, AllLift, And, AndLift, Any, MapErr, Or};
use crate::kernel::{Check, Filter, Model, Refined, StableModel};
use crate::primitive::{
    AsciiDigit, AsciiLowercase, AtLeast, AtMost, CharEither, CollectionError, CollectionLenLift,
    EachChar, EqualTo, GreaterThan, IndexBelow, LenItems, LessThan, NonEmpty, Not, NumericError,
    Positive, StringError, Within, Xor,
};
use crate::transform::Trim;
use alloc::string::String;
use alloc::vec::Vec;
use core::convert::Infallible;
use vstd::prelude::*;

// ─── Witness 1: Nested `>>>` + ASCII broadcast + partial error block ────────
crate::refinement! {
    /// Trimmed non-empty lowercase ASCII alphanumeric slug (`>>>` close).
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub(crate) Slug: String, And<Trim<NonEmpty>, EachChar<CharEither<AsciiLowercase, AsciiDigit>>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
    no_proptest;
    verified(Clone, Eq, Ord);

    /// Domain error for [`Slug::try_new`] with Z3-proved dead residual arms.
    #[derive(Clone, Copy)]
    error StringError => pub(crate) SlugError {
        /// Input was empty after trimming Unicode whitespace.
        StringError::Empty => Empty: "slug must not be empty",
        /// Character at UTF-8 byte `offset` was neither lowercase ASCII nor digit.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of the first offending character.
            offset: usize,
        }: "invalid slug character at byte offset {offset}",
        unreachable crate::primitive::StringError::CharCountOutOfRange { .. }
            | StringError::ByteLenOutOfRange { .. }
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}

// ─── Witness 2: Cross-module `weaken` + `const try_new` (`Within` & `IndexBelow`)
mod wide_num {
    use crate::primitive::Within;

    crate::refinement! {
        /// Any port number in `0..=60000`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub WidePort: u16, Within<0, 60_000>;
        const try_new;
        verified(Clone, Eq, Ord);
    }
}

mod narrow_num {
    use crate::primitive::Within;

    crate::refinement! {
        /// Non-zero TCP port (`1..=60000`) weakening across modules to `WidePort`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub ActivePort: u16, Within<1, 60_000>;
        const try_new;
        weaken => super::wide_num::WidePort;
        weaken into_wide_port => super::wide_num::WidePort;
    }
}

crate::refinement! {
    /// Finite index `< 4` with auto-resolved `const try_new;`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) Slot4: usize, IndexBelow<4>;
    const try_new;
}

crate::refinement! {
    /// Small `i32` in `1..=10` using explicit `const try_new = path;` syntax.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    SmallTen: i32, Within<1, 10>;
    const try_new = Within::<1, 10>::try_new_i32;
}

// Total error block over `NumericError` (no `unreachable` arm) + numeric Tier-1 ops.
crate::refinement! {
    /// Non-zero value in `[-10, 100]` using `Not`, `Xor`, `AtLeast`, `AtMost`,
    /// `GreaterThan`, `LessThan`, `EqualTo`, and a total error block.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) BoundedNumeric: i32, All<(
        AtLeast<-10>,
        AtMost<100>,
        GreaterThan<-11>,
        LessThan<101>,
        Not<EqualTo<0>>,
    )>;

    /// Total domain error (no residual arms).
    #[derive(Clone, Copy)]
    error NumericError => pub(crate) BoundedNumericError {
        /// Supplied value fell outside the admissible set.
        NumericError::OutOfRange { value } => OutOfRange {
            /// Offending value widened to `i128`.
            value: i128,
        }: "bounded numeric value {value} out of range",
    }
}

crate::refinement! {
    /// Exclusive-or numeric rule (`Xor<AtLeast<0>, AtMost<10>>` admits `< 0` or `> 10`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    OutsideBand: i32, Xor<AtLeast<0>, AtMost<10>>;
}

// ─── Witness 3: Transformers, `All`, `Any`, `Or`, `pub(in ...)` visibility ──
mod transformer_cases {
    use crate::composition::{All, And};
    use crate::primitive::{
        AsciiDigit, AsciiGraphic, CharExcept, EachChar, FirstChar, IdentDashChar, IdentStart,
        LenBytes, LenChars,
    };
    use crate::transform::{AsciiLowercase, AsciiUppercase};
    use alloc::string::String;

    crate::refinement! {
        /// Lowercased identifier tag (`2..=8` chars, `IdentStart` head, `IdentDashChar` body).
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub(in crate::macros::refinement_witnesses) CaseTag: String, AsciiLowercase<
            All<(LenChars<2, 8>, FirstChar<IdentStart>, EachChar<IdentDashChar>)>
        >;
    }

    crate::refinement! {
        /// Uppercased non-digit graphic ASCII word (`1..=16` UTF-8 bytes).
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub(crate) UpperWord: String, AsciiUppercase<
            And<LenBytes<1, 16>, EachChar<CharExcept<AsciiGraphic, AsciiDigit>>>
        >;
        no_proptest;
    }
}

use transformer_cases::{CaseTag, UpperWord};

crate::refinement! {
    /// Disjunctive `Any` rule over a 3-tuple (`1`, `2`, or `10..=20`) with private visibility.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    PrivateAnyNum: i32, Any<(EqualTo<1>, EqualTo<2>, Within<10, 20>)>;
}

crate::refinement! {
    /// Binary `Or` rule (`EqualTo<0>` or `EqualTo<1>`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    BinaryBit: i32, Or<EqualTo<0>, EqualTo<1>>;
}

// ─── Witness 4: Collection `LenItems`, `AndLift`, and `AllLift` ─────────────
crate::refinement! {
    /// Collection narrowed via `AndLift` over `LenItems`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    BoundedVec: Vec<i32>, AndLift<
        LenItems<1, 4>,
        CollectionLenLift,
        LenItems<2, 3>,
        CollectionLenLift,
        CollectionError<Infallible>
    >;
}

crate::refinement! {
    /// Collection narrowed via `AllLift` over `LenItems`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    LiftedPairVec: Vec<i32>, AllLift<
        ((LenItems<1, 8>, CollectionLenLift), (LenItems<2, 6>, CollectionLenLift)),
        CollectionError<Infallible>
    >;
}

// ─── Witness 5: Tier 2 fallback (opaque alias + custom `Filter<Check>` + `try_weaken`)
crate::refinement! {
    /// Tier-2 opaque alias (`Positive` = `GreaterThan<0>`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) PosAlias: i32, Positive;
}

verus! {

/// Custom error for evenness / multiple-of-four checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DivError {
    /// Integer was not divisible by the required factor.
    NotDivisible,
}

impl Model for DivError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for DivError {

}

/// Custom `Check<i32>` accepting even integers.
pub(crate) struct EvenCheck;

impl Check<i32> for EvenCheck {
    type Error = DivError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw % 2 == 0
    }

    open spec fn spec_error(_raw: int) -> DivError {
        DivError::NotDivisible
    }

    #[expect(
        clippy::integer_division_remainder_used,
        reason = "witness predicate checks evenness modulo 2"
    )]
    fn check(v: &i32) -> (res: Result<(), DivError>) {
        if *v % 2 == 0 {
            Ok(())
        } else {
            Err(DivError::NotDivisible)
        }
    }
}

/// Custom `Check<i32>` accepting multiples of 4.
pub(crate) struct MultFourCheck;

impl Check<i32> for MultFourCheck {
    type Error = DivError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw % 4 == 0
    }

    open spec fn spec_error(_raw: int) -> DivError {
        DivError::NotDivisible
    }

    #[expect(
        clippy::integer_division_remainder_used,
        reason = "witness predicate checks divisibility modulo 4"
    )]
    fn check(v: &i32) -> (res: Result<(), DivError>) {
        if *v % 4 == 0 {
            Ok(())
        } else {
            Err(DivError::NotDivisible)
        }
    }
}

} // verus!
crate::refinement! {
    /// Even integer backed by Tier-2 `Filter<EvenCheck>`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) EvenInt: i32, Filter<EvenCheck>;
    no_proptest;
}

crate::refinement! {
    /// Multiple of 4 backed by Tier-2 `Filter<MultFourCheck>` with `try_weaken`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) MultFourInt: i32, Filter<MultFourCheck>;
    no_proptest;
    try_weaken => EvenInt;
    try_weaken try_into_even => EvenInt;
}

verus! {

/// Custom error enum with tuple and struct variants for residual-wildcard
/// positive-control verification (`ABL-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TupleErr {
    /// Reachable failure variant.
    Bad,
    /// Unreachable tuple-payload residual variant.
    Pair(i32, i32),
    /// Unreachable struct-payload residual variant.
    Labeled {
        /// Numeric code payload.
        code: u8,
        /// Extra detail payload.
        detail: u8,
    },
}

impl Model for TupleErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for TupleErr {

}

/// Custom `Check<i32>` rejecting zero with `TupleErr::Bad` only.
pub(crate) struct NonZeroTupleCheck;

impl Check<i32> for NonZeroTupleCheck {
    type Error = TupleErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw != 0
    }

    open spec fn spec_error(_raw: int) -> TupleErr {
        TupleErr::Bad
    }

    fn check(v: &i32) -> (res: Result<(), TupleErr>) {
        if *v != 0 {
            Ok(())
        } else {
            Err(TupleErr::Bad)
        }
    }
}

} // verus!
impl core::fmt::Display for TupleErr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("tuple residual check failed")
    }
}

crate::refinement! {
    /// Positive control verifying tuple/struct payload wildcards and
    /// parenthesized explicit residuals remain accepted (`ABL-03`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) NonZeroTupleInt: i32, Filter<NonZeroTupleCheck>;
    no_proptest;

    /// Domain error for [`NonZeroTupleInt::try_new`].
    #[derive(Clone, Copy)]
    error TupleErr => pub(crate) NonZeroTupleError {
        /// Input was zero.
        TupleErr::Bad => Zero: "value must be non-zero",
        unreachable (self::TupleErr::Pair(_, _) | TupleErr::Labeled { .. }),
    }
}

// ─── Verus Proof Witnesses ──────────────────────────────────────────────────
verus! {

/// Proves `Slug::lemma_carried_derived` fires via `broadcast use` to expose
/// UTF-8 byte length == character length without unfolding nested traits.
pub(crate) proof fn witness_slug_broadcast_ascii(s: Seq<char>)
    requires
        Slug::spec_carried(s),
    ensures
        vstd::utf8::is_ascii_chars(s),
        vstd::utf8::encode_utf8(s).len() == s.len(),
{
    broadcast use Slug::lemma_carried_derived;

}

/// Proves `CaseTag::lemma_carried_derived` and `UpperWord::lemma_carried_derived`
/// fire via `broadcast use` for `AsciiLowercase<All<...>>` and `AsciiUppercase<And<...>>`.
proof fn witness_transformer_broadcast_ascii(a: Seq<char>, b: Seq<char>)
    requires
        CaseTag::spec_carried(a),
        UpperWord::spec_carried(b),
    ensures
        vstd::utf8::encode_utf8(a).len() == a.len(),
        vstd::utf8::encode_utf8(b).len() == b.len(),
{
    broadcast use CaseTag::lemma_carried_derived;
    broadcast use UpperWord::lemma_carried_derived;

}

/// Proves `Slug::try_new` rejects whitespace-only strings with exact
/// `SlugError::Empty` directly from the flat biconditional postcondition.
pub(crate) fn witness_slug_empty_error(raw: String) -> (res: Result<Slug, SlugError>)
    requires
        crate::transform::spec_trim(raw@).len() == 0,
    ensures
        res == Err(SlugError::Empty),
{
    let res = Slug::try_new(raw);
    proof {
        assert(!Slug::spec_admits(raw@));
        assert(res.is_err());
        let err = res.unwrap_err();
        let src_err = choose|src_err: StringError|
            src_err.model() == <And<
                Trim<NonEmpty>,
                EachChar<CharEither<AsciiLowercase, AsciiDigit>>,
            > as crate::kernel::SpecRule<String>>::spec_error(raw@);
        assert(src_err == StringError::Empty);
        assert(SlugError::spec_try_map_source(src_err) == Some(SlugError::Empty));
        assert(err == SlugError::Empty);
    }
    res
}

/// Proves cross-module `ActivePort::weaken` preserves exact model and target invariant.
pub(crate) fn witness_cross_module_weaken(port: narrow_num::ActivePort) -> (wide:
    wide_num::WidePort)
    ensures
        wide.model() == port.model(),
        1 <= wide.model() && wide.model() <= 65535,
{
    proof {
        port.lemma_wf();
    }
    port.weaken()
}

/// Proves `MultFourInt::try_weaken` ALWAYS returns `Ok` statically because
/// `x % 4 == 0 ==> x % 2 == 0`.
pub(crate) fn witness_custom_try_weaken_always_ok(m: MultFourInt) -> (res: Result<
    EvenInt,
    DivError,
>)
    ensures
        res.is_ok(),
        res.unwrap().model() == m.model(),
{
    proof {
        m.lemma_wf();
        EvenInt::lemma_reveal_spec(m.model());
        MultFourInt::lemma_reveal_spec(m.model());
    }
    m.try_weaken()
}

/// Proves `PosAlias` (Tier 2) exposes `spec_carried` via `lemma_wf` + `lemma_reveal_spec`.
pub(crate) fn witness_tier2_positive_alias(p: PosAlias) -> (v: i32)
    ensures
        v as int > 0,
        v as int == p.model(),
{
    proof {
        p.lemma_wf();
        PosAlias::lemma_reveal_spec(p.model());
    }
    p.into_inner()
}

/// Type alias for `Slug`'s composed rule used by `witness_map_err_weaken`.
type SlugRule = And<Trim<NonEmpty>, EachChar<CharEither<AsciiLowercase, AsciiDigit>>>;

/// Proves `MapErr<R, M>: Implies<T, R>` weakens cleanly without re-running `R`.
pub(crate) fn witness_map_err_weaken(
    mapped: Refined<String, MapErr<SlugRule, SlugError>>,
) -> (unmapped: Refined<String, SlugRule>)
    ensures
        unmapped.model() == mapped.model(),
{
    mapped.weaken()
}

} // verus!
#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "unit test fixtures unwrap known-valid witnesses"
)]
mod tests {
    use alloc::string::{String, ToString};
    use alloc::vec;
    use core::cmp::Ordering;
    use core::mem::{align_of, size_of};

    use super::{
        BinaryBit, BoundedNumeric, BoundedNumericError, BoundedVec, CaseTag, DivError, EvenInt,
        LiftedPairVec, MultFourInt, NonZeroTupleError, NonZeroTupleInt, OutsideBand, PosAlias,
        PrivateAnyNum, Slot4, Slug, SlugError, SmallTen, TupleErr, UpperWord, narrow_num, wide_num,
        witness_cross_module_weaken, witness_custom_try_weaken_always_ok, witness_map_err_weaken,
        witness_slug_empty_error, witness_tier2_positive_alias,
    };
    use crate::composition::MapErr;
    use crate::kernel::{Refined, VerifiedClone, VerifiedEq, VerifiedOrd};
    use crate::primitive::{CollectionError, NumericError, StringError};

    #[test]
    fn slug_nested_flat_specs_error_block_and_verified_traits() {
        assert_eq!(size_of::<Slug>(), size_of::<String>());
        assert_eq!(align_of::<Slug>(), align_of::<String>());

        let a = Slug::try_from("  abc123 \t").unwrap();
        let b = Slug::try_from(String::from("xyz9")).unwrap();
        assert_eq!(a.as_inner(), "abc123");
        assert_eq!(a.as_ref(), "abc123");
        assert_eq!(a.as_ref().len(), 6);
        assert_eq!(a.to_string(), "abc123");

        assert_eq!(a.verified_clone(), a);
        assert!(a.verified_eq(&a));
        assert!(!a.verified_eq(&b));
        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a), Ordering::Equal);

        let refined = a.as_refined();
        assert_eq!(refined.as_inner(), "abc123");
        let moved_refined = a.into_refined();
        let rebuilt = Slug::from_refined(moved_refined);
        assert_eq!(rebuilt.into_inner(), "abc123");

        // Error mapping: empty and bad char.
        assert_eq!(
            witness_slug_empty_error(String::from("   ")),
            Err(SlugError::Empty)
        );
        assert_eq!(SlugError::Empty.to_string(), "slug must not be empty");
        let bad = Slug::try_new(String::from(" ab-1 ")).unwrap_err();
        assert_eq!(bad, SlugError::BadChar { offset: 2 });
        assert_eq!(bad.to_string(), "invalid slug character at byte offset 2");

        // Cover residual `None` arm in private total classifier `try_map_source`.
        assert_eq!(
            SlugError::try_map_source(StringError::CharCountOutOfRange { actual: 0 }),
            None
        );
        assert_eq!(
            SlugError::try_map_source(StringError::ByteLenOutOfRange { actual: 0 }),
            None
        );
        assert_eq!(SlugError::try_map_source(StringError::BadFirstChar), None);
        assert_eq!(
            SlugError::try_map_source(StringError::BadHexLength { actual: 0 }),
            None
        );

        // Exercise `MapErr -> R` sealed `Implies` edge.
        let mapped: Refined<String, MapErr<super::SlugRule, SlugError>> =
            Refined::try_new(String::from(" ok1 ")).unwrap();
        let unmapped = witness_map_err_weaken(mapped);
        assert_eq!(unmapped.into_inner(), "ok1");
    }

    #[test]
    fn cross_module_weaken_and_verified_traits() {
        const HTTP: narrow_num::ActivePort = match narrow_num::ActivePort::try_new(80) {
            Ok(p) => p,
            Err(_) => panic!("80 is valid"),
        };
        const WIDE_ZERO: wide_num::WidePort = match wide_num::WidePort::try_new(0) {
            Ok(p) => p,
            Err(_) => panic!("0 is valid"),
        };
        assert_eq!(*HTTP.as_inner(), 80);
        assert_eq!(*WIDE_ZERO.as_inner(), 0);
        assert_eq!(
            narrow_num::ActivePort::try_new(0).unwrap_err(),
            NumericError::OutOfRange { value: 0 }
        );

        let p = narrow_num::ActivePort::try_from(443).unwrap();
        assert_eq!(*p.as_ref(), 443);
        assert_eq!(*p.as_refined().as_inner(), 443);
        let p2 = narrow_num::ActivePort::from_refined(p.into_refined());
        assert_eq!(p2.into_inner(), 443);

        let widened = witness_cross_module_weaken(HTTP);
        assert_eq!(*widened.as_inner(), 80);
        let widened2 = HTTP.into_wide_port();
        assert_eq!(*widened2.as_ref(), 80);
        assert_eq!(widened2.verified_clone(), widened2);
        assert!(widened2.verified_eq(&widened));
        assert_eq!(widened2.verified_cmp(&WIDE_ZERO), Ordering::Greater);
        assert_eq!(*widened2.as_refined().as_inner(), 80);
        let rebuilt_w = wide_num::WidePort::from_refined(widened2.into_refined());
        assert_eq!(rebuilt_w.into_inner(), 80);
        assert_eq!(
            *wide_num::WidePort::try_from(8080).unwrap().as_inner(),
            8080
        );
    }

    #[test]
    fn const_try_new_index_and_explicit_path() {
        const SLOT: Slot4 = match Slot4::try_new(3) {
            Ok(s) => s,
            Err(_) => panic!("3 < 4"),
        };
        const TEN: SmallTen = match SmallTen::try_new(10) {
            Ok(v) => v,
            Err(_) => panic!("10 in 1..=10"),
        };
        assert_eq!(*SLOT.as_inner(), 3);
        assert_eq!(*SLOT.as_ref(), 3);
        assert_eq!(*SLOT.as_refined().as_inner(), 3);
        assert_eq!(Slot4::from_refined(SLOT.into_refined()).into_inner(), 3);
        assert_eq!(*Slot4::try_from(0).unwrap().as_inner(), 0);
        assert_eq!(
            Slot4::try_new(4).unwrap_err(),
            crate::primitive::IndexError::OutOfRange { value: 4 }
        );

        assert_eq!(*TEN.as_inner(), 10);
        assert_eq!(*TEN.as_ref(), 10);
        assert_eq!(*TEN.as_refined().as_inner(), 10);
        assert_eq!(SmallTen::from_refined(TEN.into_refined()).into_inner(), 10);
        assert_eq!(*SmallTen::try_from(1).unwrap().as_inner(), 1);
        assert_eq!(
            SmallTen::try_new(0).unwrap_err(),
            NumericError::OutOfRange { value: 0 }
        );
    }

    #[test]
    fn numeric_total_error_and_disjunctions() {
        // BoundedNumeric (total error block).
        let bn = BoundedNumeric::try_from(42).unwrap();
        assert_eq!(*bn.as_inner(), 42);
        assert_eq!(*bn.as_ref(), 42);
        assert_eq!(*bn.as_refined().as_inner(), 42);
        assert_eq!(
            BoundedNumeric::from_refined(bn.into_refined()).into_inner(),
            42
        );
        let bn_err = BoundedNumeric::try_new(0).unwrap_err();
        assert_eq!(bn_err, BoundedNumericError::OutOfRange { value: 0 });
        assert_eq!(bn_err.to_string(), "bounded numeric value 0 out of range");

        // OutsideBand (Xor).
        let ob = OutsideBand::try_from(-5).unwrap();
        assert_eq!(*ob.as_inner(), -5);
        assert_eq!(*ob.as_ref(), -5);
        assert_eq!(*ob.as_refined().as_inner(), -5);
        assert_eq!(
            OutsideBand::from_refined(ob.into_refined()).into_inner(),
            -5
        );
        assert_eq!(
            OutsideBand::try_new(5),
            Err(NumericError::OutOfRange { value: 5 })
        );

        // PrivateAnyNum (Any 3-tuple) and BinaryBit (Or).
        let pan = PrivateAnyNum::try_from(15).unwrap();
        assert_eq!(*pan.as_inner(), 15);
        assert_eq!(*pan.as_ref(), 15);
        assert_eq!(*pan.as_refined().as_inner(), 15);
        assert_eq!(
            PrivateAnyNum::from_refined(pan.into_refined()).into_inner(),
            15
        );
        assert_eq!(
            PrivateAnyNum::try_new(5).unwrap_err(),
            [
                NumericError::OutOfRange { value: 5 },
                NumericError::OutOfRange { value: 5 },
                NumericError::OutOfRange { value: 5 },
            ]
        );

        let bit = BinaryBit::try_from(1).unwrap();
        assert_eq!(*bit.as_inner(), 1);
        assert_eq!(*bit.as_ref(), 1);
        assert_eq!(*bit.as_refined().as_inner(), 1);
        assert_eq!(BinaryBit::from_refined(bit.into_refined()).into_inner(), 1);
        assert_eq!(
            BinaryBit::try_new(2).unwrap_err(),
            [
                NumericError::OutOfRange { value: 2 },
                NumericError::OutOfRange { value: 2 }
            ]
        );
    }

    #[test]
    fn transformers_and_collections() {
        // CaseTag (`pub(in ...)` + AsciiLowercase + All).
        let ct = CaseTag::try_from(String::from("Ab-1")).unwrap();
        assert_eq!(ct.as_inner(), "ab-1");
        assert_eq!(ct.as_ref(), "ab-1");
        assert_eq!(ct.as_refined().as_inner(), "ab-1");
        assert_eq!(
            CaseTag::from_refined(ct.into_refined()).into_inner(),
            "ab-1"
        );
        assert_eq!(
            CaseTag::try_new(String::from("1a")).unwrap_err(),
            StringError::BadFirstChar
        );

        // UpperWord (AsciiUppercase + LenBytes + CharExcept + AsciiGraphic/AsciiDigit).
        let uw = UpperWord::try_from(String::from("hi")).unwrap();
        assert_eq!(uw.as_inner(), "HI");
        assert_eq!(uw.as_ref(), "HI");
        assert_eq!(uw.as_refined().as_inner(), "HI");
        assert_eq!(
            UpperWord::from_refined(uw.into_refined()).into_inner(),
            "HI"
        );
        assert_eq!(
            UpperWord::try_new(String::from("hi2")).unwrap_err(),
            StringError::BadChar { offset: 2 }
        );

        // BoundedVec (AndLift) and LiftedPairVec (AllLift).
        let bv = BoundedVec::try_from(vec![1, 2]).unwrap();
        assert_eq!(bv.as_inner(), &[1, 2]);
        assert_eq!(bv.as_ref(), &vec![1, 2]);
        assert_eq!(bv.as_refined().as_inner(), &[1, 2]);
        assert_eq!(
            BoundedVec::from_refined(bv.into_refined()).into_inner(),
            vec![1, 2]
        );
        assert_eq!(
            BoundedVec::try_new(vec![1]).unwrap_err(),
            CollectionError::LenOutOfRange { actual: 1 }
        );

        let lv = LiftedPairVec::try_from(vec![1, 2, 3]).unwrap();
        assert_eq!(lv.as_inner(), &[1, 2, 3]);
        assert_eq!(lv.as_ref(), &vec![1, 2, 3]);
        assert_eq!(lv.as_refined().as_inner(), &[1, 2, 3]);
        assert_eq!(
            LiftedPairVec::from_refined(lv.into_refined()).into_inner(),
            vec![1, 2, 3]
        );
        assert_eq!(
            LiftedPairVec::try_new(vec![]).unwrap_err(),
            CollectionError::LenOutOfRange { actual: 0 }
        );
    }

    #[test]
    fn tier2_aliases_and_custom_try_weaken() {
        // Tier 2: PosAlias + EvenInt + MultFourInt (`try_weaken`).
        let pos = PosAlias::try_from(7).unwrap();
        assert_eq!(*pos.as_inner(), 7);
        assert_eq!(*pos.as_ref(), 7);
        assert_eq!(*pos.as_refined().as_inner(), 7);
        let pos2 = PosAlias::from_refined(pos.into_refined());
        assert_eq!(witness_tier2_positive_alias(pos2), 7);
        assert_eq!(
            PosAlias::try_new(0).unwrap_err(),
            NumericError::OutOfRange { value: 0 }
        );

        let m4 = MultFourInt::try_from(8).unwrap();
        assert_eq!(*m4.as_inner(), 8);
        assert_eq!(*m4.as_ref(), 8);
        assert_eq!(*m4.as_refined().as_inner(), 8);
        let m4_rebuilt = MultFourInt::from_refined(m4.into_refined());
        let ev1 = witness_custom_try_weaken_always_ok(m4_rebuilt).unwrap();
        let ev2 = m4.try_into_even().unwrap();
        assert_eq!(*ev1.as_inner(), 8);
        assert_eq!(*ev2.as_ref(), 8);
        assert_eq!(*ev2.as_refined().as_inner(), 8);
        assert_eq!(EvenInt::from_refined(ev2.into_refined()).into_inner(), 8);
        assert_eq!(EvenInt::try_from(3), Err(DivError::NotDivisible));
        assert_eq!(MultFourInt::try_new(2), Err(DivError::NotDivisible));

        // Positive control for tuple/struct payload wildcards and parenthesized
        // explicit residuals in `unreachable`.
        let nz = NonZeroTupleInt::try_from(9).unwrap();
        assert_eq!(*nz.as_inner(), 9);
        assert_eq!(*nz.as_ref(), 9);
        assert_eq!(*nz.as_refined().as_inner(), 9);
        assert_eq!(
            NonZeroTupleInt::from_refined(nz.into_refined()).into_inner(),
            9
        );
        let nz_err = NonZeroTupleInt::try_new(0).unwrap_err();
        assert_eq!(nz_err, NonZeroTupleError::Zero);
        assert_eq!(nz_err.to_string(), "value must be non-zero");
        assert_eq!(TupleErr::Bad.to_string(), "tuple residual check failed");
        assert_eq!(
            NonZeroTupleError::try_map_source(TupleErr::Pair(1, 2)),
            None
        );
        assert_eq!(
            NonZeroTupleError::try_map_source(TupleErr::Labeled { code: 1, detail: 2 }),
            None
        );
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn emitted_refinement_proptest_strategies_generate_valid_witnesses() {
        use proptest::arbitrary::{Arbitrary, any};
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        fn draw<T: Arbitrary + core::fmt::Debug>(runner: &mut TestRunner) -> T {
            any::<T>()
                .new_tree(runner)
                .expect("strategy value")
                .current()
        }

        let mut runner = TestRunner::default();
        let wp = draw::<wide_num::WidePort>(&mut runner);
        assert_eq!(wide_num::WidePort::try_new(*wp.as_inner()), Ok(wp));
        let ap = draw::<narrow_num::ActivePort>(&mut runner);
        assert_eq!(narrow_num::ActivePort::try_new(*ap.as_inner()), Ok(ap));
        let s4 = draw::<Slot4>(&mut runner);
        assert_eq!(Slot4::try_new(*s4.as_inner()), Ok(s4));
        let st = draw::<SmallTen>(&mut runner);
        assert_eq!(SmallTen::try_new(*st.as_inner()), Ok(st));
        let bn = draw::<BoundedNumeric>(&mut runner);
        assert_eq!(BoundedNumeric::try_new(*bn.as_inner()), Ok(bn));
        let ob = draw::<OutsideBand>(&mut runner);
        assert_eq!(OutsideBand::try_new(*ob.as_inner()), Ok(ob));
        let ct = draw::<CaseTag>(&mut runner);
        assert_eq!(CaseTag::try_new(ct.as_inner().clone()), Ok(ct));
        let pan = draw::<PrivateAnyNum>(&mut runner);
        assert_eq!(PrivateAnyNum::try_new(*pan.as_inner()), Ok(pan));
        let bit = draw::<BinaryBit>(&mut runner);
        assert_eq!(BinaryBit::try_new(*bit.as_inner()), Ok(bit));
        let bv = draw::<BoundedVec>(&mut runner);
        assert_eq!(BoundedVec::try_new(bv.as_inner().clone()), Ok(bv));
        let lv = draw::<LiftedPairVec>(&mut runner);
        assert_eq!(LiftedPairVec::try_new(lv.as_inner().clone()), Ok(lv));
        let pa = draw::<PosAlias>(&mut runner);
        assert_eq!(PosAlias::try_new(*pa.as_inner()), Ok(pa));
    }
}
