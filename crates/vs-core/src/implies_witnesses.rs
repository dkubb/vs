//! Layer 1 proof and runtime witnesses for `L1-05` (`implies`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

use crate::composition::{And, AndLift};
use crate::kernel::carrier::Refined;
use crate::kernel::traits::VerifiedClone;
#[cfg(verus_only)]
use crate::kernel::traits::{Model, SpecRule};
use crate::primitive::collection::{
    AllItems, AndCollection, CollectionError, CollectionLenLift, LenItems,
};
use crate::primitive::duration::{DurationAtLeast, DurationAtMost, DurationInRange};
use crate::primitive::map::{AllKeys, AllValues, LenEntries};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, NotEqualTo, Positive,
    Within,
};
use crate::primitive::string::{EachChar, IdentChar, LenBytes, LenChars, NonEmpty, StringError};
use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::time::Duration;
use vstd::prelude::*;

type AtMostNegOne = AtMost<-1>;
type GreaterThanI128Min = GreaterThan<{ i128::MIN }>;
type LessThanI128Max = LessThan<{ i128::MAX }>;
type AtLeastI128Min = AtLeast<{ i128::MIN }>;
type AtMostI128Max = AtMost<{ i128::MAX }>;

type NumericRangeOut = (
    Refined<i32, Within<0, 100>>,
    Refined<i32, AtLeast<5>>,
    Refined<i32, AtMost<20>>,
    Refined<i32, GreaterThan<5>>,
    Refined<i32, LessThan<20>>,
);

type WithinProjectionOut = (
    Refined<i32, AtLeast<10>>,
    Refined<i32, AtMost<20>>,
    Refined<i32, GreaterThan<9>>,
    Refined<i32, LessThan<21>>,
    Refined<i32, NonZero>,
);

type CrossShapeOut = (
    Refined<i32, AtLeast<1>>,
    Refined<i32, AtMostNegOne>,
    Refined<i32, Positive>,
    Refined<i32, Negative>,
    Refined<i128, AtLeastI128Min>,
    Refined<i128, AtMostI128Max>,
);

type ExclusionEqualOut = (
    Refined<i32, NonZero>,
    Refined<i32, NonZero>,
    Refined<i32, NonZero>,
    Refined<i32, NonZero>,
    Refined<i32, Within<0, 10>>,
    Refined<i32, AtLeast<5>>,
    Refined<i32, AtMost<5>>,
    Refined<i32, GreaterThan<4>>,
    Refined<i32, LessThan<6>>,
    Refined<i32, NotEqualTo<0>>,
);

type StringTransformerOut<'src> = (
    Refined<String, LenChars<1, 10>>,
    Refined<String, NonEmpty>,
    Refined<&'src str, LenBytes<1, 16>>,
    Refined<&'src str, NonEmpty>,
    Refined<&'src str, Trim<NonEmpty>>,
    Refined<String, AsciiLowercase<NonEmpty>>,
    Refined<Box<str>, AsciiUppercase<NonEmpty>>,
    Refined<Cow<'src, str>, Trim<LenChars<1, 8>>>,
);

type CollectionMapOut = (
    Refined<Vec<i32>, LenItems<1, 8>>,
    Refined<Vec<String>, AllItems<Trim<NonEmpty>>>,
    Refined<BTreeMap<i32, i32>, LenEntries<0, 8>>,
    Refined<BTreeMap<i32, i32>, AllKeys<AtLeast<1>>>,
    Refined<BTreeMap<i32, String>, AllValues<Trim<NonEmpty>>>,
);

type DurationImpliesOut = (
    Refined<Duration, DurationInRange<500, 10_000>>,
    Refined<Duration, DurationAtLeast<500>>,
    Refined<Duration, DurationAtMost<10_000>>,
    Refined<Duration, DurationAtLeast<500>>,
    Refined<Duration, DurationAtMost<10_000>>,
);

type ColTight = Refined<
    Vec<String>,
    AndCollection<LenItems<1, 4>, AllItems<Trim<LenChars<2, 6>>>, StringError>,
>;
type ColLeftWide = Refined<
    Vec<String>,
    AndCollection<LenItems<0, 8>, AllItems<Trim<LenChars<2, 6>>>, StringError>,
>;
type ColBothWide =
    Refined<Vec<String>, AndCollection<LenItems<0, 8>, AllItems<Trim<NonEmpty>>, StringError>>;

type PureLiftTight = Refined<
    Vec<i32>,
    AndLift<
        LenItems<1, 4>,
        CollectionLenLift,
        LenItems<2, 3>,
        CollectionLenLift,
        CollectionError<Infallible>,
    >,
>;
type PureLiftWide = Refined<
    Vec<i32>,
    AndLift<
        LenItems<0, 10>,
        CollectionLenLift,
        LenItems<1, 5>,
        CollectionLenLift,
        CollectionError<Infallible>,
    >,
>;

type AndProjectionOut = (
    Refined<i32, And<Within<0, 100>, AtLeast<10>>>,
    Refined<String, And<LenChars<1, 16>, EachChar<IdentChar>>>,
    Refined<String, Trim<NonEmpty>>,
    Refined<String, LenChars<2, 6>>,
    Refined<String, And<Trim<NonEmpty>, NonEmpty>>,
    Refined<Vec<String>, LenItems<1, 4>>,
    Refined<Vec<String>, AllItems<Trim<LenChars<2, 6>>>>,
    ColBothWide,
    PureLiftWide,
);

verus! {

/// Proof + exec witness: numeric range narrowings preserve value and target
/// carried invariants across `i32`.
pub fn witness_numeric_range_narrowings(
    within_in: Refined<i32, Within<10, 20>>,
    at_least_in: Refined<i32, AtLeast<10>>,
    at_most_in: Refined<i32, AtMost<10>>,
    greater_in: Refined<i32, GreaterThan<10>>,
    less_in: Refined<i32, LessThan<10>>,
) -> (out: NumericRangeOut)
    ensures
        out.0.model() == within_in.model(),
        out.1.model() == at_least_in.model(),
        out.2.model() == at_most_in.model(),
        out.3.model() == greater_in.model(),
        out.4.model() == less_in.model(),
        0 <= out.0.model() <= 100,
        5 <= out.1.model(),
        out.2.model() <= 20,
        5 < out.3.model(),
        out.4.model() < 20,
{
    let r0: Refined<i32, Within<0, 100>> = within_in.weaken();
    let r1: Refined<i32, AtLeast<5>> = at_least_in.weaken();
    let r2: Refined<i32, AtMost<20>> = at_most_in.weaken();
    let r3: Refined<i32, GreaterThan<5>> = greater_in.weaken();
    let r4: Refined<i32, LessThan<20>> = less_in.weaken();
    (r0, r1, r2, r3, r4)
}

/// Proof + exec witness: `Within` projections to `AtLeast`, `AtMost`,
/// `GreaterThan`, `LessThan`, and `NotEqualTo` (`NonZero`).
pub fn witness_within_projections(within_in: Refined<i32, Within<10, 20>>) -> (out:
    WithinProjectionOut)
    ensures
        out.0.model() == within_in.model(),
        out.1.model() == within_in.model(),
        out.2.model() == within_in.model(),
        out.3.model() == within_in.model(),
        out.4.model() == within_in.model(),
        out.4.model() != 0,
{
    let at_least_out: Refined<i32, AtLeast<10>> = within_in.weaken();
    let at_most_out: Refined<i32, AtMost<20>> = within_in.weaken();
    let greater_out: Refined<i32, GreaterThan<9>> = within_in.weaken();
    let less_out: Refined<i32, LessThan<21>> = within_in.weaken();
    let nonzero_out: Refined<i32, NonZero> = within_in.weaken();
    (at_least_out, at_most_out, greater_out, less_out, nonzero_out)
}

/// Proof + exec witness: cross-shape numeric narrowings (`GreaterThan -> AtLeast`,
/// `LessThan -> AtMost`, `AtLeast -> GreaterThan`, `AtMost -> LessThan`),
/// including `Positive -> AtLeast<1>`, `Negative -> AtMost<-1>`, and `i128`
/// extremal-bound overflow/underflow safety.
pub fn witness_cross_shape_numeric(
    pos: Refined<i32, Positive>,
    neg: Refined<i32, Negative>,
    ge1: Refined<i32, AtLeast<1>>,
    le_neg1: Refined<i32, AtMostNegOne>,
    gt_min: Refined<i128, GreaterThanI128Min>,
    lt_max: Refined<i128, LessThanI128Max>,
) -> (out: CrossShapeOut)
    ensures
        out.0.model() == pos.model() && out.0.model() >= 1,
        out.1.model() == neg.model() && out.1.model() <= -1,
        out.2.model() == ge1.model() && out.2.model() > 0,
        out.3.model() == le_neg1.model() && out.3.model() < 0,
        out.4.model() == gt_min.model(),
        out.5.model() == lt_max.model(),
{
    (pos.weaken(), neg.weaken(), ge1.weaken(), le_neg1.weaken(), gt_min.weaken(), lt_max.weaken())
}

/// Proof + exec witness: sign/bound-to-`NonZero` and `EqualTo` edges.
pub fn witness_exclusion_and_equal_edges(
    pos: Refined<i32, Positive>,
    neg: Refined<i32, Negative>,
    ge1: Refined<i32, AtLeast<1>>,
    le_neg1: Refined<i32, AtMostNegOne>,
    eq5: Refined<i32, EqualTo<5>>,
) -> (out: ExclusionEqualOut)
    ensures
        out.0.model() == pos.model() && out.0.model() != 0,
        out.1.model() == neg.model() && out.1.model() != 0,
        out.2.model() == ge1.model() && out.2.model() != 0,
        out.3.model() == le_neg1.model() && out.3.model() != 0,
        out.4.model() == 5,
        out.5.model() == 5,
        out.6.model() == 5,
        out.7.model() == 5,
        out.8.model() == 5,
        out.9.model() == 5,
{
    (
        pos.weaken(),
        neg.weaken(),
        ge1.weaken(),
        le_neg1.weaken(),
        eq5.weaken(),
        eq5.weaken(),
        eq5.weaken(),
        eq5.weaken(),
        eq5.weaken(),
        eq5.weaken(),
    )
}

/// Proof + exec witness: string length narrowings, `LenChars`/`LenBytes -> NonEmpty`,
/// and transformer congruence (`Trim`, `AsciiLowercase`, `AsciiUppercase`)
/// across owned and borrowed carriers (`VS-CORE-04`).
pub fn witness_string_and_transformer_implies<'src>(
    chars: Refined<String, LenChars<2, 5>>,
    bytes: Refined<&'src str, LenBytes<1, 8>>,
    trimmed: Refined<&'src str, Trim<LenChars<2, 5>>>,
    lower: Refined<String, AsciiLowercase<LenChars<2, 5>>>,
    upper: Refined<Box<str>, AsciiUppercase<LenChars<2, 5>>>,
    cow_trimmed: Refined<Cow<'src, str>, Trim<LenChars<1, 4>>>,
) -> (out: StringTransformerOut<'src>)
    ensures
        out.0.model() == chars.model(),
        out.1.model() == chars.model() && out.1.model().len() > 0,
        out.2.model() == bytes.model(),
        out.3.model() == bytes.model() && out.3.model().len() > 0,
        out.4.model() == trimmed.model(),
        out.5.model() == lower.model(),
        out.6.model() == upper.model(),
        out.7.model() == cow_trimmed.model(),
{
    let c2: Refined<String, LenChars<1, 10>> = chars.verified_clone().weaken();
    let c_ne: Refined<String, NonEmpty> = chars.weaken();
    let b2: Refined<&'src str, LenBytes<1, 16>> = bytes.weaken();
    let b_ne: Refined<&'src str, NonEmpty> = bytes.weaken();
    let t_ne: Refined<&'src str, Trim<NonEmpty>> = trimmed.weaken();
    let l_ne: Refined<String, AsciiLowercase<NonEmpty>> = lower.weaken();
    let u_ne: Refined<Box<str>, AsciiUppercase<NonEmpty>> = upper.weaken();
    let cow_w: Refined<Cow<'src, str>, Trim<LenChars<1, 8>>> = cow_trimmed.weaken();
    (c2, c_ne, b2, b_ne, t_ne, l_ne, u_ne, cow_w)
}

/// Proof + exec witness: collection (`LenItems`, `AllItems<Trim<_>>`) and map
/// (`LenEntries`, `AllKeys`, `AllValues`) edges.
pub fn witness_collection_map_implies(
    v_len: Refined<Vec<i32>, LenItems<2, 4>>,
    v_trim: Refined<Vec<String>, AllItems<Trim<LenChars<2, 5>>>>,
    m_len: Refined<BTreeMap<i32, i32>, LenEntries<1, 3>>,
    m_keys: Refined<BTreeMap<i32, i32>, AllKeys<Positive>>,
    m_vals: Refined<BTreeMap<i32, String>, AllValues<Trim<LenChars<1, 4>>>>,
) -> (out: CollectionMapOut)
    ensures
        out.0.model() == v_len.model(),
        out.1.model() == v_trim.model(),
        out.2.model() == m_len.model(),
        out.3.model() == m_keys.model(),
        out.4.model() == m_vals.model(),
{
    (v_len.weaken(), v_trim.weaken(), m_len.weaken(), m_keys.weaken(), m_vals.weaken())
}

/// Proof + exec witness: duration range and bound edges.
pub fn witness_duration_implies(
    dur_range: Refined<Duration, DurationInRange<1_000, 5_000>>,
    dur_min: Refined<Duration, DurationAtLeast<1_000>>,
    dur_max: Refined<Duration, DurationAtMost<5_000>>,
) -> (out: DurationImpliesOut)
    ensures
        out.0.model() == dur_range.model(),
        out.1.model() == dur_range.model(),
        out.2.model() == dur_range.model(),
        out.3.model() == dur_min.model(),
        out.4.model() == dur_max.model(),
{
    (dur_range.weaken(), dur_range.weaken(), dur_range.weaken(), dur_min.weaken(), dur_max.weaken())
}

/// Proof + exec witness: pure `And` congruence, unconditional `project_left`
/// and `project_right` (including canonicalising `And<Trim<NonEmpty>, LenChars<2, 6>>`),
/// plus single-sided `weaken_left` and `weaken_right` on `And` and `AndLift`.
pub fn witness_and_and_lift_projection_and_weakening(
    num_and: Refined<i32, And<Within<10, 20>, AtLeast<15>>>,
    ident: Refined<String, And<LenChars<3, 8>, EachChar<IdentChar>>>,
    trimmed_and: Refined<String, And<Trim<NonEmpty>, LenChars<2, 6>>>,
    col: ColTight,
    pure_lift: PureLiftTight,
) -> (out: AndProjectionOut)
    ensures
        out.0.model() == num_and.model(),
        out.1.model() == ident.model(),
        out.2.model() == trimmed_and.model(),
        out.3.model() == trimmed_and.model(),
        out.4.model() == trimmed_and.model(),
        out.5.model() == col.model(),
        out.6.model() == col.model(),
        out.7.model() == col.model(),
        out.8.model() == pure_lift.model(),
{
    let w_num: Refined<i32, And<Within<0, 100>, AtLeast<10>>> = num_and.weaken();
    let w_ident: Refined<String, And<LenChars<1, 16>, EachChar<IdentChar>>> = ident.weaken_left();
    let p_left: Refined<String, Trim<NonEmpty>> = trimmed_and.verified_clone().project_left();
    let p_right: Refined<String, LenChars<2, 6>> = trimmed_and.verified_clone().project_right();
    let w_right: Refined<String, And<Trim<NonEmpty>, NonEmpty>> = trimmed_and.weaken_right();

    let col_left: Refined<Vec<String>, LenItems<1, 4>> = col.verified_clone().project_left();
    let col_right: Refined<Vec<String>, AllItems<Trim<LenChars<2, 6>>>> =
        col.verified_clone().project_right();
    let col_left_wide: ColLeftWide = col.weaken_left();
    let col_both_wide: ColBothWide = col_left_wide.weaken_right();

    let lift_wide: PureLiftWide = pure_lift.weaken();

    (w_num, w_ident, p_left, p_right, w_right, col_left, col_right, col_both_wide, lift_wide)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{
        ColTight, PureLiftTight, witness_and_and_lift_projection_and_weakening,
        witness_collection_map_implies, witness_cross_shape_numeric, witness_duration_implies,
        witness_exclusion_and_equal_edges, witness_numeric_range_narrowings,
        witness_string_and_transformer_implies, witness_within_projections,
    };
    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::primitive::collection::{AllItems, LenItems};
    use crate::primitive::duration::{DurationAtLeast, DurationAtMost, DurationInRange};
    use crate::primitive::map::{AllKeys, AllValues, LenEntries};
    use crate::primitive::numeric::{
        AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, Positive, Within,
    };
    use crate::primitive::string::{EachChar, IdentChar, LenBytes, LenChars, NonEmpty};
    use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
    use alloc::borrow::Cow;
    use alloc::boxed::Box;
    use alloc::collections::BTreeMap;
    use alloc::string::{String, ToString};
    use alloc::vec;
    use core::time::Duration;

    #[test]
    fn numeric_implies_witnesses_preserve_values() {
        let (r0, r1, r2, r3, r4) = witness_numeric_range_narrowings(
            Refined::try_new(15).expect("15 in 10..=20"),
            Refined::try_new(10).expect("10 >= 10"),
            Refined::try_new(10).expect("10 <= 10"),
            Refined::try_new(11).expect("11 > 10"),
            Refined::try_new(9).expect("9 < 10"),
        );
        assert_eq!(
            (*r0.as_inner(), *r1.as_inner(), *r2.as_inner()),
            (15, 10, 10)
        );
        assert_eq!((*r3.as_inner(), *r4.as_inner()), (11, 9));

        let (at_least_out, at_most_out, greater_out, less_out, nonzero_out) =
            witness_within_projections(Refined::try_new(12).expect("12 in 10..=20"));
        assert_eq!(
            (
                *at_least_out.as_inner(),
                *at_most_out.as_inner(),
                *greater_out.as_inner(),
                *less_out.as_inner(),
                *nonzero_out.as_inner(),
            ),
            (12, 12, 12, 12, 12)
        );

        let (c0, c1, c2, c3, c4, c5) = witness_cross_shape_numeric(
            Refined::<i32, Positive>::try_new(1).expect("1 > 0"),
            Refined::<i32, Negative>::try_new(-1).expect("-1 < 0"),
            Refined::<i32, AtLeast<1>>::try_new(1).expect("1 >= 1"),
            Refined::<i32, AtMost<-1>>::try_new(-1).expect("-1 <= -1"),
            Refined::<i128, GreaterThan<{ i128::MIN }>>::try_new(i128::MIN + 1)
                .expect("MIN + 1 > MIN"),
            Refined::<i128, LessThan<{ i128::MAX }>>::try_new(i128::MAX - 1)
                .expect("MAX - 1 < MAX"),
        );
        assert_eq!(
            (
                *c0.as_inner(),
                *c1.as_inner(),
                *c2.as_inner(),
                *c3.as_inner()
            ),
            (1, -1, 1, -1)
        );
        assert_eq!(
            (*c4.as_inner(), *c5.as_inner()),
            (i128::MIN + 1, i128::MAX - 1)
        );

        let ex = witness_exclusion_and_equal_edges(
            Refined::<i32, Positive>::try_new(3).expect("3 > 0"),
            Refined::<i32, Negative>::try_new(-3).expect("-3 < 0"),
            Refined::<i32, AtLeast<1>>::try_new(2).expect("2 >= 1"),
            Refined::<i32, AtMost<-1>>::try_new(-2).expect("-2 <= -1"),
            Refined::<i32, EqualTo<5>>::try_new(5).expect("5 == 5"),
        );
        assert_eq!(
            (
                *ex.0.as_inner(),
                *ex.1.as_inner(),
                *ex.2.as_inner(),
                *ex.3.as_inner()
            ),
            (3, -3, 2, -2)
        );
        assert_eq!(
            (
                *ex.4.as_inner(),
                *ex.5.as_inner(),
                *ex.6.as_inner(),
                *ex.7.as_inner(),
                *ex.8.as_inner(),
                *ex.9.as_inner(),
            ),
            (5, 5, 5, 5, 5, 5)
        );
    }

    #[test]
    fn string_and_transformer_implies_witnesses() {
        let local = "  hi  ".to_string();
        let (c2, c_ne, b2, b_ne, t_ne, l_ne, u_ne, cow_w) = witness_string_and_transformer_implies(
            Refined::<_, LenChars<2, 5>>::try_new("abc".to_string()).expect("len 3"),
            Refined::<_, LenBytes<1, 8>>::try_new("é").expect("2 bytes"),
            Refined::<_, Trim<LenChars<2, 5>>>::try_new(local.as_str()).expect("trimmed hi"),
            Refined::<_, AsciiLowercase<LenChars<2, 5>>>::try_new("AbC".to_string())
                .expect("lower"),
            Refined::<_, AsciiUppercase<LenChars<2, 5>>>::try_new(Box::from("AbC")).expect("upper"),
            Refined::<_, Trim<LenChars<1, 4>>>::try_new(Cow::Borrowed(" ok ")).expect("cow"),
        );
        assert_eq!(c2.as_inner(), "abc");
        assert_eq!(c_ne.as_inner(), "abc");
        assert_eq!(*b2.as_inner(), "é");
        assert_eq!(*b_ne.as_inner(), "é");
        assert_eq!(*t_ne.as_inner(), "hi");
        assert_eq!(l_ne.as_inner(), "abc");
        assert_eq!(&**u_ne.as_inner(), "ABC");
        assert_eq!(cow_w.as_inner().as_ref(), "ok");

        let t_str: Refined<String, Trim<NonEmpty>> =
            Refined::<String, Trim<LenChars<1, 4>>>::try_new(" hi ".to_string())
                .expect("string trim")
                .weaken();
        assert_eq!(t_str.as_inner(), "hi");
        let t_box: Refined<Box<str>, Trim<NonEmpty>> =
            Refined::<Box<str>, Trim<LenChars<1, 4>>>::try_new(Box::from(" hi "))
                .expect("box trim")
                .weaken();
        assert_eq!(&**t_box.as_inner(), "hi");
        let l_box: Refined<Box<str>, AsciiLowercase<NonEmpty>> =
            Refined::<Box<str>, AsciiLowercase<LenChars<1, 4>>>::try_new(Box::from("HI"))
                .expect("box lower")
                .weaken();
        assert_eq!(&**l_box.as_inner(), "hi");
        let l_cow: Refined<Cow<'_, str>, AsciiLowercase<NonEmpty>> =
            Refined::<Cow<'_, str>, AsciiLowercase<LenChars<1, 4>>>::try_new(Cow::Borrowed("HI"))
                .expect("cow lower")
                .weaken();
        assert_eq!(l_cow.as_inner().as_ref(), "hi");
        let u_str: Refined<String, AsciiUppercase<NonEmpty>> =
            Refined::<String, AsciiUppercase<LenChars<1, 4>>>::try_new("hi".to_string())
                .expect("string upper")
                .weaken();
        assert_eq!(u_str.as_inner(), "HI");
        let u_cow: Refined<Cow<'_, str>, AsciiUppercase<NonEmpty>> =
            Refined::<Cow<'_, str>, AsciiUppercase<LenChars<1, 4>>>::try_new(Cow::Borrowed("hi"))
                .expect("cow upper")
                .weaken();
        assert_eq!(u_cow.as_inner().as_ref(), "HI");
    }

    #[test]
    fn collection_map_duration_and_and_witnesses() {
        let mut m1 = BTreeMap::new();
        m1.insert(1, 10);
        let mut m2 = BTreeMap::new();
        m2.insert(2, 20);
        let mut m3 = BTreeMap::new();
        m3.insert(1, "  ok  ".to_string());

        let cm = witness_collection_map_implies(
            Refined::<_, LenItems<2, 4>>::try_new(vec![1, 2]).expect("len 2"),
            Refined::<_, AllItems<Trim<LenChars<2, 5>>>>::try_new(vec![
                " ab ".to_string(),
                "\tcd\n".to_string(),
            ])
            .expect("all items trimmed"),
            Refined::<_, LenEntries<1, 3>>::try_new(m1).expect("1 entry"),
            Refined::<_, AllKeys<Positive>>::try_new(m2).expect("pos keys"),
            Refined::<_, AllValues<Trim<LenChars<1, 4>>>>::try_new(m3).expect("trimmed vals"),
        );
        assert_eq!(cm.0.as_inner(), &[1, 2]);
        assert_eq!(cm.1.as_inner(), &["ab".to_string(), "cd".to_string()]);
        assert_eq!(cm.2.as_inner().len(), 1);
        assert_eq!(cm.3.as_inner().get(&2), Some(&20));
        assert_eq!(cm.4.as_inner().get(&1).map(String::as_str), Some("ok"));

        let dur = witness_duration_implies(
            Refined::<_, DurationInRange<1_000, 5_000>>::try_new(Duration::from_nanos(2_500))
                .expect("duration in range"),
            Refined::<_, DurationAtLeast<1_000>>::try_new(Duration::from_nanos(2_500))
                .expect("duration >= 1000"),
            Refined::<_, DurationAtMost<5_000>>::try_new(Duration::from_nanos(2_500))
                .expect("duration <= 5000"),
        );
        assert_eq!(dur.0.as_inner().as_nanos(), 2_500);
        assert_eq!(dur.1.as_inner().as_nanos(), 2_500);
        assert_eq!(dur.2.as_inner().as_nanos(), 2_500);
        assert_eq!(dur.3.as_inner().as_nanos(), 2_500);
        assert_eq!(dur.4.as_inner().as_nanos(), 2_500);

        let and_res = witness_and_and_lift_projection_and_weakening(
            Refined::<i32, And<Within<10, 20>, AtLeast<15>>>::try_new(18).expect("18"),
            Refined::<_, And<LenChars<3, 8>, EachChar<IdentChar>>>::try_new("foo_1".to_string())
                .expect("ident"),
            Refined::<_, And<Trim<NonEmpty>, LenChars<2, 6>>>::try_new("  ab  ".to_string())
                .expect("trimmed"),
            ColTight::try_new(vec![" hi ".to_string()]).expect("col"),
            PureLiftTight::try_new(vec![1, 2]).expect("pure lift"),
        );
        assert_eq!(*and_res.0.as_inner(), 18);
        assert_eq!(and_res.1.as_inner(), "foo_1");
        assert_eq!(and_res.2.as_inner(), "ab");
        assert_eq!(and_res.3.as_inner(), "ab");
        assert_eq!(and_res.4.as_inner(), "ab");
        assert_eq!(and_res.5.as_inner(), &["hi".to_string()]);
        assert_eq!(and_res.6.as_inner(), &["hi".to_string()]);
        assert_eq!(and_res.7.as_inner(), &["hi".to_string()]);
        assert_eq!(and_res.8.as_inner(), &[1, 2]);
    }
}
