//! Layer 1 proof and runtime witnesses for `L1-02` (`primitive::string` and
//! `transform`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

use crate::composition::And;
#[cfg(verus_only)]
use crate::composition::lemma_and_whole_pipeline_idempotent;
use crate::kernel::carrier::Refined;
use crate::kernel::traits::{Check, VerifiedOrd};
#[cfg(verus_only)]
use crate::kernel::traits::{Model, SpecRule};
use crate::primitive::collection::{AllItems, CollectionError};
#[cfg(all(feature = "hex", verus_only))]
use crate::primitive::string::HexFixedNormalized;
#[cfg(verus_only)]
use crate::primitive::string::{
    Ascii, BoundedLine, EachChar, FirstChar, IdentStart, lemma_ascii_bytes_eq_chars, spec_str_lt,
};
use crate::primitive::string::{LenChars, NonEmpty, StringError};
use crate::transform::Trim;
#[cfg(verus_only)]
use crate::transform::{
    AsciiLowercase as AsciiLowercaseRule, AsciiUppercase as AsciiUppercaseRule,
    PreservesAsciiLowercase, PreservesAsciiUppercase, PreservesTrimmed, StableUnderAsciiLowercase,
    StableUnderAsciiUppercase, StableUnderTrim, spec_ascii_lowercase, spec_ascii_uppercase,
    spec_is_ascii_lowercase, spec_is_ascii_uppercase, spec_is_trimmed, spec_trim,
};
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

/// Production `SPIKE-02` re-run witness: production `Trim<NonEmpty>` over
/// `String` satisfies canonicalisation, carried fixed-point idempotence, and
/// exact error projection.
pub proof fn lemma_prod_trim_string_canonicalises_and_idempotent(raw: Seq<char>)
    ensures
        <Trim<NonEmpty> as SpecRule<String>>::rule_wf(),
        <Trim<NonEmpty> as SpecRule<String>>::spec_admits(raw) ==> (<Trim<NonEmpty> as SpecRule<
            String,
        >>::spec_carried(<Trim<NonEmpty> as SpecRule<String>>::spec_canon(raw)) && <Trim<
            NonEmpty,
        > as SpecRule<String>>::spec_canon(<Trim<NonEmpty> as SpecRule<String>>::spec_canon(raw))
            == <Trim<NonEmpty> as SpecRule<String>>::spec_canon(raw)),
{
    if <Trim<NonEmpty> as SpecRule<String>>::spec_admits(raw) {
        <Trim<NonEmpty> as SpecRule<String>>::lemma_canon_carried(raw);
        let canon = <Trim<NonEmpty> as SpecRule<String>>::spec_canon(raw);
        <Trim<NonEmpty> as SpecRule<String>>::lemma_carried_idempotent(canon);
    }
}

/// Production `SPIKE-02` combined deep-model witness:
/// `AllItems<Trim<NonEmpty>>` over `Vec<String>` (`Seq<Seq<char>>`).
pub proof fn lemma_prod_all_items_trim_deep_model(raw: Seq<Seq<char>>)
    ensures
        <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::rule_wf(),
        <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw) ==> (<AllItems<
            Trim<NonEmpty>,
        > as SpecRule<Vec<String>>>::spec_carried(
            <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw),
        ) && <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_canon(
            <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw),
        ) == <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw)),
{
    if <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw) {
        <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::lemma_canon_carried(raw);
        let canon = <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw);
        <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::lemma_carried_idempotent(canon);
    }
}

/// Positive-control proof witness: `And<Trim<NonEmpty>, LenChars<3, 3>>` is
/// whole-pipeline idempotent over `String`.
pub proof fn lemma_prod_trim_then_len_chars_idempotent(raw: Seq<char>)
    requires
        <And<Trim<NonEmpty>, LenChars<3, 3>> as SpecRule<String>>::spec_admits(raw),
    ensures
        <And<Trim<NonEmpty>, LenChars<3, 3>> as SpecRule<String>>::spec_carried(
            <And<Trim<NonEmpty>, LenChars<3, 3>> as SpecRule<String>>::spec_canon(raw),
        ),
        <And<Trim<NonEmpty>, LenChars<3, 3>> as SpecRule<String>>::spec_canon(
            <And<Trim<NonEmpty>, LenChars<3, 3>> as SpecRule<String>>::spec_canon(raw),
        ) == <And<Trim<NonEmpty>, LenChars<3, 3>> as SpecRule<String>>::spec_canon(raw),
{
    lemma_and_whole_pipeline_idempotent::<String, StringError, Trim<NonEmpty>, LenChars<3, 3>>(raw);
}

/// Stacked transformer proof witness: `Trim<AsciiLowercase<NonEmpty>>` carries
/// both `spec_is_trimmed` and `spec_is_ascii_lowercase`.
pub proof fn lemma_prod_trim_ascii_lowercase_stacked(raw: Seq<char>)
    requires
        <Trim<AsciiLowercaseRule<NonEmpty>> as SpecRule<String>>::spec_admits(raw),
    ensures
        spec_is_trimmed(<Trim<AsciiLowercaseRule<NonEmpty>> as SpecRule<String>>::spec_canon(raw)),
        spec_is_ascii_lowercase(
            <Trim<AsciiLowercaseRule<NonEmpty>> as SpecRule<String>>::spec_canon(raw),
        ),
{
    <Trim<AsciiLowercaseRule<NonEmpty>> as SpecRule<String>>::lemma_canon_carried(raw);
}

/// Broadcast `lemma_ascii_bytes_eq_chars` proof witness connecting `EachChar<Ascii>`
/// to `s.spec_bytes().len() == s@.len()`.
pub proof fn lemma_prod_ascii_bytes_eq_chars_witness(s: &str)
    requires
        <EachChar<Ascii> as SpecRule<&str>>::spec_carried(s@),
    ensures
        s.spec_bytes().len() == s@.len(),
{
    broadcast use lemma_ascii_bytes_eq_chars;

    assert(forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i] as u32) <= 0x7f);
}

/// Non-`'static` borrowed string proof witness (`VS-CORE-04`).
pub fn witness_non_static_borrowed<'src>(raw: &'src str) -> (res: Result<
    Refined<&'src str, And<Trim<NonEmpty>, LenChars<1, 8>>>,
    StringError,
>)
    ensures
        res.is_ok() <==> (spec_trim(raw@).len() >= 1 && spec_trim(raw@).len() <= 8),
        match res {
            Ok(refined) => refined.model() == spec_trim(raw@) && spec_is_trimmed(refined.model()),
            Err(_) => true,
        },
{
    Refined::<&'src str, And<Trim<NonEmpty>, LenChars<1, 8>>>::try_new(raw)
}

/// Refined `Vec<String>` type alias for the production `SPIKE-02` exec witness.
pub type ProdAllItemsTrim = Refined<Vec<String>, AllItems<Trim<NonEmpty>>>;

/// Production `SPIKE-02` exec witness: `Refined<Vec<String>, AllItems<Trim<NonEmpty>>>`.
pub fn witness_prod_all_items_trim(raw: Vec<String>) -> (res: Result<
    ProdAllItemsTrim,
    CollectionError<StringError>,
>)
    ensures
        res.is_ok() <==> (forall|i: int|
            0 <= i < raw@.len() ==> spec_trim(#[trigger] raw@[i]@).len() > 0),
        match res {
            Ok(refined) => {
                refined.model().len() == raw@.len() && (forall|i: int|
                    0 <= i < refined.model().len() ==> #[trigger] refined.model()[i] == spec_trim(
                        raw@[i]@,
                    ) && spec_is_trimmed(refined.model()[i]) && refined.model()[i].len() > 0)
            },
            Err(_) => true,
        },
{
    let ghost raw_model = raw.model();
    proof {
        assert(raw_model.len() == raw@.len());
        assert forall|i: int| 0 <= i < raw@.len() implies #[trigger] raw_model[i] == raw@[i]@ by {};
    }
    let res = Refined::<Vec<String>, AllItems<Trim<NonEmpty>>>::try_new(raw);
    proof {
        assert(<AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::rule_wf());
        assert(res.is_ok() <==> <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_admits(
            raw_model,
        ));
        assert(<AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw_model) <==> (
        forall|i: int| 0 <= i < raw@.len() ==> spec_trim(#[trigger] raw@[i]@).len() > 0)) by {
            assert forall|i: int| 0 <= i < raw_model.len() implies <Trim<NonEmpty> as SpecRule<
                String,
            >>::spec_admits(raw_model[i]) <==> spec_trim(#[trigger] raw@[i]@).len() > 0 by {
                assert(raw_model[i] == raw@[i]@);
            };
        };
        if let Ok(ref refined) = res {
            assert(refined.model() == <AllItems<Trim<NonEmpty>> as SpecRule<
                Vec<String>,
            >>::spec_canon(raw_model));
            assert forall|i: int|
                0 <= i < refined.model().len() implies #[trigger] refined.model()[i] == spec_trim(
                raw@[i]@,
            ) && spec_is_trimmed(refined.model()[i]) && refined.model()[i].len() > 0 by {
                assert(raw_model[i] == raw@[i]@);
                assert(refined.model()[i] == <Trim<NonEmpty> as SpecRule<String>>::spec_canon(
                    raw_model[i],
                ));
                crate::transform::lemma_trim_is_trimmed(raw@[i]@);
            };
        }
    }
    res
}

/// Production `SPIKE-02` round-trip idempotence witness: re-refining a carried
/// `Refined<Vec<String>, AllItems<Trim<NonEmpty>>>` always succeeds with the
/// exact same deep model.
pub fn witness_prod_all_items_trim_roundtrip(v: ProdAllItemsTrim) -> (res: Result<
    ProdAllItemsTrim,
    CollectionError<StringError>,
>)
    ensures
        res.is_ok(),
        res.unwrap().model() == v.model(),
{
    let inner = v.into_inner();
    proof {
        <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::lemma_carried_admits(inner.model());
        <AllItems<Trim<NonEmpty>> as SpecRule<Vec<String>>>::lemma_carried_idempotent(
            inner.model(),
        );
    }
    Refined::<Vec<String>, AllItems<Trim<NonEmpty>>>::try_new(inner)
}

/// Proof witness exercising `Preserves*` and `StableUnder*` traits across
/// `EachChar`, `FirstChar`, `BoundedLine`, `BoundedText`, `And`, `Trim`,
/// `AsciiLowercase`, and `AsciiUppercase`.
pub proof fn lemma_prod_preserves_and_stable_witness(s: Seq<char>) {
    if <BoundedLine<80> as SpecRule<String>>::spec_admits(s) {
        <BoundedLine<80> as StableUnderAsciiLowercase<String>>::lemma_stable_under_ascii_lowercase(
            s,
        );
        <BoundedLine<80> as StableUnderAsciiUppercase<String>>::lemma_stable_under_ascii_uppercase(
            s,
        );
        assert(<BoundedLine<80> as SpecRule<String>>::spec_admits(spec_ascii_lowercase(s)));
        assert(<BoundedLine<80> as SpecRule<String>>::spec_admits(spec_ascii_uppercase(s)));
    }
    if <FirstChar<IdentStart> as SpecRule<String>>::spec_admits(s) {
        <FirstChar<IdentStart> as StableUnderTrim<String>>::lemma_stable_under_trim(s);
        assert(<FirstChar<IdentStart> as SpecRule<String>>::spec_admits(spec_trim(s)));
    }
    if spec_is_trimmed(s) && <AsciiUppercaseRule<NonEmpty> as SpecRule<String>>::spec_admits(s) {
        <AsciiUppercaseRule<NonEmpty> as PreservesTrimmed<String>>::lemma_preserves_trimmed(s);
        assert(spec_is_trimmed(<AsciiUppercaseRule<NonEmpty> as SpecRule<String>>::spec_canon(s)));
    }
    if spec_is_ascii_lowercase(s) && <Trim<NonEmpty> as SpecRule<String>>::spec_admits(s) {
        <Trim<NonEmpty> as PreservesAsciiLowercase<String>>::lemma_preserves_ascii_lowercase(s);
        assert(spec_is_ascii_lowercase(<Trim<NonEmpty> as SpecRule<String>>::spec_canon(s)));
    }
    if spec_is_ascii_uppercase(s) && <Trim<NonEmpty> as SpecRule<String>>::spec_admits(s) {
        <Trim<NonEmpty> as PreservesAsciiUppercase<String>>::lemma_preserves_ascii_uppercase(s);
        assert(spec_is_ascii_uppercase(<Trim<NonEmpty> as SpecRule<String>>::spec_canon(s)));
    }
}

/// Feature-gated hex proof witness: `HexFixedNormalized<4>` canonicalises mixed
/// case to lowercase and preserves `bytes == chars == 4`.
#[cfg(feature = "hex")]
pub proof fn lemma_prod_hex_fixed_normalized(raw: Seq<char>)
    requires
        <HexFixedNormalized<4> as SpecRule<String>>::spec_admits(raw),
    ensures
        spec_is_ascii_lowercase(<HexFixedNormalized<4> as SpecRule<String>>::spec_canon(raw)),
        <HexFixedNormalized<4> as SpecRule<String>>::spec_carried(
            <HexFixedNormalized<4> as SpecRule<String>>::spec_canon(raw),
        ),
{
    <HexFixedNormalized<4> as SpecRule<String>>::lemma_canon_carried(raw);
}

/// Custom borrowed check witness verifying `Trim<Filter<P>>`,
/// `AsciiLowercase<Filter<P>>`, and `AsciiUppercase<Filter<P>>`.
pub struct StartsWithLowerA;

impl Check<String> for StartsWithLowerA {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        raw.len() > 0 && raw[0] == 'a'
    }

    open spec fn spec_error(_raw: Seq<char>) -> crate::primitive::string::SpecStringError {
        crate::primitive::string::SpecStringError::BadFirstChar
    }

    fn check(v: &String) -> (res: Result<(), StringError>) {
        let mut iter = v.as_str().chars();
        let Some(ch) = iter.next() else {
            return Err(StringError::BadFirstChar);
        };
        if ch == 'a' {
            Ok(())
        } else {
            Err(StringError::BadFirstChar)
        }
    }
}

/// Verify `VerifiedOrd` on `Refined<String, Trim<NonEmpty>>`.
pub fn witness_refined_string_ord(
    a: &Refined<String, Trim<NonEmpty>>,
    b: &Refined<String, Trim<NonEmpty>>,
) -> (ord: core::cmp::Ordering)
    ensures
        (ord == core::cmp::Ordering::Less) <==> spec_str_lt(a.model(), b.model()),
        (ord == core::cmp::Ordering::Equal) <==> (a.model() == b.model()),
        (ord == core::cmp::Ordering::Greater) <==> spec_str_lt(b.model(), a.model()),
{
    a.verified_cmp(b)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{
        StartsWithLowerA, witness_non_static_borrowed, witness_prod_all_items_trim,
        witness_prod_all_items_trim_roundtrip, witness_refined_string_ord,
    };
    use crate::composition::{All, And, Any, Or};
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Filter, Rule, VerifiedOrd};
    use crate::primitive::collection::CollectionError;
    use crate::primitive::string::{
        Ascii, AsciiAlphabetic, AsciiAlphanumeric, AsciiDigit, AsciiGraphic, AsciiLowercase,
        AsciiUppercase, BoundedLine, BoundedText, CharEither, CharExcept, CharLiteral,
        CharPredicate, EachChar, FirstChar, IdentChar, IdentDashChar, IdentStart, LenBytes,
        LenChars, NonControl, NonEmpty, PrintableLine, PrintableMultiline, StrCarrier, StringError,
        str_cmp,
    };
    #[cfg(feature = "hex")]
    use crate::primitive::string::{
        HexChar, HexFixedAny, HexFixedLower, HexFixedNormalized, HexLowerChar,
    };
    use crate::transform::{
        AsciiLowercase as AsciiLowercaseRule, AsciiUppercase as AsciiUppercaseRule, Trim,
    };
    use alloc::borrow::Cow;
    use alloc::boxed::Box;
    use alloc::format;
    use alloc::string::{String, ToString};
    use alloc::vec;
    use core::cmp::Ordering;

    fn assert_carrier_ord<T: StrCarrier + VerifiedOrd>(lo: &T, hi: &T, expected_lo: &str) {
        assert_eq!(lo.as_str(), expected_lo);
        assert!(lo.verified_eq(lo));
        assert!(!lo.verified_eq(hi));
        assert_eq!(lo.verified_cmp(hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(lo), Ordering::Greater);
        assert_eq!(lo.verified_cmp(lo), Ordering::Equal);
    }

    fn assert_pred_samples<P: CharPredicate>(admitted: &[char], rejected: &[char]) {
        for &c in admitted {
            assert!(P::test(c));
        }
        for &c in rejected {
            assert!(!P::test(c));
        }
    }

    #[test]
    fn str_carriers_eq_ord_and_as_str() {
        let s1 = String::from("abc");
        let s2 = String::from("abd");
        assert_carrier_ord(&s1, &s2, "abc");
        assert_eq!(str_cmp("", ""), Ordering::Equal);
        assert_eq!(str_cmp("", "a"), Ordering::Less);
        assert_eq!(str_cmp("a", ""), Ordering::Greater);
        assert_eq!(str_cmp("ab", "abc"), Ordering::Less);
        assert_eq!(str_cmp("abc", "ab"), Ordering::Greater);

        assert_carrier_ord(&"alpha", &"beta", "alpha");
        assert_carrier_ord(
            &Box::<str>::from("alpha"),
            &Box::<str>::from("beta"),
            "alpha",
        );
        let c1: Cow<'_, str> = Cow::Borrowed("alpha");
        let c2: Cow<'_, str> = Cow::Owned(String::from("beta"));
        assert_carrier_ord(&c1, &c2, "alpha");
        assert_eq!(c2.as_str(), "beta");
    }

    #[test]
    fn string_error_display_covers_all_variants() {
        assert_eq!(
            format!("{}", StringError::CharCountOutOfRange { actual: 7 }),
            "character count 7 not in admissible range"
        );
        assert_eq!(
            format!("{}", StringError::ByteLenOutOfRange { actual: 9 }),
            "byte length 9 not in admissible range"
        );
        assert_eq!(format!("{}", StringError::Empty), "empty string");
        assert_eq!(
            format!("{}", StringError::BadChar { offset: 3 }),
            "character at byte offset 3 not admissible"
        );
        assert_eq!(
            format!("{}", StringError::BadFirstChar),
            "first character not admissible"
        );
        assert_eq!(
            format!("{}", StringError::BadHexLength { actual: 5 }),
            "hex string length 5 does not match expected length"
        );
    }

    #[test]
    fn ascii_and_combinator_predicates() {
        type EitherDigitX = CharEither<AsciiDigit, crate::char_literal!('x')>;
        type ExceptZero = CharExcept<AsciiDigit, crate::char_literal!('0')>;

        assert_pred_samples::<crate::char_literal!('x')>(&['x'], &['y']);
        assert_pred_samples::<CharLiteral<0x2D>>(&['-'], &['+']);
        assert_pred_samples::<EitherDigitX>(&['5', 'x'], &['y']);
        assert_pred_samples::<ExceptZero>(&['1'], &['0', 'a']);
        assert_pred_samples::<Ascii>(&['\0', '\u{7F}'], &['\u{80}']);
        assert_pred_samples::<AsciiGraphic>(&['!', '~'], &[' ', '\u{7F}']);
        assert_pred_samples::<AsciiAlphabetic>(&['A', 'Z', 'a', 'z'], &['@', '[', '{']);
        assert_pred_samples::<AsciiAlphanumeric>(
            &['0', '9', 'A', 'Z', 'a', 'z'],
            &['/', ':', '[', '{'],
        );
        assert_pred_samples::<AsciiUppercase>(&['A', 'Z'], &['@', '[']);
        assert_pred_samples::<AsciiLowercase>(&['a', 'z'], &['`', '{']);
        assert_pred_samples::<AsciiDigit>(&['0', '9'], &['/', ':']);
    }

    #[test]
    fn ident_control_printable_and_hex_predicates() {
        assert_pred_samples::<IdentChar>(
            &['0', '9', 'A', 'Z', 'a', 'z', '_'],
            &['/', ':', '[', '{', '-'],
        );
        assert_pred_samples::<IdentStart>(&['A', 'Z', 'a', 'z', '_'], &['@', '[', '{', '0']);
        assert_pred_samples::<IdentDashChar>(
            &['0', '9', 'A', 'Z', 'a', 'z', '_', '-'],
            &['/', ':', '[', '{', '!'],
        );
        assert_pred_samples::<NonControl>(
            &['\u{20}', '\u{7E}', '\u{A0}'],
            &['\u{00}', '\u{1F}', '\u{7F}', '\u{9F}'],
        );
        for c in '\u{0}'..=char::MAX {
            assert_eq!(NonControl::test(c), !c.is_control());
        }
        assert_pred_samples::<PrintableLine>(
            &['A'],
            &[
                '\n', '\u{00AD}', '\u{200B}', '\u{200C}', '\u{200D}', '\u{2060}', '\u{FEFF}',
            ],
        );
        assert_pred_samples::<PrintableMultiline>(&['\n', 'A'], &['\t', '\u{200B}']);

        #[cfg(feature = "hex")]
        {
            assert_pred_samples::<HexChar>(&['0', '9', 'A', 'F', 'a', 'f'], &['/', ':', 'G', 'g']);
            assert_pred_samples::<HexLowerChar>(&['0', '9', 'a', 'f'], &['/', ':', 'A', 'g']);
        }
    }

    #[test]
    fn validation_rules_across_all_carriers() {
        assert_eq!(
            LenChars::<1, 2>::refine(String::new()),
            Err(StringError::CharCountOutOfRange { actual: 0 })
        );
        assert_eq!(
            LenChars::<1, 2>::refine("é".to_string()),
            Ok("é".to_string())
        );
        assert_eq!(
            LenChars::<1, 2>::refine("abc".to_string()),
            Err(StringError::CharCountOutOfRange { actual: 3 })
        );
        assert_eq!(
            LenChars::<2, 3>::refine("é"),
            Err(StringError::CharCountOutOfRange { actual: 1 })
        );
        assert_eq!(
            LenChars::<1, 2>::refine(Box::<str>::from("abc")),
            Err(StringError::CharCountOutOfRange { actual: 3 })
        );
        assert_eq!(
            LenChars::<1, 2>::refine(Cow::Borrowed("ok")),
            Ok(Cow::Borrowed("ok"))
        );

        assert_eq!(
            LenBytes::<2, 3>::refine("a".to_string()),
            Err(StringError::ByteLenOutOfRange { actual: 1 })
        );
        assert_eq!(
            LenBytes::<2, 3>::refine("é".to_string()),
            Ok("é".to_string())
        );
        assert_eq!(
            LenBytes::<2, 3>::refine("abcd".to_string()),
            Err(StringError::ByteLenOutOfRange { actual: 4 })
        );
        assert_eq!(
            LenBytes::<3, 4>::refine("é"),
            Err(StringError::ByteLenOutOfRange { actual: 2 })
        );
        assert_eq!(
            LenBytes::<1, 1>::refine("é"),
            Err(StringError::ByteLenOutOfRange { actual: 2 })
        );

        assert_eq!(NonEmpty::refine("x"), Ok("x"));
        assert_eq!(NonEmpty::refine(""), Err(StringError::Empty));
        assert_eq!(EachChar::<AsciiAlphanumeric>::refine(""), Ok(""));
        assert_eq!(
            EachChar::<AsciiAlphanumeric>::refine("abc123"),
            Ok("abc123")
        );
        assert_eq!(
            EachChar::<NonControl>::refine("é\n"),
            Err(StringError::BadChar { offset: 2 })
        );
        assert_eq!(FirstChar::<IdentStart>::refine(""), Ok(""));
        assert_eq!(FirstChar::<IdentStart>::refine("_ok"), Ok("_ok"));
        assert_eq!(
            FirstChar::<IdentStart>::refine("9bad"),
            Err(StringError::BadFirstChar)
        );

        let line = Refined::<String, BoundedLine<8>>::try_new("hello".to_string())
            .expect("valid single line");
        assert_eq!(line.as_inner(), "hello");
        assert_eq!(
            Refined::<String, BoundedLine<8>>::try_new("a\nb".to_string()),
            Err(StringError::BadChar { offset: 1 })
        );
        let text = Refined::<String, BoundedText<8>>::try_new("a\nb".to_string())
            .expect("valid multiline text");
        assert_eq!(text.as_inner(), "a\nb");
        assert_eq!(
            Refined::<String, BoundedText<8>>::try_new("a\tb".to_string()),
            Err(StringError::BadChar { offset: 1 })
        );
    }

    #[cfg(feature = "hex")]
    #[test]
    fn hex_rules_admit_reject_and_normalize() {
        assert_eq!(
            Refined::<String, HexFixedLower<4>>::try_new("09af".to_string())
                .expect("valid lowercase hex")
                .into_inner(),
            "09af"
        );
        assert_eq!(
            Refined::<String, HexFixedLower<4>>::try_new("09a".to_string()),
            Err(StringError::BadHexLength { actual: 3 })
        );
        assert_eq!(
            Refined::<String, HexFixedLower<4>>::try_new("09Af".to_string()),
            Err(StringError::BadChar { offset: 2 })
        );

        assert_eq!(
            Refined::<&str, HexFixedAny<4>>::try_new("09Af")
                .expect("valid mixed hex")
                .into_inner(),
            "09Af"
        );
        assert_eq!(
            Refined::<&str, HexFixedAny<4>>::try_new("09"),
            Err(StringError::BadHexLength { actual: 2 })
        );
        assert_eq!(
            Refined::<&str, HexFixedAny<4>>::try_new("09Ag"),
            Err(StringError::BadChar { offset: 3 })
        );

        let norm = Refined::<String, HexFixedNormalized<4>>::try_new("AbCd".to_string())
            .expect("valid normalized hex");
        assert_eq!(norm.as_inner(), "abcd");
        assert_eq!(
            Refined::<String, HexFixedNormalized<4>>::try_new("AbCg".to_string()),
            Err(StringError::BadChar { offset: 3 })
        );
    }

    #[test]
    fn trim_transformer_across_all_carriers() {
        let already =
            Refined::<String, Trim<NonEmpty>>::try_new("abc".to_string()).expect("already trimmed");
        assert_eq!(already.as_inner(), "abc");
        let padded = Refined::<String, Trim<NonEmpty>>::try_new("\u{3000} hi \u{A0}".to_string())
            .expect("unicode whitespace trimmed");
        assert_eq!(padded.as_inner(), "hi");
        assert_eq!(
            Refined::<String, Trim<NonEmpty>>::try_new("  \t\u{2003} ".to_string()),
            Err(StringError::Empty)
        );
        assert_eq!(
            witness_refined_string_ord(&already, &padded),
            Ordering::Less
        );
        assert_eq!(
            witness_refined_string_ord(&padded, &already),
            Ordering::Greater
        );
        assert_eq!(
            witness_refined_string_ord(&already, &already),
            Ordering::Equal
        );

        let local = String::from("  abc  ");
        let borrowed = witness_non_static_borrowed(local.as_str()).expect("non-static &str");
        assert_eq!(*borrowed.as_inner(), "abc");
        assert_eq!(witness_non_static_borrowed("   "), Err(StringError::Empty));

        let box_ok = Refined::<Box<str>, Trim<NonEmpty>>::try_new(Box::from("box"))
            .expect("already trimmed Box<str>");
        assert_eq!(&**box_ok.as_inner(), "box");
        let box_trimmed = Refined::<Box<str>, Trim<NonEmpty>>::try_new(Box::from("  box  "))
            .expect("trimmed Box<str>");
        assert_eq!(&**box_trimmed.as_inner(), "box");
        assert_eq!(
            Refined::<Box<str>, Trim<NonEmpty>>::try_new(Box::from("   ")),
            Err(StringError::Empty)
        );

        let cow_b = Refined::<Cow<'_, str>, Trim<NonEmpty>>::try_new(Cow::Borrowed("  hi  "))
            .expect("trimmed Cow::Borrowed");
        assert!(matches!(cow_b.as_inner(), Cow::Borrowed("hi")));
        let cow_o =
            Refined::<Cow<'_, str>, Trim<NonEmpty>>::try_new(Cow::Owned("  hi  ".to_string()))
                .expect("trimmed Cow::Owned");
        assert_eq!(cow_o.as_inner().as_ref(), "hi");
        assert_eq!(
            Refined::<Cow<'_, str>, Trim<NonEmpty>>::try_new(Cow::Borrowed("  ")),
            Err(StringError::Empty)
        );
    }

    #[test]
    fn ascii_lowercase_transformer_across_owned_carriers() {
        assert_eq!(
            Refined::<String, AsciiLowercaseRule<NonEmpty>>::try_new("abc1!".to_string())
                .expect("already lower")
                .into_inner(),
            "abc1!"
        );
        assert_eq!(
            Refined::<String, AsciiLowercaseRule<NonEmpty>>::try_new("AbC1!é".to_string())
                .expect("folded lower")
                .into_inner(),
            "abc1!é"
        );
        assert_eq!(
            Refined::<String, AsciiLowercaseRule<NonEmpty>>::try_new(String::new()),
            Err(StringError::Empty)
        );

        assert_eq!(
            &*Refined::<Box<str>, AsciiLowercaseRule<NonEmpty>>::try_new(Box::from("abc"))
                .expect("box already lower")
                .into_inner(),
            "abc"
        );
        assert_eq!(
            &*Refined::<Box<str>, AsciiLowercaseRule<NonEmpty>>::try_new(Box::from("AbC"))
                .expect("box folded lower")
                .into_inner(),
            "abc"
        );
        assert_eq!(
            Refined::<Box<str>, AsciiLowercaseRule<NonEmpty>>::try_new(Box::from("")),
            Err(StringError::Empty)
        );

        let cow_fast = Refined::<Cow<'_, str>, AsciiLowercaseRule<NonEmpty>>::try_new(
            Cow::Borrowed("already"),
        )
        .expect("cow already lower");
        assert!(matches!(cow_fast.as_inner(), Cow::Borrowed("already")));
        let cow_fold =
            Refined::<Cow<'_, str>, AsciiLowercaseRule<NonEmpty>>::try_new(Cow::Borrowed("FoldMe"))
                .expect("cow folded lower");
        assert_eq!(cow_fold.as_inner().as_ref(), "foldme");
        assert_eq!(
            Refined::<Cow<'_, str>, AsciiLowercaseRule<NonEmpty>>::try_new(Cow::Borrowed("")),
            Err(StringError::Empty)
        );
    }

    #[test]
    fn ascii_uppercase_transformer_across_owned_carriers() {
        assert_eq!(
            Refined::<String, AsciiUppercaseRule<NonEmpty>>::try_new("ABC1!".to_string())
                .expect("already upper")
                .into_inner(),
            "ABC1!"
        );
        assert_eq!(
            Refined::<String, AsciiUppercaseRule<NonEmpty>>::try_new("aBc1!é".to_string())
                .expect("folded upper")
                .into_inner(),
            "ABC1!é"
        );
        assert_eq!(
            Refined::<String, AsciiUppercaseRule<NonEmpty>>::try_new(String::new()),
            Err(StringError::Empty)
        );

        assert_eq!(
            &*Refined::<Box<str>, AsciiUppercaseRule<NonEmpty>>::try_new(Box::from("ABC"))
                .expect("box already upper")
                .into_inner(),
            "ABC"
        );
        assert_eq!(
            &*Refined::<Box<str>, AsciiUppercaseRule<NonEmpty>>::try_new(Box::from("aBc"))
                .expect("box folded upper")
                .into_inner(),
            "ABC"
        );
        assert_eq!(
            Refined::<Box<str>, AsciiUppercaseRule<NonEmpty>>::try_new(Box::from("")),
            Err(StringError::Empty)
        );

        let cow_fast = Refined::<Cow<'_, str>, AsciiUppercaseRule<NonEmpty>>::try_new(
            Cow::Borrowed("ALREADY"),
        )
        .expect("cow already upper");
        assert!(matches!(cow_fast.as_inner(), Cow::Borrowed("ALREADY")));
        let cow_fold =
            Refined::<Cow<'_, str>, AsciiUppercaseRule<NonEmpty>>::try_new(Cow::Borrowed("FoldMe"))
                .expect("cow folded upper");
        assert_eq!(cow_fold.as_inner().as_ref(), "FOLDME");
        assert_eq!(
            Refined::<Cow<'_, str>, AsciiUppercaseRule<NonEmpty>>::try_new(Cow::Borrowed("")),
            Err(StringError::Empty)
        );
    }

    #[test]
    fn stacked_transformers_compositions_and_prod_spike02_witness() {
        type TrimAll = Trim<All<(NonEmpty, LenChars<1, 4>, EachChar<AsciiLowercase>)>>;
        type TrimOr = Trim<Or<EachChar<AsciiDigit>, EachChar<AsciiLowercase>>>;
        type TrimAny = Trim<
            Any<(
                EachChar<AsciiDigit>,
                EachChar<AsciiLowercase>,
                EachChar<AsciiUppercase>,
            )>,
        >;

        let stacked =
            Refined::<String, Trim<AsciiLowercaseRule<Filter<StartsWithLowerA>>>>::try_new(
                "  Alpha  ".to_string(),
            )
            .expect("stacked trim + lowercase + Filter");
        assert_eq!(stacked.as_inner(), "alpha");
        assert_eq!(
            Refined::<String, Trim<AsciiLowercaseRule<Filter<StartsWithLowerA>>>>::try_new(
                "  Beta ".to_string(),
            ),
            Err(StringError::BadFirstChar)
        );
        assert_eq!(
            Refined::<String, Trim<AsciiLowercaseRule<Filter<StartsWithLowerA>>>>::try_new(
                "   ".to_string(),
            ),
            Err(StringError::BadFirstChar)
        );

        let pos =
            Refined::<String, And<Trim<NonEmpty>, LenChars<3, 3>>>::try_new("  xyz  ".to_string())
                .expect("positive control");
        assert_eq!(pos.as_inner(), "xyz");

        assert_eq!(
            Refined::<String, TrimAll>::try_new("  ab  ".to_string())
                .expect("Trim<All<...>>")
                .into_inner(),
            "ab"
        );
        assert_eq!(
            Refined::<String, TrimOr>::try_new("  abc  ".to_string())
                .expect("Trim<Or<...>>")
                .into_inner(),
            "abc"
        );
        assert_eq!(
            Refined::<String, TrimAny>::try_new("  ABC  ".to_string())
                .expect("Trim<Any<...>>")
                .into_inner(),
            "ABC"
        );

        let items = witness_prod_all_items_trim(vec!["  a ".to_string(), "\tb\n".to_string()])
            .expect("all items trimmed");
        assert_eq!(items.as_inner(), &vec!["a".to_string(), "b".to_string()]);
        let roundtrip = witness_prod_all_items_trim_roundtrip(items).expect("idempotent roundtrip");
        assert_eq!(
            roundtrip.as_inner(),
            &vec!["a".to_string(), "b".to_string()]
        );
        assert_eq!(
            witness_prod_all_items_trim(vec!["ok".to_string(), "   ".to_string()]),
            Err(CollectionError::BadItem {
                index: 1,
                source: StringError::Empty,
            })
        );
    }
}
