//! Layer 1 verified string grammar, carriers, ordering laws, and predicates
//! (`ARC-L1-02`, `ARC-MIG-01`).
//!
//! Satisfies `VS-PRIM-03`, `VS-CORE-01`, `VS-CORE-04`, `VS-VERUS-02`,
//! `VS-VERUS-03`, and `VS-VERUS-04`.
//!
//! Every rule in this module is a [`PureFilter`] over the sealed
//! [`StrCarrier`] set (`String`, `&str`, `Box<str>`, `Cow<'_, str>`) with zero
//! `'static` bounds (`VS-CORE-04`). Canonicalising string transformers live in
//! [`crate::transform`].

use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedEq, VerifiedOrd};
use crate::trusted_std::{Gate, RuleMarker, box_str_as_str, force_gate};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::string::String;
use core::cmp::Ordering;
use core::fmt;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_only)]
use vstd::utf8::{
    encode_scalar, encode_utf8, encode_utf8_concat, encode_utf8_push, is_ascii_chars_encode_utf8,
};

verus! {

pub(crate) mod sealed {
    use crate::kernel::traits::StableModel;
    use vstd::prelude::*;

    /// Sealed supertrait restricting [`super::StrCarrier`] to `String`, `&str`,
    /// `Box<str>`, and `Cow<'_, str>`.
    pub trait SealedStrCarrier: StableModel<M = Seq<char>> + Sized {

    }

    /// Sealed supertrait restricting [`super::OwnedStrCarrier`] to owned /
    /// copy-on-write string carriers (`String`, `Box<str>`, `Cow<'_, str>`),
    /// excluding `&str`.
    pub trait SealedOwnedStrCarrier: SealedStrCarrier {

    }

}

// ─── Sealed String Carriers (NO `'static` bound, `VS-CORE-04`) ──────────────
/// Sealed set of string carriers supported by Layer 1 string rules
/// (`String`, `&str`, `Box<str>`, `Cow<'_, str>`) with zero `'static` bound
/// (`VS-CORE-04`, `ARC-L1-02`).
///
/// Sealed so external crates cannot supply an unverified [`StrCarrier::as_str`]
/// projection in ordinary non-Verus Rust builds:
///
/// ```compile_fail
/// use vs_core::primitive::StrCarrier;
/// use vs_core::{Model, StableModel};
///
/// struct CustomStr(String);
/// impl Model for CustomStr { type M = Self; }
/// impl StableModel for CustomStr {}
/// impl AsRef<str> for CustomStr {
///     fn as_ref(&self) -> &str { &self.0 }
/// }
/// impl StrCarrier for CustomStr {
///     fn as_str(&self) -> &str { &self.0 }
/// }
/// ```
pub trait StrCarrier: StableModel<M = Seq<char>> + Sized + sealed::SealedStrCarrier {
    /// Borrow the underlying UTF-8 slice while preserving the logical
    /// `Seq<char>` model.
    fn as_str(&self) -> (s: &str)
        ensures
            s@ == self.model(),
    ;
}

/// Sealed subset of [`StrCarrier`] able to own newly case-folded text
/// (`String`, `Box<str>`, `Cow<'_, str>` — deliberately excluding `&str`,
/// `ARC-L1-02`).
///
/// Sealed so external crates cannot forge owned string carriers:
///
/// ```compile_fail
/// use vs_core::primitive::OwnedStrCarrier;
///
/// fn assert_owned<T: OwnedStrCarrier>() {}
/// assert_owned::<&str>();
/// ```
pub trait OwnedStrCarrier: StrCarrier + sealed::SealedOwnedStrCarrier {

}

impl sealed::SealedStrCarrier for String {

}

impl sealed::SealedOwnedStrCarrier for String {

}

impl StrCarrier for String {
    #[inline]
    fn as_str(&self) -> (s: &str) {
        Self::as_str(self)
    }
}

impl OwnedStrCarrier for String {

}

impl sealed::SealedStrCarrier for &str {

}

impl StrCarrier for &str {
    #[inline]
    fn as_str(&self) -> (s: &str) {
        self
    }
}

impl sealed::SealedStrCarrier for Box<str> {

}

impl sealed::SealedOwnedStrCarrier for Box<str> {

}

impl StrCarrier for Box<str> {
    #[inline]
    fn as_str(&self) -> (s: &str) {
        box_str_as_str(self)
    }
}

impl OwnedStrCarrier for Box<str> {

}

impl sealed::SealedStrCarrier for Cow<'_, str> {

}

impl sealed::SealedOwnedStrCarrier for Cow<'_, str> {

}

impl StrCarrier for Cow<'_, str> {
    #[inline]
    fn as_str(&self) -> (s: &str) {
        match self {
            Cow::Borrowed(s) => s,
            Cow::Owned(s) => s.as_str(),
        }
    }
}

impl OwnedStrCarrier for Cow<'_, str> {

}

// ─── Pure-Verus Lexicographic String Ordering (`VerifiedEq`, `VerifiedOrd`) ─
/// Strict lexicographic order on `Seq<char>` comparing Unicode scalar values
/// (`a[i] as u32 < b[i] as u32`, identical to Rust's UTF-8 byte order).
pub open spec fn spec_str_lt(a: Seq<char>, b: Seq<char>) -> bool
    decreases a.len(),
{
    if b.len() == 0 {
        false
    } else if a.len() == 0 {
        true
    } else if a[0] != b[0] {
        (a[0] as u32) < (b[0] as u32)
    } else {
        spec_str_lt(a.drop_first(), b.drop_first())
    }
}

/// Irreflexivity of [`spec_str_lt`].
pub proof fn lemma_str_lt_irreflexive(a: Seq<char>)
    ensures
        !spec_str_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_str_lt_irreflexive(a.drop_first());
    }
}

/// Transitivity of [`spec_str_lt`].
pub proof fn lemma_str_lt_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    requires
        spec_str_lt(a, b),
        spec_str_lt(b, c),
    ensures
        spec_str_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_str_lt_transitive(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

/// Trichotomy / totality of [`spec_str_lt`].
pub proof fn lemma_str_lt_total(a: Seq<char>, b: Seq<char>)
    ensures
        spec_str_lt(a, b) || a == b || spec_str_lt(b, a),
    decreases a.len(),
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_str_lt_total(a.drop_first(), b.drop_first());
        if a.drop_first() == b.drop_first() {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                if i > 0 {
                    assert(a[i] == a.drop_first()[i - 1]);
                    assert(b[i] == b.drop_first()[i - 1]);
                }
            }
            assert(a =~= b);
        }
    }
}

proof fn lemma_str_lt_prefix_equal(a: Seq<char>, b: Seq<char>, k: int)
    requires
        0 <= k <= a.len(),
        0 <= k <= b.len(),
        forall|j: int| 0 <= j < k ==> a[j] == b[j],
    ensures
        spec_str_lt(a, b) <==> spec_str_lt(
            a.subrange(k, a.len() as int),
            b.subrange(k, b.len() as int),
        ),
        (a == b) <==> (a.subrange(k, a.len() as int) == b.subrange(k, b.len() as int)),
    decreases k,
{
    if k == 0 {
        assert(a.subrange(0, a.len() as int) =~= a);
        assert(b.subrange(0, b.len() as int) =~= b);
    } else {
        assert(a[0] == b[0]);
        let a_tail = a.drop_first();
        let b_tail = b.drop_first();
        assert forall|j: int| 0 <= j < k - 1 implies a_tail[j] == b_tail[j] by {
            assert(a_tail[j] == a[j + 1]);
            assert(b_tail[j] == b[j + 1]);
        }
        lemma_str_lt_prefix_equal(a_tail, b_tail, k - 1);
        assert(a_tail.subrange(k - 1, a_tail.len() as int) =~= a.subrange(k, a.len() as int));
        assert(b_tail.subrange(k - 1, b_tail.len() as int) =~= b.subrange(k, b.len() as int));
        if a_tail == b_tail {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                if i > 0 {
                    assert(a[i] == a_tail[i - 1]);
                    assert(b[i] == b_tail[i - 1]);
                }
            }
            assert(a =~= b);
        }
    }
}

/// Pure-Verus single-pass lexicographic comparison of two `&str` slices over
/// `chars()`, with zero TCB bridges.
#[cfg_attr(
    not(verus_only),
    expect(
        clippy::semicolon_if_nothing_returned,
        reason = "trailing Verus proof block erases in ordinary cargo"
    )
)]
#[must_use]
pub fn str_cmp(a: &str, b: &str) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_str_lt(a@, b@),
        (ord == Ordering::Equal) <==> (a@ == b@),
        (ord == Ordering::Greater) <==> spec_str_lt(b@, a@),
{
    let mut ia = a.chars();
    let mut ib = b.chars();
    let ghost mut idx: int = 0;

    loop
        invariant
            0 <= idx <= a@.len(),
            0 <= idx <= b@.len(),
            ia.obeys_prophetic_iter_laws(),
            ib.obeys_prophetic_iter_laws(),
            ia.remaining() == a@.subrange(idx, a@.len() as int),
            ib.remaining() == b@.subrange(idx, b@.len() as int),
            forall|j: int| 0 <= j < idx ==> a@[j] == b@[j],
        decreases a@.len() - idx,
    {
        match (ia.next(), ib.next()) {
            (Some(ca), Some(cb)) => {
                proof {
                    assert(ca == a@[idx]);
                    assert(cb == b@[idx]);
                    lemma_str_lt_prefix_equal(a@, b@, idx);
                    lemma_str_lt_prefix_equal(b@, a@, idx);
                }
                if ca < cb {
                    proof {
                        assert(spec_str_lt(a@, b@));
                        lemma_str_lt_irreflexive(a@);
                        assert(a@ != b@);
                        assert(!spec_str_lt(b@, a@));
                    }
                    return Ordering::Less;
                }
                if ca > cb {
                    proof {
                        assert(spec_str_lt(b@, a@));
                        lemma_str_lt_irreflexive(a@);
                        assert(a@ != b@);
                        assert(!spec_str_lt(a@, b@));
                    }
                    return Ordering::Greater;
                }
                proof {
                    idx = idx + 1;
                    assert(ia.remaining() =~= a@.subrange(idx, a@.len() as int));
                    assert(ib.remaining() =~= b@.subrange(idx, b@.len() as int));
                }
            },
            (None, Some(_)) => {
                proof {
                    lemma_str_lt_prefix_equal(a@, b@, idx);
                    lemma_str_lt_prefix_equal(b@, a@, idx);
                    assert(a@.subrange(idx, a@.len() as int).len() == 0);
                    assert(b@.subrange(idx, b@.len() as int).len() > 0);
                }
                return Ordering::Less;
            },
            (Some(_), None) => {
                proof {
                    lemma_str_lt_prefix_equal(a@, b@, idx);
                    lemma_str_lt_prefix_equal(b@, a@, idx);
                    assert(a@.subrange(idx, a@.len() as int).len() > 0);
                    assert(b@.subrange(idx, b@.len() as int).len() == 0);
                }
                return Ordering::Greater;
            },
            (None, None) => {
                proof {
                    lemma_str_lt_prefix_equal(a@, b@, idx);
                    lemma_str_lt_prefix_equal(b@, a@, idx);
                    assert(a@.subrange(idx, a@.len() as int) =~= Seq::<char>::empty());
                    assert(b@.subrange(idx, b@.len() as int) =~= Seq::<char>::empty());
                }
                return Ordering::Equal;
            },
        }
    }
}

impl VerifiedEq for String {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(str_cmp(self.as_str(), other.as_str()), Ordering::Equal)
    }
}

impl VerifiedOrd for String {
    open spec fn spec_lt(a: Seq<char>, b: Seq<char>) -> bool {
        spec_str_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<char>) {
        lemma_str_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>) {
        lemma_str_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<char>, b: Seq<char>) {
        lemma_str_lt_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        str_cmp(self.as_str(), other.as_str())
    }
}

impl VerifiedEq for &str {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(str_cmp(self, other), Ordering::Equal)
    }
}

impl VerifiedOrd for &str {
    open spec fn spec_lt(a: Seq<char>, b: Seq<char>) -> bool {
        spec_str_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<char>) {
        lemma_str_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>) {
        lemma_str_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<char>, b: Seq<char>) {
        lemma_str_lt_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        str_cmp(self, other)
    }
}

impl VerifiedEq for Box<str> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(
            str_cmp(<Self as StrCarrier>::as_str(self), <Self as StrCarrier>::as_str(other)),
            Ordering::Equal
        )
    }
}

impl VerifiedOrd for Box<str> {
    open spec fn spec_lt(a: Seq<char>, b: Seq<char>) -> bool {
        spec_str_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<char>) {
        lemma_str_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>) {
        lemma_str_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<char>, b: Seq<char>) {
        lemma_str_lt_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        str_cmp(<Self as StrCarrier>::as_str(self), <Self as StrCarrier>::as_str(other))
    }
}

impl VerifiedEq for Cow<'_, str> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(
            str_cmp(<Self as StrCarrier>::as_str(self), <Self as StrCarrier>::as_str(other)),
            Ordering::Equal
        )
    }
}

impl VerifiedOrd for Cow<'_, str> {
    open spec fn spec_lt(a: Seq<char>, b: Seq<char>) -> bool {
        spec_str_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<char>) {
        lemma_str_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>) {
        lemma_str_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<char>, b: Seq<char>) {
        lemma_str_lt_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        str_cmp(<Self as StrCarrier>::as_str(self), <Self as StrCarrier>::as_str(other))
    }
}

// ─── Broadcast ASCII bytes == chars lemmas (`ARC-L1-02`) ────────────────────
/// Broadcast proof over `Seq<char>`: when every scalar is ASCII
/// (`c as u32 <= 0x7f`), UTF-8 encoding length equals character count.
pub broadcast proof fn lemma_ascii_encode_utf8_len(s: Seq<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as u32) <= 0x7f,
    ensures
        #[trigger] encode_utf8(s).len() == s.len(),
{
    is_ascii_chars_encode_utf8(s);
}

/// Broadcast proof over `&str` (`ARC-L1-02`): when every character of `s` is
/// ASCII (`c as u32 <= 0x7f`), `s.spec_bytes().len() == s@.len()`.
pub broadcast proof fn lemma_ascii_bytes_eq_chars(s: &str)
    requires
        forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i] as u32) <= 0x7f,
    ensures
        #[trigger] s.spec_bytes().len() == s@.len(),
{
    is_ascii_chars_encode_utf8(s@);
}

/// Proves that every Unicode scalar encodes to at least one UTF-8 byte, so
/// `s.len() <= encode_utf8(s).len()`.
pub proof fn lemma_char_len_le_utf8_len(s: Seq<char>)
    ensures
        s.len() <= encode_utf8(s).len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let init = s.drop_last();
        let last = s.last();
        assert(init.push(last) =~= s);
        encode_utf8_push(init, last);
        lemma_char_len_le_utf8_len(init);
        assert(encode_scalar(last as u32).len() >= 1);
    }
}

// ─── Structured Error Type (`StringError` + injective `SpecStringError`) ────
/// Mathematical specification model of [`StringError`], carrying `int` counts
/// and UTF-8 byte offsets so `SpecRule::spec_error` is total over arbitrary
/// `Seq<char>` values without `usize` truncation.
pub enum SpecStringError {
    /// Character count not in the admissible range.
    CharCountOutOfRange {
        /// Observed mathematical character count.
        actual: int,
    },
    /// Byte length not in the admissible range.
    ByteLenOutOfRange {
        /// Observed mathematical UTF-8 byte length.
        actual: int,
    },
    /// [`NonEmpty`] received an empty string.
    Empty,
    /// [`EachChar`] or a hex rule rejected a character at the given UTF-8 byte
    /// offset.
    BadChar {
        /// Mathematical UTF-8 byte offset of the first failing character.
        offset: int,
    },
    /// [`FirstChar`] rejected the leading character.
    BadFirstChar,
    /// Fixed-length hex rule observed a UTF-8 byte length different from `LEN`.
    BadHexLength {
        /// Observed mathematical UTF-8 byte length.
        actual: int,
    },
}

/// Structured rejection error returned by Layer 1 string validation rules
/// (`VS-PRIM-03`, `ARC-L1-02`).
///
/// Invalid compile-time configurations (such as `LenChars<5, 3>` or odd-length
/// `HexFixedLower<3>`) are rejected at compile time via [`Gate`] and therefore
/// have no runtime error variant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum StringError {
    /// Character count not in the admissible range.
    CharCountOutOfRange {
        /// Observed character count of the offending string.
        actual: usize,
    },
    /// Byte length not in the admissible range.
    ByteLenOutOfRange {
        /// Observed UTF-8 byte length of the offending string.
        actual: usize,
    },
    /// [`NonEmpty`] received an empty string.
    Empty,
    /// [`EachChar`] or a fixed-length hex rule rejected a character at the
    /// given UTF-8 byte offset.
    BadChar {
        /// UTF-8 byte offset of the first rejected character.
        offset: usize,
    },
    /// [`FirstChar`] rejected the leading character.
    BadFirstChar,
    /// Fixed-length hex rule saw a string whose byte length is not `LEN`.
    BadHexLength {
        /// Observed UTF-8 byte length of the offending hex string.
        actual: usize,
    },
}

impl Model for StringError {
    type M = SpecStringError;

    open spec fn model(&self) -> SpecStringError {
        match *self {
            Self::CharCountOutOfRange { actual } => SpecStringError::CharCountOutOfRange {
                actual: actual as int,
            },
            Self::ByteLenOutOfRange { actual } => SpecStringError::ByteLenOutOfRange {
                actual: actual as int,
            },
            Self::Empty => SpecStringError::Empty,
            Self::BadChar { offset } => SpecStringError::BadChar { offset: offset as int },
            Self::BadFirstChar => SpecStringError::BadFirstChar,
            Self::BadHexLength { actual } => SpecStringError::BadHexLength {
                actual: actual as int,
            },
        }
    }
}

impl StableModel for StringError {

}

// ─── Sealed Compile-Time Gates ──────────────────────────────────────────────
/// Sealed compile-time gate enforcing `MIN <= MAX` for [`LenChars`] and
/// [`LenBytes`].
pub struct LenGate<const MIN: usize, const MAX: usize>;

impl<const MIN: usize, const MAX: usize> crate::trusted_std::sealed::GateSealed for LenGate<
    MIN,
    MAX,
> {

}

impl<const MIN: usize, const MAX: usize> Gate for LenGate<MIN, MAX> {
    #[verifier::external_body]
    const VALID: () = assert!(MIN <= MAX, "length range requires MIN <= MAX");

    open spec fn gate_wf() -> bool {
        MIN <= MAX
    }
}

/// Sealed compile-time gate enforcing that `CODE` is a valid Unicode scalar
/// value (`CODE <= 0x10_FFFF` and not a UTF-16 surrogate in `0xD800..=0xDFFF`)
/// for [`CharLiteral`].
pub struct CharCodeGate<const CODE: u32>;

impl<const CODE: u32> crate::trusted_std::sealed::GateSealed for CharCodeGate<CODE> {

}

impl<const CODE: u32> Gate for CharCodeGate<CODE> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        char::from_u32(CODE).is_some(),
        "CharLiteral requires a valid Unicode scalar value (not a surrogate, <= 0x10FFFF)",
    );

    open spec fn gate_wf() -> bool {
        vstd::utf8::is_scalar(CODE)
    }
}

/// Sealed compile-time gate enforcing even `LEN` for [`HexFixedLower`] and
/// [`HexFixedAny`].
#[cfg(feature = "hex")]
pub struct EvenHexLenGate<const LEN: usize>;

#[cfg(feature = "hex")]
impl<const LEN: usize> crate::trusted_std::sealed::GateSealed for EvenHexLenGate<LEN> {

}

#[cfg(feature = "hex")]
impl<const LEN: usize> Gate for EvenHexLenGate<LEN> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        LEN.is_multiple_of(2),
        "fixed-length hex rules require an even LEN (one byte = two hex chars)",
    );

    open spec fn gate_wf() -> bool {
        LEN % 2 == 0
    }
}

// ─── Character Predicates & Proved Algebraic Properties ─────────────────────
/// Verified predicate over Unicode scalar values (`ARC-L1-02`, `ARC-MIG-01`).
///
/// Retains the legacy method name [`CharPredicate::test`] alongside the
/// mathematical specification `CharPredicate::spec_matches`, with zero
/// `'static` bound (`VS-CORE-04`).
pub trait CharPredicate {
    /// Mathematical predicate on Unicode scalar values.
    spec fn spec_matches(c: char) -> bool;

    /// Executable check agreeing identically with `Self::spec_matches`.
    fn test(c: char) -> (ok: bool)
        ensures
            ok == Self::spec_matches(c),
    ;
}

/// Verified marker proving a [`CharPredicate`] rejects every Unicode
/// `White_Space` character (`vstd::std_specs::char::is_white_space`,
/// `ARC-L1-02`).
///
/// Required for [`FirstChar<P>`] to satisfy
/// [`crate::transform::StableUnderTrim`].
pub trait RejectsTrimWhitespace: CharPredicate {
    /// Proves no Unicode `White_Space` character satisfies `Self::spec_matches`.
    proof fn lemma_rejects_trim_whitespace(c: char)
        requires
            is_white_space(c),
        ensures
            !Self::spec_matches(c),
    ;
}

/// Verified marker proving a [`CharPredicate`]'s admitted set is closed under
/// ASCII lowercasing (`'A'..='Z' -> 'a'..='z'`).
pub trait CharStableUnderAsciiLowercase: CharPredicate {
    /// Proves `Self::spec_matches` is preserved by ASCII lowercasing.
    proof fn lemma_char_stable_under_ascii_lowercase(c: char)
        requires
            Self::spec_matches(c),
        ensures
            Self::spec_matches(crate::transform::spec_char_to_ascii_lowercase(c)),
    ;
}

/// Verified marker proving a [`CharPredicate`]'s admitted set is closed under
/// ASCII uppercasing (`'a'..='z' -> 'A'..='Z'`).
pub trait CharStableUnderAsciiUppercase: CharPredicate {
    /// Proves `Self::spec_matches` is preserved by ASCII uppercasing.
    proof fn lemma_char_stable_under_ascii_uppercase(c: char)
        requires
            Self::spec_matches(c),
        ensures
            Self::spec_matches(crate::transform::spec_char_to_ascii_uppercase(c)),
    ;
}

/// Exact Unicode `Cc` control-character specification: C0 (`U+0000..=U+001F`),
/// DEL (`U+007F`), and C1 (`U+0080..=U+009F`).
pub open spec fn spec_is_control(c: char) -> bool {
    c <= '\u{1F}' || ('\u{7F}' <= c && c <= '\u{9F}')
}

/// Losslessly convert a Rust `char` to its Unicode scalar `u32` code point
/// (`ARC-L1-02`, `VS-VERUS-01`).
///
/// Used by [`crate::char_literal!`] so consumers can write `vs::char_literal!('-')`
/// with zero `clippy::as_conversions` warnings and full Verus compatibility.
#[doc(hidden)]
#[inline]
#[must_use]
pub const fn __char_code(c: char) -> (code: u32)
    ensures
        code == c as u32,
{
    #[expect(
        clippy::as_conversions,
        reason = "every Rust char is a lossless Unicode scalar in 0..=0x10FFFF"
    )]
    { c as u32 }
}

/// Predicate: matches exactly the compile-time Unicode scalar value `CODE`
/// (`ARC-L1-02`, `VS-VERUS-01`).
///
/// Uses an integer `u32` const generic (rather than `const CH: char`) so
/// concrete instantiations inside consumer `verus!` blocks and `refinement!`
/// expansions verify cleanly under Verus. Use [`crate::char_literal!`] for
/// readable character-literal syntax (e.g. `vs::char_literal!('-')`), or pass a
/// scalar code point directly (`CharLiteral<0x2D>`).
///
/// Invalid scalar code points (UTF-16 surrogates or `> 0x10_FFFF`) fail at
/// compile time via [`CharCodeGate`]:
///
/// ```compile_fail
/// use vs_core::{CharLiteral, CharPredicate};
/// let _ = CharLiteral::<0xD800>::test('a');
/// ```
///
/// ```compile_fail
/// use vs_core::{CharLiteral, CharPredicate};
/// let _ = CharLiteral::<0x11_0000>::test('a');
/// ```
pub struct CharLiteral<const CODE: u32>;

impl<const CODE: u32> CharPredicate for CharLiteral<CODE> {
    open spec fn spec_matches(c: char) -> bool {
        (c as u32) == CODE
    }

    #[inline]
    fn test(c: char) -> (ok: bool) {
        force_gate::<CharCodeGate<CODE>>();
        __char_code(c) == CODE
    }
}

/// Predicate combinator: matches any scalar admitted by `A` or `B`.
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct CharEither<A, B>(RuleMarker<(A, B)>);

impl<A: CharPredicate, B: CharPredicate> CharPredicate for CharEither<A, B> {
    open spec fn spec_matches(c: char) -> bool {
        A::spec_matches(c) || B::spec_matches(c)
    }

    #[inline]
    fn test(c: char) -> (ok: bool) {
        A::test(c) || B::test(c)
    }
}

impl<A: RejectsTrimWhitespace, B: RejectsTrimWhitespace> RejectsTrimWhitespace for CharEither<
    A,
    B,
> {
    proof fn lemma_rejects_trim_whitespace(c: char) {
        A::lemma_rejects_trim_whitespace(c);
        B::lemma_rejects_trim_whitespace(c);
    }
}

impl<
    A: CharStableUnderAsciiLowercase,
    B: CharStableUnderAsciiLowercase,
> CharStableUnderAsciiLowercase for CharEither<A, B> {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
        if A::spec_matches(c) {
            A::lemma_char_stable_under_ascii_lowercase(c);
        } else {
            B::lemma_char_stable_under_ascii_lowercase(c);
        }
    }
}

impl<
    A: CharStableUnderAsciiUppercase,
    B: CharStableUnderAsciiUppercase,
> CharStableUnderAsciiUppercase for CharEither<A, B> {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
        if A::spec_matches(c) {
            A::lemma_char_stable_under_ascii_uppercase(c);
        } else {
            B::lemma_char_stable_under_ascii_uppercase(c);
        }
    }
}

/// Predicate combinator: matches any scalar admitted by `A` and rejected by `B`.
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct CharExcept<A, B>(RuleMarker<(A, B)>);

impl<A: CharPredicate, B: CharPredicate> CharPredicate for CharExcept<A, B> {
    open spec fn spec_matches(c: char) -> bool {
        A::spec_matches(c) && !B::spec_matches(c)
    }

    #[inline]
    fn test(c: char) -> (ok: bool) {
        A::test(c) && !B::test(c)
    }
}

impl<A: RejectsTrimWhitespace, B: CharPredicate> RejectsTrimWhitespace for CharExcept<A, B> {
    proof fn lemma_rejects_trim_whitespace(c: char) {
        A::lemma_rejects_trim_whitespace(c);
    }
}

/// Predicate: every 7-bit ASCII scalar (`U+0000..=U+007F`).
pub struct Ascii;

impl CharPredicate for Ascii {
    open spec fn spec_matches(c: char) -> bool {
        c <= '\u{7F}'
    }

    #[inline]
    fn test(c: char) -> (ok: bool) {
        c <= '\u{7F}'
    }
}

impl CharStableUnderAsciiLowercase for Ascii {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for Ascii {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: visible non-space ASCII graphic characters (`'!'..='~'`).
pub struct AsciiGraphic;

impl CharPredicate for AsciiGraphic {
    open spec fn spec_matches(c: char) -> bool {
        '!' <= c && c <= '~'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        '!' <= c && c <= '~'
    }
}

impl RejectsTrimWhitespace for AsciiGraphic {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for AsciiGraphic {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for AsciiGraphic {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII letters (`'A'..='Z'` or `'a'..='z'`).
pub struct AsciiAlphabetic;

impl CharPredicate for AsciiAlphabetic {
    open spec fn spec_matches(c: char) -> bool {
        ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
    }
}

impl RejectsTrimWhitespace for AsciiAlphabetic {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for AsciiAlphabetic {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for AsciiAlphabetic {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII alphanumeric characters (`'0'..='9'`, `'A'..='Z'`, `'a'..='z'`).
pub struct AsciiAlphanumeric;

impl CharPredicate for AsciiAlphanumeric {
    open spec fn spec_matches(c: char) -> bool {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
    }
}

impl RejectsTrimWhitespace for AsciiAlphanumeric {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for AsciiAlphanumeric {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for AsciiAlphanumeric {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII uppercase letters (`'A'..='Z'`).
pub struct AsciiUppercase;

impl CharPredicate for AsciiUppercase {
    open spec fn spec_matches(c: char) -> bool {
        'A' <= c && c <= 'Z'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        'A' <= c && c <= 'Z'
    }
}

impl RejectsTrimWhitespace for AsciiUppercase {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for AsciiUppercase {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII lowercase letters (`'a'..='z'`).
pub struct AsciiLowercase;

impl CharPredicate for AsciiLowercase {
    open spec fn spec_matches(c: char) -> bool {
        'a' <= c && c <= 'z'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        'a' <= c && c <= 'z'
    }
}

impl RejectsTrimWhitespace for AsciiLowercase {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for AsciiLowercase {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

/// Predicate: ASCII decimal digits (`'0'..='9'`).
pub struct AsciiDigit;

impl CharPredicate for AsciiDigit {
    open spec fn spec_matches(c: char) -> bool {
        '0' <= c && c <= '9'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        '0' <= c && c <= '9'
    }
}

impl RejectsTrimWhitespace for AsciiDigit {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for AsciiDigit {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for AsciiDigit {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII identifier body character (`'0'..='9'`, `'A'..='Z'`,
/// `'a'..='z'`, or `'_'`).
pub struct IdentChar;

impl CharPredicate for IdentChar {
    open spec fn spec_matches(c: char) -> bool {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_'
    }
}

impl RejectsTrimWhitespace for IdentChar {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for IdentChar {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for IdentChar {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII identifier head character (`'A'..='Z'`, `'a'..='z'`, or
/// `'_'`).
pub struct IdentStart;

impl CharPredicate for IdentStart {
    open spec fn spec_matches(c: char) -> bool {
        ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_'
    }
}

impl RejectsTrimWhitespace for IdentStart {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for IdentStart {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for IdentStart {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII identifier-or-dash character (`'0'..='9'`, `'A'..='Z'`,
/// `'a'..='z'`, `'_'`, or `'-'`).
pub struct IdentDashChar;

impl CharPredicate for IdentDashChar {
    open spec fn spec_matches(c: char) -> bool {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_' || c
            == '-'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_' || c
            == '-'
    }
}

impl RejectsTrimWhitespace for IdentDashChar {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

impl CharStableUnderAsciiLowercase for IdentDashChar {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for IdentDashChar {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: any Unicode scalar outside the `Cc` control ranges
/// (`U+0000..=U+001F`, `U+007F..=U+009F`).
pub struct NonControl;

impl CharPredicate for NonControl {
    open spec fn spec_matches(c: char) -> bool {
        !spec_is_control(c)
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        !(c <= '\u{1F}' || ('\u{7F}' <= c && c <= '\u{9F}'))
    }
}

impl CharStableUnderAsciiLowercase for NonControl {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for NonControl {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: dependency-free single-line printable character (`ARC-L1-02`,
/// `ARC-MIG-01`).
///
/// Admits every [`NonControl`] character except the invisible formatting marks
/// `U+00AD`, `U+200B`, `U+200C`, `U+200D`, `U+2060`, and `U+FEFF`.
pub struct PrintableLine;

impl CharPredicate for PrintableLine {
    open spec fn spec_matches(c: char) -> bool {
        !spec_is_control(c) && c != '\u{00AD}' && c != '\u{200B}' && c != '\u{200C}' && c
            != '\u{200D}' && c != '\u{2060}' && c != '\u{FEFF}'
    }

    #[inline]
    fn test(c: char) -> (ok: bool) {
        NonControl::test(c)
            && !matches!(
                c,
                '\u{00AD}' | '\u{200B}' | '\u{200C}' | '\u{200D}' | '\u{2060}' | '\u{FEFF}'
            )
    }
}

impl CharStableUnderAsciiLowercase for PrintableLine {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for PrintableLine {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: dependency-free multi-line printable character (`ARC-L1-02`,
/// `ARC-MIG-01`).
///
/// Admits `'\n'` plus every [`PrintableLine`] character.
pub struct PrintableMultiline;

impl CharPredicate for PrintableMultiline {
    open spec fn spec_matches(c: char) -> bool {
        c == '\n' || PrintableLine::spec_matches(c)
    }

    #[inline]
    fn test(c: char) -> (ok: bool) {
        c == '\n' || PrintableLine::test(c)
    }
}

impl CharStableUnderAsciiLowercase for PrintableMultiline {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

impl CharStableUnderAsciiUppercase for PrintableMultiline {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: ASCII hexadecimal digit (`'0'..='9'`, `'A'..='F'`, `'a'..='f'`).
/// Available behind the `hex` feature (`ARC-L1-02`).
#[cfg(feature = "hex")]
pub struct HexChar;

#[cfg(feature = "hex")]
impl CharPredicate for HexChar {
    open spec fn spec_matches(c: char) -> bool {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'F') || ('a' <= c && c <= 'f')
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('0' <= c && c <= '9') || ('A' <= c && c <= 'F') || ('a' <= c && c <= 'f')
    }
}

#[cfg(feature = "hex")]
impl RejectsTrimWhitespace for HexChar {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

#[cfg(feature = "hex")]
impl CharStableUnderAsciiLowercase for HexChar {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

#[cfg(feature = "hex")]
impl CharStableUnderAsciiUppercase for HexChar {
    proof fn lemma_char_stable_under_ascii_uppercase(c: char) {
    }
}

/// Predicate: lowercase ASCII hexadecimal digit (`'0'..='9'`, `'a'..='f'`).
/// Available behind the `hex` feature (`ARC-L1-02`).
#[cfg(feature = "hex")]
pub struct HexLowerChar;

#[cfg(feature = "hex")]
impl CharPredicate for HexLowerChar {
    open spec fn spec_matches(c: char) -> bool {
        ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    #[inline]
    fn test(c: char) -> (ok: bool) {
        ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')
    }
}

#[cfg(feature = "hex")]
impl RejectsTrimWhitespace for HexLowerChar {
    proof fn lemma_rejects_trim_whitespace(c: char) {
    }
}

#[cfg(feature = "hex")]
impl CharStableUnderAsciiLowercase for HexLowerChar {
    proof fn lemma_char_stable_under_ascii_lowercase(c: char) {
    }
}

// ─── Specification Helpers for First Failing Character ──────────────────────
/// Deterministic index of the first character at or after `from` failing `P`,
/// or `s.len()` when all characters from `from` onward satisfy `P`.
pub open spec fn spec_first_bad_char<P: CharPredicate>(s: Seq<char>, from: int) -> int
    decreases s.len() - from,
{
    if from < 0 || from >= s.len() {
        s.len() as int
    } else if !P::spec_matches(s[from]) {
        from
    } else {
        spec_first_bad_char::<P>(s, from + 1)
    }
}

proof fn lemma_first_bad_char_exact<P: CharPredicate>(s: Seq<char>, from: int, idx: int)
    requires
        0 <= from <= idx < s.len(),
        forall|j: int| from <= j < idx ==> P::spec_matches(#[trigger] s[j]),
        !P::spec_matches(s[idx]),
    ensures
        spec_first_bad_char::<P>(s, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(P::spec_matches(s[from]));
        lemma_first_bad_char_exact::<P>(s, from + 1, idx);
    }
}

/// Verified single-pass character scan returning `Ok(())` when every char in
/// `s` satisfies `P`, or `Err(byte_offset)` at the first failing char.
fn scan_each_char<P: CharPredicate>(s: &str) -> (res: Result<(), usize>)
    ensures
        res.is_ok() <==> (forall|i: int| 0 <= i < s@.len() ==> P::spec_matches(#[trigger] s@[i])),
        match res {
            Ok(()) => true,
            Err(offset) => offset as int == encode_utf8(
                s@.subrange(0, spec_first_bad_char::<P>(s@, 0)),
            ).len(),
        },
{
    let bytes = s.as_bytes();
    let _byte_len = bytes.len();
    let mut iter = s.chars();
    let mut byte_pos: usize = 0;
    let ghost mut char_idx: int = 0;

    loop
        invariant
            _byte_len as int == s.spec_bytes().len(),
            0 <= char_idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(char_idx, s@.len() as int),
            byte_pos as int == encode_utf8(s@.subrange(0, char_idx)).len(),
            byte_pos <= _byte_len,
            forall|j: int| 0 <= j < char_idx ==> P::spec_matches(#[trigger] s@[j]),
        decreases s@.len() - char_idx,
    {
        if let Some(ch) = iter.next() {
            let ok = P::test(ch);
            proof {
                assert(ch == s@[char_idx]);
            }
            if !ok {
                proof {
                    lemma_first_bad_char_exact::<P>(s@, 0, char_idx);
                    assert(!P::spec_matches(s@[char_idx]));
                }
                return Err(byte_pos);
            }
            let step = ch.len_utf8();
            proof {
                assert(s@.subrange(0, char_idx).push(ch) =~= s@.subrange(0, char_idx + 1));
                encode_utf8_push(s@.subrange(0, char_idx), ch);
                assert(s@.subrange(0, char_idx + 1) + s@.subrange(char_idx + 1, s@.len() as int)
                    =~= s@);
                encode_utf8_concat(
                    s@.subrange(0, char_idx + 1),
                    s@.subrange(char_idx + 1, s@.len() as int),
                );
                assert(byte_pos as int + step as int == encode_utf8(
                    s@.subrange(0, char_idx + 1),
                ).len());
                assert(byte_pos as int + step as int <= _byte_len as int);
                char_idx = char_idx + 1;
                assert(iter.remaining() =~= s@.subrange(char_idx, s@.len() as int));
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "Verus proves byte_pos + step <= byte_len <= usize::MAX"
            )]
            {
                byte_pos += step;
            }
        } else {
            proof {
                assert(char_idx == s@.len());
            }
            return Ok(());
        }
    }
}

/// Verified single-pass Unicode scalar count over `s`.
fn count_chars(s: &str) -> (count: usize)
    ensures
        count as int == s@.len(),
{
    let bytes = s.as_bytes();
    let _byte_len = bytes.len();
    let mut iter = s.chars();
    let mut count: usize = 0;

    loop
        invariant
            _byte_len as int == s.spec_bytes().len(),
            0 <= count as int <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(count as int, s@.len() as int),
        decreases s@.len() - count as int,
    {
        if iter.next().is_some() {
            proof {
                lemma_char_len_le_utf8_len(s@);
                assert(count as int + 1 <= s@.len() <= _byte_len as int);
                assert(iter.remaining() =~= s@.subrange(count as int + 1, s@.len() as int));
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "Verus proves count + 1 <= s@.len() <= byte_len <= usize::MAX"
            )]
            {
                count += 1;
            }
        } else {
            return count;
        }
    }
}

// ─── String Validation Rules (`PureFilter`) ─────────────────────────────────
/// Inclusive Unicode scalar count bound `MIN..=MAX` (`VS-PRIM-03`,
/// `ARC-L1-02`).
///
/// Enforces `MIN <= MAX` at compile time via [`LenGate`]:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::LenChars;
///
/// let _ = Refined::<String, LenChars<5, 3>>::try_new("abcd".to_string());
/// ```
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{LenChars, StringError};
///
/// let ok = Refined::<&str, LenChars<1, 3>>::try_new("é").unwrap();
/// assert_eq!(*ok.as_inner(), "é");
///
/// let err = Refined::<String, LenChars<2, 3>>::try_new("é".to_string()).unwrap_err();
/// assert_eq!(err, StringError::CharCountOutOfRange { actual: 1 });
/// ```
pub struct LenChars<const MIN: usize, const MAX: usize>;

impl<S: StrCarrier, const MIN: usize, const MAX: usize> SpecRule<S> for LenChars<MIN, MAX> {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        MIN <= MAX
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        MIN as int <= raw.len() && raw.len() <= MAX as int
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        MIN as int <= val.len() && val.len() <= MAX as int
    }

    open spec fn spec_error(raw: Seq<char>) -> SpecStringError {
        SpecStringError::CharCountOutOfRange { actual: raw.len() as int }
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> Rule<S> for LenChars<MIN, MAX> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        force_gate::<LenGate<MIN, MAX>>();
        let actual = count_chars(raw.as_str());
        if actual < MIN || actual > MAX {
            Err(StringError::CharCountOutOfRange { actual })
        } else {
            Ok(raw)
        }
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> PureSealed<S> for LenChars<MIN, MAX> {

}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> PureFilter<S> for LenChars<MIN, MAX> {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Inclusive UTF-8 byte length bound `MIN..=MAX` (`VS-PRIM-03`, `ARC-L1-02`).
///
/// Enforces `MIN <= MAX` at compile time via [`LenGate`]:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::LenBytes;
///
/// let _ = Refined::<String, LenBytes<5, 3>>::try_new("abcd".to_string());
/// ```
///
/// # Examples
///
/// ```
/// use vs_core::Refined;
/// use vs_core::primitive::{LenBytes, StringError};
///
/// let err = Refined::<&str, LenBytes<1, 1>>::try_new("é").unwrap_err();
/// assert_eq!(err, StringError::ByteLenOutOfRange { actual: 2 });
/// ```
pub struct LenBytes<const MIN: usize, const MAX: usize>;

impl<S: StrCarrier, const MIN: usize, const MAX: usize> SpecRule<S> for LenBytes<MIN, MAX> {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        MIN <= MAX
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        let len = encode_utf8(raw).len();
        MIN as int <= len && len <= MAX as int
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        let len = encode_utf8(val).len();
        MIN as int <= len && len <= MAX as int
    }

    open spec fn spec_error(raw: Seq<char>) -> SpecStringError {
        SpecStringError::ByteLenOutOfRange { actual: encode_utf8(raw).len() as int }
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> Rule<S> for LenBytes<MIN, MAX> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        force_gate::<LenGate<MIN, MAX>>();
        let bytes = raw.as_str().as_bytes();
        let actual = bytes.len();
        if actual < MIN || actual > MAX {
            Err(StringError::ByteLenOutOfRange { actual })
        } else {
            Ok(raw)
        }
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> PureSealed<S> for LenBytes<MIN, MAX> {

}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> PureFilter<S> for LenBytes<MIN, MAX> {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Non-empty string rule rejecting `""` (`VS-PRIM-03`, `ARC-L1-02`).
pub struct NonEmpty;

impl<S: StrCarrier> SpecRule<S> for NonEmpty {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        raw.len() > 0
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        val.len() > 0
    }

    open spec fn spec_error(_raw: Seq<char>) -> SpecStringError {
        SpecStringError::Empty
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl<S: StrCarrier> Rule<S> for NonEmpty {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        if raw.as_str().is_empty() {
            Err(StringError::Empty)
        } else {
            Ok(raw)
        }
    }
}

impl<S: StrCarrier> PureSealed<S> for NonEmpty {

}

impl<S: StrCarrier> PureFilter<S> for NonEmpty {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Per-character predicate rule: every character must satisfy `P`
/// (`VS-PRIM-03`, `ARC-L1-02`).
///
/// Reports [`StringError::BadChar`] with the UTF-8 byte offset of the first
/// failing character. Vacuously admits the empty string.
#[verifier::reject_recursive_types(P)]
pub struct EachChar<P>(RuleMarker<P>);

impl<S: StrCarrier, P: CharPredicate> SpecRule<S> for EachChar<P> {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        forall|i: int| 0 <= i < raw.len() ==> P::spec_matches(#[trigger] raw[i])
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        forall|i: int| 0 <= i < val.len() ==> P::spec_matches(#[trigger] val[i])
    }

    open spec fn spec_error(raw: Seq<char>) -> SpecStringError {
        SpecStringError::BadChar {
            offset: encode_utf8(raw.subrange(0, spec_first_bad_char::<P>(raw, 0))).len() as int,
        }
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl<S: StrCarrier, P: CharPredicate> Rule<S> for EachChar<P> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        match scan_each_char::<P>(raw.as_str()) {
            Ok(()) => Ok(raw),
            Err(offset) => Err(StringError::BadChar { offset }),
        }
    }
}

impl<S: StrCarrier, P: CharPredicate> PureSealed<S> for EachChar<P> {

}

impl<S: StrCarrier, P: CharPredicate> PureFilter<S> for EachChar<P> {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Leading-character predicate rule: if non-empty, the first character must
/// satisfy `P` (`VS-PRIM-03`, `ARC-L1-02`).
///
/// Vacuously admits the empty string; compose with [`NonEmpty`] or
/// [`LenChars`] when empty strings must be rejected.
#[verifier::reject_recursive_types(P)]
pub struct FirstChar<P>(RuleMarker<P>);

impl<S: StrCarrier, P: CharPredicate> SpecRule<S> for FirstChar<P> {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        raw.len() == 0 || P::spec_matches(raw[0])
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        val.len() == 0 || P::spec_matches(val[0])
    }

    open spec fn spec_error(_raw: Seq<char>) -> SpecStringError {
        SpecStringError::BadFirstChar
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl<S: StrCarrier, P: CharPredicate> Rule<S> for FirstChar<P> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        let mut iter = raw.as_str().chars();
        let Some(ch) = iter.next() else {
            proof {
                assert(raw.model().len() == 0);
            }
            return Ok(raw);
        };
        let ok = P::test(ch);
        proof {
            assert(raw.model().len() > 0);
            assert(ch == raw.model()[0]);
        }
        if !ok {
            return Err(StringError::BadFirstChar);
        }
        Ok(raw)
    }
}

impl<S: StrCarrier, P: CharPredicate> PureSealed<S> for FirstChar<P> {

}

impl<S: StrCarrier, P: CharPredicate> PureFilter<S> for FirstChar<P> {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Bounded single-line text: `1..=MAX` Unicode scalars, every scalar admitted
/// by [`PrintableLine`] (`ARC-L1-02`, `ARC-MIG-01`).
pub type BoundedLine<const MAX: usize> = crate::composition::And<
    LenChars<1, MAX>,
    EachChar<PrintableLine>,
>;

/// Bounded multi-line text: `1..=MAX` Unicode scalars, every scalar admitted
/// by [`PrintableMultiline`] (`ARC-L1-02`, `ARC-MIG-01`).
pub type BoundedText<const MAX: usize> = crate::composition::And<
    LenChars<1, MAX>,
    EachChar<PrintableMultiline>,
>;

// ─── Feature-Gated Fixed-Length Hex Rules (`feature = "hex"`) ───────────────
/// Fixed-length lowercase hex string: exactly `LEN` lowercase hex characters
/// (`'0'..='9'`, `'a'..='f'`). Available behind the `hex` feature (`ARC-L1-02`).
///
/// Enforces even `LEN` at compile time via [`EvenHexLenGate`]:
///
/// ```compile_fail
/// # #[cfg(feature = "hex")] {
/// use vs_core::Refined;
/// use vs_core::primitive::HexFixedLower;
///
/// let _ = Refined::<String, HexFixedLower<3>>::try_new("abc".to_string());
/// # }
/// # #[cfg(not(feature = "hex"))]
/// # compile_error!("feature hex disabled");
/// ```
#[cfg(feature = "hex")]
pub struct HexFixedLower<const LEN: usize>;

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> SpecRule<S> for HexFixedLower<LEN> {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        LEN % 2 == 0
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        encode_utf8(raw).len() == LEN as int && (forall|i: int|
            0 <= i < raw.len() ==> HexLowerChar::spec_matches(#[trigger] raw[i]))
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        encode_utf8(val).len() == LEN as int && (forall|i: int|
            0 <= i < val.len() ==> HexLowerChar::spec_matches(#[trigger] val[i]))
    }

    open spec fn spec_error(raw: Seq<char>) -> SpecStringError {
        if encode_utf8(raw).len() != LEN as int {
            SpecStringError::BadHexLength { actual: encode_utf8(raw).len() as int }
        } else {
            SpecStringError::BadChar {
                offset: encode_utf8(
                    raw.subrange(0, spec_first_bad_char::<HexLowerChar>(raw, 0)),
                ).len() as int,
            }
        }
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> Rule<S> for HexFixedLower<LEN> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        force_gate::<EvenHexLenGate<LEN>>();
        let s = raw.as_str();
        let bytes = s.as_bytes();
        let actual = bytes.len();
        if actual != LEN {
            return Err(StringError::BadHexLength { actual });
        }
        match scan_each_char::<HexLowerChar>(s) {
            Ok(()) => Ok(raw),
            Err(offset) => Err(StringError::BadChar { offset }),
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> PureSealed<S> for HexFixedLower<LEN> {

}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> PureFilter<S> for HexFixedLower<LEN> {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Fixed-length mixed-case hex string: exactly `LEN` ASCII hex characters
/// (`'0'..='9'`, `'A'..='F'`, `'a'..='f'`). Available behind the `hex` feature
/// (`ARC-L1-02`).
///
/// Enforces even `LEN` at compile time via [`EvenHexLenGate`]:
///
/// ```compile_fail
/// # #[cfg(feature = "hex")] {
/// use vs_core::Refined;
/// use vs_core::primitive::HexFixedAny;
///
/// let _ = Refined::<String, HexFixedAny<3>>::try_new("AbC".to_string());
/// # }
/// # #[cfg(not(feature = "hex"))]
/// # compile_error!("feature hex disabled");
/// ```
#[cfg(feature = "hex")]
pub struct HexFixedAny<const LEN: usize>;

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> SpecRule<S> for HexFixedAny<LEN> {
    type Error = StringError;

    open spec fn rule_wf() -> bool {
        LEN % 2 == 0
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        encode_utf8(raw).len() == LEN as int && (forall|i: int|
            0 <= i < raw.len() ==> HexChar::spec_matches(#[trigger] raw[i]))
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        encode_utf8(val).len() == LEN as int && (forall|i: int|
            0 <= i < val.len() ==> HexChar::spec_matches(#[trigger] val[i]))
    }

    open spec fn spec_error(raw: Seq<char>) -> SpecStringError {
        if encode_utf8(raw).len() != LEN as int {
            SpecStringError::BadHexLength { actual: encode_utf8(raw).len() as int }
        } else {
            SpecStringError::BadChar {
                offset: encode_utf8(
                    raw.subrange(0, spec_first_bad_char::<HexChar>(raw, 0)),
                ).len() as int,
            }
        }
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> Rule<S> for HexFixedAny<LEN> {
    #[inline]
    fn refine(raw: S) -> (res: Result<S, StringError>) {
        force_gate::<EvenHexLenGate<LEN>>();
        let s = raw.as_str();
        let bytes = s.as_bytes();
        let actual = bytes.len();
        if actual != LEN {
            return Err(StringError::BadHexLength { actual });
        }
        match scan_each_char::<HexChar>(s) {
            Ok(()) => Ok(raw),
            Err(offset) => Err(StringError::BadChar { offset }),
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> PureSealed<S> for HexFixedAny<LEN> {

}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> PureFilter<S> for HexFixedAny<LEN> {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

/// Fixed-length hex string canonicalised to lowercase: admits any ASCII hex
/// case and stores canonical lowercase (`ARC-L1-02`).
#[cfg(feature = "hex")]
pub type HexFixedNormalized<const LEN: usize> = crate::transform::AsciiLowercase<HexFixedAny<LEN>>;

} // verus!

impl fmt::Display for StringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::CharCountOutOfRange { actual } => {
                write!(f, "character count {actual} not in admissible range")
            }
            Self::ByteLenOutOfRange { actual } => {
                write!(f, "byte length {actual} not in admissible range")
            }
            Self::Empty => f.write_str("empty string"),
            Self::BadChar { offset } => {
                write!(f, "character at byte offset {offset} not admissible")
            }
            Self::BadFirstChar => f.write_str("first character not admissible"),
            Self::BadHexLength { actual } => {
                write!(
                    f,
                    "hex string length {actual} does not match expected length"
                )
            }
        }
    }
}

impl core::error::Error for StringError {}

/// Construct a [`CharLiteral`] predicate type from a Rust `char` literal
/// (`ARC-L1-02`, `VS-VERUS-01`).
///
/// Expands to a `u32` const generic (`CharLiteral<{ ... }>`) so concrete
/// instantiations verify cleanly under Verus without `const CH: char` generics
/// or proc-macro dependencies.
///
/// # Examples
///
/// ```
/// use vs_core::{AsciiAlphanumeric, CharEither, CharPredicate, char_literal};
///
/// type SlugChar = CharEither<AsciiAlphanumeric, char_literal!('-')>;
///
/// assert!(SlugChar::test('a'));
/// assert!(SlugChar::test('-'));
/// assert!(!SlugChar::test('_'));
/// ```
///
/// Non-`char` literals fail at compile time:
///
/// ```compile_fail
/// use vs_core::{CharPredicate, char_literal};
///
/// type Bad = char_literal!(45);
/// let _ = Bad::test('-');
/// ```
///
/// ```compile_fail
/// use vs_core::{CharPredicate, char_literal};
///
/// type Bad = char_literal!("a");
/// let _ = Bad::test('a');
/// ```
#[macro_export]
macro_rules! char_literal {
    ($ch:literal) => {
        $crate::CharLiteral<{ $crate::primitive::string::__char_code($ch) }>
    };
}
