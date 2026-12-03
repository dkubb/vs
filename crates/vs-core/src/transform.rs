//! Layer 1 verified canonicalising string transformers, `Preserves*`, and
//! `StableUnder*` (`ARC-L1-02`, `ARC-L0-02`).
//!
//! Satisfies `VS-CORE-01`, `VS-VERUS-02`, `VS-VERUS-03`, and `VS-VERUS-04`.
//!
//! Transformers canonicalise raw input *before* delegating to an inner rule `R`:
//!
//! - [`Trim<R>`] strips leading and trailing Unicode `White_Space` across every
//!   [`StrCarrier`] (`String`, `&str`, `Box<str>`, `Cow<'_, str>`).
//! - [`AsciiLowercase<R>`] and [`AsciiUppercase<R>`] fold ASCII letters across
//!   owned / copy-on-write string carriers [`crate::primitive::OwnedStrCarrier`] (`String`,
//!   `Box<str>`, `Cow<'_, str>` — deliberately excluding `&str`).
//!
//! Whole-pipeline idempotence (`VS-CORE-01`) is enforced at compile time via
//! [`PreservesTrimmed`], [`PreservesAsciiLowercase`], and
//! [`PreservesAsciiUppercase`], together with [`crate::PipelineCompatible`] on
//! [`crate::And`] / [`crate::All`].

use crate::composition::{
    All, AllLift, And, AndLift, Any, ErrorLift, LiftErr, MapErr, Or, OrCompatible,
    PipelineCompatible,
};
use crate::kernel::laws::{PureFilter, VerifiedErrorMapper};
use crate::kernel::traits::{Check, Filter, Model, Rule, SpecRule, StableModel, VerifiedClone};
use crate::primitive::string::{
    CharPredicate, CharStableUnderAsciiLowercase, CharStableUnderAsciiUppercase, EachChar,
    FirstChar, LenBytes, LenChars, NonEmpty, RejectsTrimWhitespace, StrCarrier,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{HexFixedAny, HexFixedLower};
use crate::trusted_std::{RuleMarker, string_into_boxed_str};
use alloc::borrow::{Cow, ToOwned};
use alloc::boxed::Box;
use alloc::string::String;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_only)]
use vstd::utf8::{
    encode_scalar, encode_utf8, encode_utf8_concat, encode_utf8_decode_utf8,
    encode_utf8_first_scalar, encode_utf8_push, encode_utf8_valid_utf8, is_char_boundary,
    is_char_boundary_iff_not_is_continuation_byte, is_char_boundary_start_end_of_seq,
    pop_first_scalar, valid_utf8, valid_utf8_split,
};

verus! {

// ─── Pure Seq<char> Unicode White_Space Trim Specifications & Lemmas ────────
/// Strip leading Unicode `White_Space` characters from `s`.
pub open spec fn spec_trim_start(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        spec_trim_start(s.drop_first())
    } else {
        s
    }
}

/// Strip trailing Unicode `White_Space` characters from `s`.
pub open spec fn spec_trim_end(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        spec_trim_end(s.drop_last())
    } else {
        s
    }
}

/// Canonical Unicode `White_Space` trim over `Seq<char>`.
pub open spec fn spec_trim(s: Seq<char>) -> Seq<char> {
    spec_trim_end(spec_trim_start(s))
}

/// Exact fixed-point predicate for [`spec_trim`]: empty or neither leading nor
/// trailing Unicode `White_Space`.
pub open spec fn spec_is_trimmed(s: Seq<char>) -> bool {
    s.len() == 0 || (!is_white_space(s[0]) && !is_white_space(s.last()))
}

proof fn lemma_trim_start_all_whitespace(s: Seq<char>)
    requires
        forall|k: int| 0 <= k < s.len() ==> is_white_space(#[trigger] s[k]),
    ensures
        spec_trim_start(s) == Seq::<char>::empty(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= Seq::<char>::empty());
    } else {
        assert(is_white_space(s[0]));
        let rest = s.drop_first();
        assert forall|k: int| 0 <= k < rest.len() implies is_white_space(#[trigger] rest[k]) by {
            assert(rest[k] == s[k + 1]);
        }
        lemma_trim_start_all_whitespace(rest);
    }
}

proof fn lemma_trim_all_whitespace(s: Seq<char>)
    requires
        forall|k: int| 0 <= k < s.len() ==> is_white_space(#[trigger] s[k]),
    ensures
        spec_trim(s) == Seq::<char>::empty(),
{
    lemma_trim_start_all_whitespace(s);
}

proof fn lemma_trim_start_at(s: Seq<char>, start: int)
    requires
        0 <= start < s.len(),
        forall|k: int| 0 <= k < start ==> is_white_space(#[trigger] s[k]),
        !is_white_space(s[start]),
    ensures
        spec_trim_start(s) == s.subrange(start, s.len() as int),
    decreases start,
{
    if start == 0 {
        assert(s =~= s.subrange(0, s.len() as int));
    } else {
        assert(is_white_space(s[0]));
        let rest = s.drop_first();
        assert forall|k: int| 0 <= k < start - 1 implies is_white_space(#[trigger] rest[k]) by {
            assert(rest[k] == s[k + 1]);
        }
        assert(rest[start - 1] == s[start]);
        lemma_trim_start_at(rest, start - 1);
        assert(rest.subrange(start - 1, rest.len() as int) =~= s.subrange(start, s.len() as int));
    }
}

proof fn lemma_trim_end_at(s: Seq<char>, end: int)
    requires
        0 < end <= s.len(),
        !is_white_space(s[end - 1]),
        forall|k: int| end <= k < s.len() ==> is_white_space(#[trigger] s[k]),
    ensures
        spec_trim_end(s) == s.subrange(0, end),
    decreases s.len() - end,
{
    if end == s.len() {
        assert(s.last() == s[end - 1]);
        assert(s =~= s.subrange(0, end));
    } else {
        assert(is_white_space(s.last()));
        let init = s.drop_last();
        assert forall|k: int| end <= k < init.len() implies is_white_space(#[trigger] init[k]) by {
            assert(init[k] == s[k]);
        }
        assert(init[end - 1] == s[end - 1]);
        lemma_trim_end_at(init, end);
        assert(init.subrange(0, end) =~= s.subrange(0, end));
    }
}

proof fn lemma_trim_subrange(s: Seq<char>, start: int, end: int)
    requires
        0 <= start < end <= s.len(),
        forall|k: int| 0 <= k < start ==> is_white_space(#[trigger] s[k]),
        !is_white_space(s[start]),
        !is_white_space(s[end - 1]),
        forall|k: int| end <= k < s.len() ==> is_white_space(#[trigger] s[k]),
    ensures
        spec_trim(s) == s.subrange(start, end),
{
    lemma_trim_start_at(s, start);
    let t = s.subrange(start, s.len() as int);
    assert(t[end - start - 1] == s[end - 1]);
    assert forall|k: int| end - start <= k < t.len() implies is_white_space(#[trigger] t[k]) by {
        assert(t[k] == s[start + k]);
    }
    lemma_trim_end_at(t, end - start);
    assert(t.subrange(0, end - start) =~= s.subrange(start, end));
}

proof fn lemma_trim_start_not_leading_ws(s: Seq<char>)
    ensures
        spec_trim_start(s).len() == 0 || !is_white_space(spec_trim_start(s)[0]),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        lemma_trim_start_not_leading_ws(s.drop_first());
    }
}

proof fn lemma_trim_end_preserves_head_and_trims_tail(s: Seq<char>)
    requires
        s.len() == 0 || !is_white_space(s[0]),
    ensures
        spec_is_trimmed(spec_trim_end(s)),
        s.len() > 0 ==> (spec_trim_end(s).len() > 0 && spec_trim_end(s)[0] == s[0]),
    decreases s.len(),
{
    if s.len() == 0 {
    } else if !is_white_space(s.last()) {
    } else {
        assert(s.len() > 1);
        let init = s.drop_last();
        assert(init[0] == s[0]);
        lemma_trim_end_preserves_head_and_trims_tail(init);
    }
}

/// Soundness of [`spec_trim`]: every output satisfies [`spec_is_trimmed`].
pub proof fn lemma_trim_is_trimmed(s: Seq<char>)
    ensures
        spec_is_trimmed(spec_trim(s)),
{
    lemma_trim_start_not_leading_ws(s);
    lemma_trim_end_preserves_head_and_trims_tail(spec_trim_start(s));
}

/// Fixed-point idempotence of [`spec_trim`] on already-trimmed sequences.
pub proof fn lemma_trimmed_idempotent(s: Seq<char>)
    requires
        spec_is_trimmed(s),
    ensures
        spec_trim(s) == s,
{
}

proof fn lemma_trim_start_chars_in_source(s: Seq<char>, i: int)
    requires
        0 <= i < spec_trim_start(s).len(),
    ensures
        exists|j: int| 0 <= j < s.len() && spec_trim_start(s)[i] == #[trigger] s[j],
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        let rest = s.drop_first();
        lemma_trim_start_chars_in_source(rest, i);
        let j = choose|j: int| 0 <= j < rest.len() && spec_trim_start(rest)[i] == rest[j];
        assert(s[j + 1] == rest[j]);
    } else {
        assert(s[i] == spec_trim_start(s)[i]);
    }
}

proof fn lemma_trim_end_chars_in_source(s: Seq<char>, i: int)
    requires
        0 <= i < spec_trim_end(s).len(),
    ensures
        exists|j: int| 0 <= j < s.len() && spec_trim_end(s)[i] == #[trigger] s[j],
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        let init = s.drop_last();
        lemma_trim_end_chars_in_source(init, i);
        let j = choose|j: int| 0 <= j < init.len() && spec_trim_end(init)[i] == init[j];
        assert(s[j] == init[j]);
    } else {
        assert(s[i] == spec_trim_end(s)[i]);
    }
}

/// Every character in `spec_trim(s)` appears in `s`.
pub proof fn lemma_trim_chars_in_source(s: Seq<char>, i: int)
    requires
        0 <= i < spec_trim(s).len(),
    ensures
        exists|j: int| 0 <= j < s.len() && spec_trim(s)[i] == #[trigger] s[j],
{
    let t = spec_trim_start(s);
    lemma_trim_end_chars_in_source(t, i);
    let k = choose|k: int| 0 <= k < t.len() && spec_trim_end(t)[i] == t[k];
    lemma_trim_start_chars_in_source(s, k);
}

/// If `s` is non-empty and its head is not Unicode whitespace, trimming
/// preserves its head character.
pub proof fn lemma_trim_preserves_non_ws_head(s: Seq<char>)
    requires
        s.len() > 0,
        !is_white_space(s[0]),
    ensures
        spec_trim(s).len() > 0,
        spec_trim(s)[0] == s[0],
{
    lemma_trim_end_preserves_head_and_trims_tail(s);
}

// ─── Pure ASCII Case-Folding Specifications & Lemmas ────────────────────────
/// Spec-level ASCII lowercasing on a single Unicode scalar (`'A'..='Z'` -> `'a'..='z'`).
pub open spec fn spec_char_to_ascii_lowercase(c: char) -> char {
    if 'A' <= c && c <= 'Z' {
        ((c as u32) + 32) as char
    } else {
        c
    }
}

/// Spec-level ASCII uppercasing on a single Unicode scalar (`'a'..='z'` -> `'A'..='Z'`).
pub open spec fn spec_char_to_ascii_uppercase(c: char) -> char {
    if 'a' <= c && c <= 'z' {
        ((c as u32) - 32) as char
    } else {
        c
    }
}

/// Spec-level ASCII lowercasing over `Seq<char>`.
pub open spec fn spec_ascii_lowercase(s: Seq<char>) -> Seq<char> {
    Seq::new(s.len(), |i: int| spec_char_to_ascii_lowercase(s[i]))
}

/// Spec-level ASCII uppercasing over `Seq<char>`.
pub open spec fn spec_ascii_uppercase(s: Seq<char>) -> Seq<char> {
    Seq::new(s.len(), |i: int| spec_char_to_ascii_uppercase(s[i]))
}

/// Exact fixed-point predicate for [`spec_ascii_lowercase`]: contains no ASCII
/// uppercase letter `'A'..='Z'`.
pub open spec fn spec_is_ascii_lowercase(s: Seq<char>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !('A' <= (#[trigger] s[i]) && s[i] <= 'Z')
}

/// Exact fixed-point predicate for [`spec_ascii_uppercase`]: contains no ASCII
/// lowercase letter `'a'..='z'`.
pub open spec fn spec_is_ascii_uppercase(s: Seq<char>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !('a' <= (#[trigger] s[i]) && s[i] <= 'z')
}

/// Soundness of [`spec_ascii_lowercase`]: every output satisfies
/// [`spec_is_ascii_lowercase`].
pub proof fn lemma_ascii_lowercase_is_lowercase(s: Seq<char>)
    ensures
        spec_is_ascii_lowercase(spec_ascii_lowercase(s)),
{
}

/// Fixed-point idempotence of [`spec_ascii_lowercase`] on already-lowercased
/// sequences.
pub proof fn lemma_ascii_lowercase_idempotent(s: Seq<char>)
    requires
        spec_is_ascii_lowercase(s),
    ensures
        spec_ascii_lowercase(s) == s,
{
    assert(spec_ascii_lowercase(s) =~= s);
}

/// Soundness of [`spec_ascii_uppercase`]: every output satisfies
/// [`spec_is_ascii_uppercase`].
pub proof fn lemma_ascii_uppercase_is_uppercase(s: Seq<char>)
    ensures
        spec_is_ascii_uppercase(spec_ascii_uppercase(s)),
{
}

/// Fixed-point idempotence of [`spec_ascii_uppercase`] on already-uppercased
/// sequences.
pub proof fn lemma_ascii_uppercase_idempotent(s: Seq<char>)
    requires
        spec_is_ascii_uppercase(s),
    ensures
        spec_ascii_uppercase(s) == s,
{
    assert(spec_ascii_uppercase(s) =~= s);
}

/// ASCII lowercasing preserves UTF-8 byte length.
pub proof fn lemma_ascii_lowercase_preserves_utf8_len(s: Seq<char>)
    ensures
        encode_utf8(spec_ascii_lowercase(s)).len() == encode_utf8(s).len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(spec_ascii_lowercase(s) =~= s);
    } else {
        let init = s.drop_last();
        let last = s.last();
        let lo = spec_ascii_lowercase(s);
        let lo_init = spec_ascii_lowercase(init);
        let lo_last = spec_char_to_ascii_lowercase(last);
        assert(init.push(last) =~= s);
        assert(lo_init.push(lo_last) =~= lo);
        encode_utf8_push(init, last);
        encode_utf8_push(lo_init, lo_last);
        lemma_ascii_lowercase_preserves_utf8_len(init);
        assert(encode_scalar(lo_last as u32).len() == encode_scalar(last as u32).len());
    }
}

/// ASCII uppercasing preserves UTF-8 byte length.
pub proof fn lemma_ascii_uppercase_preserves_utf8_len(s: Seq<char>)
    ensures
        encode_utf8(spec_ascii_uppercase(s)).len() == encode_utf8(s).len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(spec_ascii_uppercase(s) =~= s);
    } else {
        let init = s.drop_last();
        let last = s.last();
        let up = spec_ascii_uppercase(s);
        let up_init = spec_ascii_uppercase(init);
        let up_last = spec_char_to_ascii_uppercase(last);
        assert(init.push(last) =~= s);
        assert(up_init.push(up_last) =~= up);
        encode_utf8_push(init, last);
        encode_utf8_push(up_init, up_last);
        lemma_ascii_uppercase_preserves_utf8_len(init);
        assert(encode_scalar(up_last as u32).len() == encode_scalar(last as u32).len());
    }
}

/// ASCII lowercasing preserves [`spec_is_trimmed`].
pub proof fn lemma_ascii_lowercase_preserves_trimmed(s: Seq<char>)
    requires
        spec_is_trimmed(s),
    ensures
        spec_is_trimmed(spec_ascii_lowercase(s)),
{
    if s.len() > 0 {
        assert(spec_ascii_lowercase(s)[0] == spec_char_to_ascii_lowercase(s[0]));
        assert(spec_ascii_lowercase(s).last() == spec_char_to_ascii_lowercase(s.last()));
    }
}

/// ASCII uppercasing preserves [`spec_is_trimmed`].
pub proof fn lemma_ascii_uppercase_preserves_trimmed(s: Seq<char>)
    requires
        spec_is_trimmed(s),
    ensures
        spec_is_trimmed(spec_ascii_uppercase(s)),
{
    if s.len() > 0 {
        assert(spec_ascii_uppercase(s)[0] == spec_char_to_ascii_uppercase(s[0]));
        assert(spec_ascii_uppercase(s).last() == spec_char_to_ascii_uppercase(s.last()));
    }
}

/// Trimming preserves [`spec_is_ascii_lowercase`].
pub proof fn lemma_trim_preserves_ascii_lowercase(s: Seq<char>)
    requires
        spec_is_ascii_lowercase(s),
    ensures
        spec_is_ascii_lowercase(spec_trim(s)),
{
    let t = spec_trim(s);
    assert forall|i: int| 0 <= i < t.len() implies !('A' <= (#[trigger] t[i]) && t[i] <= 'Z') by {
        lemma_trim_chars_in_source(s, i);
    }
}

/// Trimming preserves [`spec_is_ascii_uppercase`].
pub proof fn lemma_trim_preserves_ascii_uppercase(s: Seq<char>)
    requires
        spec_is_ascii_uppercase(s),
    ensures
        spec_is_ascii_uppercase(spec_trim(s)),
{
    let t = spec_trim(s);
    assert forall|i: int| 0 <= i < t.len() implies !('a' <= (#[trigger] t[i]) && t[i] <= 'z') by {
        lemma_trim_chars_in_source(s, i);
    }
}

proof fn lemma_trim_start_commutes_ascii_lowercase(s: Seq<char>)
    ensures
        spec_trim_start(spec_ascii_lowercase(s)) == spec_ascii_lowercase(spec_trim_start(s)),
    decreases s.len(),
{
    let lo = spec_ascii_lowercase(s);
    if s.len() > 0 && is_white_space(s[0]) {
        assert(lo[0] == spec_char_to_ascii_lowercase(s[0]));
        assert(is_white_space(lo[0]));
        assert(lo.drop_first() =~= spec_ascii_lowercase(s.drop_first()));
        lemma_trim_start_commutes_ascii_lowercase(s.drop_first());
    } else if s.len() > 0 {
        assert(lo[0] == spec_char_to_ascii_lowercase(s[0]));
        assert(!is_white_space(lo[0]));
    }
}

proof fn lemma_trim_end_commutes_ascii_lowercase(s: Seq<char>)
    ensures
        spec_trim_end(spec_ascii_lowercase(s)) == spec_ascii_lowercase(spec_trim_end(s)),
    decreases s.len(),
{
    let lo = spec_ascii_lowercase(s);
    if s.len() > 0 && is_white_space(s.last()) {
        assert(lo.last() == spec_char_to_ascii_lowercase(s.last()));
        assert(is_white_space(lo.last()));
        assert(lo.drop_last() =~= spec_ascii_lowercase(s.drop_last()));
        lemma_trim_end_commutes_ascii_lowercase(s.drop_last());
    } else if s.len() > 0 {
        assert(lo.last() == spec_char_to_ascii_lowercase(s.last()));
        assert(!is_white_space(lo.last()));
    }
}

/// [`spec_trim`] and [`spec_ascii_lowercase`] commute on every `Seq<char>`.
pub proof fn lemma_trim_commutes_ascii_lowercase(s: Seq<char>)
    ensures
        spec_trim(spec_ascii_lowercase(s)) == spec_ascii_lowercase(spec_trim(s)),
{
    lemma_trim_start_commutes_ascii_lowercase(s);
    lemma_trim_end_commutes_ascii_lowercase(spec_trim_start(s));
}

proof fn lemma_trim_start_commutes_ascii_uppercase(s: Seq<char>)
    ensures
        spec_trim_start(spec_ascii_uppercase(s)) == spec_ascii_uppercase(spec_trim_start(s)),
    decreases s.len(),
{
    let up = spec_ascii_uppercase(s);
    if s.len() > 0 && is_white_space(s[0]) {
        assert(up[0] == spec_char_to_ascii_uppercase(s[0]));
        assert(is_white_space(up[0]));
        assert(up.drop_first() =~= spec_ascii_uppercase(s.drop_first()));
        lemma_trim_start_commutes_ascii_uppercase(s.drop_first());
    } else if s.len() > 0 {
        assert(up[0] == spec_char_to_ascii_uppercase(s[0]));
        assert(!is_white_space(up[0]));
    }
}

proof fn lemma_trim_end_commutes_ascii_uppercase(s: Seq<char>)
    ensures
        spec_trim_end(spec_ascii_uppercase(s)) == spec_ascii_uppercase(spec_trim_end(s)),
    decreases s.len(),
{
    let up = spec_ascii_uppercase(s);
    if s.len() > 0 && is_white_space(s.last()) {
        assert(up.last() == spec_char_to_ascii_uppercase(s.last()));
        assert(is_white_space(up.last()));
        assert(up.drop_last() =~= spec_ascii_uppercase(s.drop_last()));
        lemma_trim_end_commutes_ascii_uppercase(s.drop_last());
    } else if s.len() > 0 {
        assert(up.last() == spec_char_to_ascii_uppercase(s.last()));
        assert(!is_white_space(up.last()));
    }
}

/// [`spec_trim`] and [`spec_ascii_uppercase`] commute on every `Seq<char>`.
pub proof fn lemma_trim_commutes_ascii_uppercase(s: Seq<char>)
    ensures
        spec_trim(spec_ascii_uppercase(s)) == spec_ascii_uppercase(spec_trim(s)),
{
    lemma_trim_start_commutes_ascii_uppercase(s);
    lemma_trim_end_commutes_ascii_uppercase(spec_trim_start(s));
}

// ─── Pure UTF-8 Boundary & Injectivity Lemmas (from SPIKE-02) ───────────────
proof fn lemma_encode_utf8_char_boundary(a: Seq<char>, b: Seq<char>)
    ensures
        is_char_boundary(encode_utf8(a + b), encode_utf8(a).len() as int),
    decreases a.len(),
{
    broadcast use encode_utf8_valid_utf8;

    let ab = a + b;
    if a.len() == 0 {
        assert(encode_utf8(a).len() == 0);
    } else {
        assert(ab[0] == a[0]);
        assert(ab.drop_first() =~= a.drop_first() + b);
        encode_utf8_first_scalar(ab);
        encode_utf8_concat(a, b);
        assert(pop_first_scalar(encode_utf8(ab)) =~= encode_utf8(a.drop_first() + b));
        assert(encode_utf8(a).len() == encode_scalar(a[0] as u32).len() + encode_utf8(
            a.drop_first(),
        ).len());
        lemma_encode_utf8_char_boundary(a.drop_first(), b);
    }
}

proof fn lemma_encode_utf8_subrange(s: Seq<char>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        encode_utf8(s.subrange(0, lo)).len() <= encode_utf8(s.subrange(0, hi)).len() <= encode_utf8(
            s,
        ).len(),
        is_char_boundary(encode_utf8(s), encode_utf8(s.subrange(0, lo)).len() as int),
        is_char_boundary(encode_utf8(s), encode_utf8(s.subrange(0, hi)).len() as int),
        encode_utf8(s).subrange(
            encode_utf8(s.subrange(0, lo)).len() as int,
            encode_utf8(s.subrange(0, hi)).len() as int,
        ) == encode_utf8(s.subrange(lo, hi)),
{
    let pre = s.subrange(0, lo);
    let mid = s.subrange(lo, hi);
    let suf = s.subrange(hi, s.len() as int);
    let pre_mid = s.subrange(0, hi);

    assert(pre + mid =~= pre_mid);
    assert(pre + (mid + suf) =~= s);
    assert(pre_mid + suf =~= s);

    encode_utf8_concat(pre, mid);
    encode_utf8_concat(pre_mid, suf);
    lemma_encode_utf8_char_boundary(pre, mid + suf);
    lemma_encode_utf8_char_boundary(pre_mid, suf);

    let b_pre = encode_utf8(pre);
    let b_mid = encode_utf8(mid);
    let b_suf = encode_utf8(suf);
    assert(encode_utf8(s) =~= (b_pre + b_mid) + b_suf);
    assert(((b_pre + b_mid) + b_suf).subrange(b_pre.len() as int, (b_pre + b_mid).len() as int)
        =~= b_mid);
}

proof fn lemma_encode_utf8_injective(a: Seq<char>, b: Seq<char>)
    requires
        encode_utf8(a) == encode_utf8(b),
    ensures
        a == b,
{
    encode_utf8_decode_utf8(a);
    encode_utf8_decode_utf8(b);
}

proof fn lemma_is_char_boundary_prefix(bytes: Seq<u8>, start: int, end: int)
    requires
        valid_utf8(bytes),
        0 <= start <= end <= bytes.len(),
        is_char_boundary(bytes, start),
        is_char_boundary(bytes, end),
    ensures
        is_char_boundary(bytes.subrange(0, end), start),
{
    valid_utf8_split(bytes, end);
    if start == end {
        is_char_boundary_start_end_of_seq(bytes.subrange(0, end));
    } else {
        is_char_boundary_iff_not_is_continuation_byte(bytes, start);
        is_char_boundary_iff_not_is_continuation_byte(bytes.subrange(0, end), start);
    }
}

// ─── Pure-Verus Executable Trim & Case-Folding Loops ────────────────────────
/// Compute exact UTF-8 byte boundaries `(start, end, byte_len)` of
/// `spec_trim(s@)` in a single O(n) pass over `s.chars()`.
pub(crate) fn trim_bounds(s: &str) -> (bounds: (usize, usize, usize))
    ensures
        bounds.2 as int == s.spec_bytes().len(),
        bounds.0 <= bounds.1 <= bounds.2,
        is_char_boundary(s.spec_bytes(), bounds.0 as int),
        is_char_boundary(s.spec_bytes(), bounds.1 as int),
        s.spec_bytes().subrange(bounds.0 as int, bounds.1 as int) == encode_utf8(spec_trim(s@)),
{
    let bytes = s.as_bytes();
    let byte_len = bytes.len();
    let mut iter = s.chars();
    let mut byte_pos: usize = 0;
    let mut start_byte: usize = 0;
    let mut end_byte: usize = 0;
    let mut seen_non_ws = false;

    let ghost mut char_idx: int = 0;
    let ghost mut start_char: int = 0;
    let ghost mut end_char: int = 0;

    loop
        invariant
            byte_len as int == s.spec_bytes().len(),
            0 <= char_idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(char_idx, s@.len() as int),
            byte_pos as int == encode_utf8(s@.subrange(0, char_idx)).len(),
            byte_pos <= byte_len,
            !seen_non_ws ==> (start_byte == 0 && end_byte == 0 && start_char == 0 && end_char == 0
                && (forall|k: int| 0 <= k < char_idx ==> is_white_space(#[trigger] s@[k]))),
            seen_non_ws ==> (0 <= start_char < end_char <= char_idx && start_byte as int
                == encode_utf8(s@.subrange(0, start_char)).len() && end_byte as int == encode_utf8(
                s@.subrange(0, end_char),
            ).len() && (forall|k: int| 0 <= k < start_char ==> is_white_space(#[trigger] s@[k]))
                && !is_white_space(s@[start_char]) && !is_white_space(s@[end_char - 1]) && (forall|
                k: int,
            |
                end_char <= k < char_idx ==> is_white_space(#[trigger] s@[k]))),
        decreases s@.len() - char_idx,
    {
        if let Some(c) = iter.next() {
            let step = c.len_utf8();
            proof {
                assert(c == s@[char_idx]);
                assert(s@.subrange(0, char_idx).push(c) =~= s@.subrange(0, char_idx + 1));
                encode_utf8_push(s@.subrange(0, char_idx), c);
                assert(s@.subrange(0, char_idx + 1) + s@.subrange(char_idx + 1, s@.len() as int)
                    =~= s@);
                encode_utf8_concat(
                    s@.subrange(0, char_idx + 1),
                    s@.subrange(char_idx + 1, s@.len() as int),
                );
                assert(byte_pos as int + step as int == encode_utf8(
                    s@.subrange(0, char_idx + 1),
                ).len());
                assert(byte_pos as int + step as int <= byte_len as int);
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "Verus proves byte_pos + step <= byte_len <= usize::MAX"
            )]
            let next_byte_pos = byte_pos + step;
            if !c.is_whitespace() {
                if !seen_non_ws {
                    proof {
                        start_char = char_idx;
                    }
                    seen_non_ws = true;
                    start_byte = byte_pos;
                }
                proof {
                    end_char = char_idx + 1;
                }
                end_byte = next_byte_pos;
            }
            proof {
                char_idx = char_idx + 1;
                assert(iter.remaining() =~= s@.subrange(char_idx, s@.len() as int));
            }
            byte_pos = next_byte_pos;
        } else {
            proof {
                assert(char_idx == s@.len());
                if !seen_non_ws {
                    lemma_trim_all_whitespace(s@);
                    encode_utf8_valid_utf8(s@);
                    is_char_boundary_start_end_of_seq(s.spec_bytes());
                    assert(s.spec_bytes().subrange(0, 0) =~= encode_utf8(Seq::<char>::empty()));
                } else {
                    lemma_trim_subrange(s@, start_char, end_char);
                    lemma_encode_utf8_subrange(s@, start_char, end_char);
                }
            }
            return (start_byte, end_byte, byte_len);
        }
    }
}

/// Slice `s` to the exact UTF-8 byte range `start..end` matching `spec_trim(s@)`.
#[cfg_attr(
    not(verus_only),
    expect(
        clippy::missing_const_for_fn,
        reason = "Verus verifies str::split_at in non-const exec mode"
    )
)]
fn slice_trimmed_subrange(s: &str, start: usize, end: usize) -> (out: &str)
    requires
        start <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
        is_char_boundary(s.spec_bytes(), end as int),
        s.spec_bytes().subrange(start as int, end as int) == encode_utf8(spec_trim(s@)),
    ensures
        out@ == spec_trim(s@),
{
    let (prefix, _) = s.split_at(end);
    proof {
        encode_utf8_valid_utf8(s@);
        lemma_is_char_boundary_prefix(s.spec_bytes(), start as int, end as int);
        assert(prefix.spec_bytes() == s.spec_bytes().subrange(0, end as int));
    }
    let (_, trimmed_slice) = prefix.split_at(start);
    proof {
        assert(trimmed_slice.spec_bytes() =~= s.spec_bytes().subrange(start as int, end as int));
        lemma_encode_utf8_injective(trimmed_slice@, spec_trim(s@));
    }
    trimmed_slice
}

/// Trim a borrowed `&str` with zero allocation.
pub(crate) fn trim_str_slice(s: &str) -> (out: &str)
    ensures
        out@ == spec_trim(s@),
{
    let (start, end, _byte_len) = trim_bounds(s);
    slice_trimmed_subrange(s, start, end)
}

/// Trim an owned `String`, avoiding reallocation when already trimmed.
pub(crate) fn trim_string(raw: String) -> (out: String)
    ensures
        out@ == spec_trim(raw@),
{
    let (start, end, byte_len) = trim_bounds(raw.as_str());
    if start == 0 && end == byte_len {
        proof {
            assert(encode_utf8(raw@).subrange(0, byte_len as int) =~= encode_utf8(raw@));
            lemma_encode_utf8_injective(raw@, spec_trim(raw@));
        }
        raw
    } else {
        slice_trimmed_subrange(raw.as_str(), start, end).to_owned()
    }
}

/// Trim a `Box<str>`, avoiding reallocation when already trimmed.
pub(crate) fn trim_box_str(value: Box<str>) -> (out: Box<str>)
    ensures
        out@ == spec_trim(value@),
{
    let (start, end, byte_len) = trim_bounds(StrCarrier::as_str(&value));
    if start == 0 && end == byte_len {
        proof {
            assert(encode_utf8(value@).subrange(0, byte_len as int) =~= encode_utf8(value@));
            lemma_encode_utf8_injective(value@, spec_trim(value@));
        }
        value
    } else {
        let s = StrCarrier::as_str(&value);
        let owned = slice_trimmed_subrange(s, start, end).to_owned();
        string_into_boxed_str(owned)
    }
}

/// Trim a `Cow<'_, str>`, keeping borrowed inputs borrowed with zero allocation.
pub(crate) fn trim_cow_str(raw: Cow<'_, str>) -> (out: Cow<'_, str>)
    ensures
        out@ == spec_trim(raw@),
{
    match raw {
        Cow::Borrowed(s) => Cow::Borrowed(trim_str_slice(s)),
        Cow::Owned(s) => Cow::Owned(trim_string(s)),
    }
}

#[expect(
    clippy::manual_range_contains,
    reason = "Verus verifies scalar range comparisons directly"
)]
#[inline]
fn is_ascii_lowercase_str(s: &str) -> (ok: bool)
    ensures
        ok <==> spec_is_ascii_lowercase(s@),
{
    let mut iter = s.chars();
    let ghost mut idx: int = 0;

    loop
        invariant
            0 <= idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(idx, s@.len() as int),
            forall|j: int| 0 <= j < idx ==> !('A' <= (#[trigger] s@[j]) && s@[j] <= 'Z'),
        decreases s@.len() - idx,
    {
        if let Some(ch) = iter.next() {
            let is_upper = 'A' <= ch && ch <= 'Z';
            proof {
                assert(ch == s@[idx]);
            }
            if is_upper {
                return false;
            }
            proof {
                idx = idx + 1;
                assert(iter.remaining() =~= s@.subrange(idx, s@.len() as int));
            }
            continue;
        }
        proof {
            assert(idx == s@.len());
        }
        return true;
    }
}

#[expect(
    clippy::manual_range_contains,
    reason = "Verus verifies scalar range comparisons directly"
)]
#[inline]
fn is_ascii_uppercase_str(s: &str) -> (ok: bool)
    ensures
        ok <==> spec_is_ascii_uppercase(s@),
{
    let mut iter = s.chars();
    let ghost mut idx: int = 0;

    loop
        invariant
            0 <= idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(idx, s@.len() as int),
            forall|j: int| 0 <= j < idx ==> !('a' <= (#[trigger] s@[j]) && s@[j] <= 'z'),
        decreases s@.len() - idx,
    {
        if let Some(ch) = iter.next() {
            let is_lower = 'a' <= ch && ch <= 'z';
            proof {
                assert(ch == s@[idx]);
            }
            if is_lower {
                return false;
            }
            proof {
                idx = idx + 1;
                assert(iter.remaining() =~= s@.subrange(idx, s@.len() as int));
            }
            continue;
        }
        proof {
            assert(idx == s@.len());
        }
        return true;
    }
}

#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    reason = "Verus verifies 'A'..='Z' scalar range so (c as u32) + 32 is in 0x61..=0x7A"
)]
#[inline]
const fn exec_char_to_ascii_lowercase(c: char) -> (out: char)
    ensures
        out == spec_char_to_ascii_lowercase(c),
{
    if 'A' <= c && c <= 'Z' {
        (((c as u32) + 32) as u8) as char
    } else {
        c
    }
}

#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    reason = "Verus verifies 'a'..='z' scalar range so (c as u32) - 32 is in 0x41..=0x5A"
)]
#[inline]
const fn exec_char_to_ascii_uppercase(c: char) -> (out: char)
    ensures
        out == spec_char_to_ascii_uppercase(c),
{
    if 'a' <= c && c <= 'z' {
        (((c as u32) - 32) as u8) as char
    } else {
        c
    }
}

fn build_ascii_lowercase_string(s: &str) -> (out: String)
    ensures
        out@ == spec_ascii_lowercase(s@),
{
    let mut out = String::new();
    let mut iter = s.chars();
    let ghost mut idx: int = 0;

    loop
        invariant
            0 <= idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(idx, s@.len() as int),
            out@ == spec_ascii_lowercase(s@).subrange(0, idx),
        decreases s@.len() - idx,
    {
        if let Some(ch) = iter.next() {
            let folded = exec_char_to_ascii_lowercase(ch);
            out.push(folded);
            proof {
                assert(ch == s@[idx]);
                assert(out@ =~= spec_ascii_lowercase(s@).subrange(0, idx + 1));
                idx = idx + 1;
                assert(iter.remaining() =~= s@.subrange(idx, s@.len() as int));
            }
            continue;
        }
        proof {
            assert(idx == s@.len());
            assert(out@ =~= spec_ascii_lowercase(s@));
        }
        return out;
    }
}

fn build_ascii_uppercase_string(s: &str) -> (out: String)
    ensures
        out@ == spec_ascii_uppercase(s@),
{
    let mut out = String::new();
    let mut iter = s.chars();
    let ghost mut idx: int = 0;

    loop
        invariant
            0 <= idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(idx, s@.len() as int),
            out@ == spec_ascii_uppercase(s@).subrange(0, idx),
        decreases s@.len() - idx,
    {
        if let Some(ch) = iter.next() {
            let folded = exec_char_to_ascii_uppercase(ch);
            out.push(folded);
            proof {
                assert(ch == s@[idx]);
                assert(out@ =~= spec_ascii_uppercase(s@).subrange(0, idx + 1));
                idx = idx + 1;
                assert(iter.remaining() =~= s@.subrange(idx, s@.len() as int));
            }
            continue;
        }
        proof {
            assert(idx == s@.len());
            assert(out@ =~= spec_ascii_uppercase(s@));
        }
        return out;
    }
}

/// Lowercase ASCII letters in `String`, avoiding allocation when already lowercase.
pub(crate) fn ascii_lowercase_string(raw: String) -> (out: String)
    ensures
        out@ == spec_ascii_lowercase(raw@),
{
    if is_ascii_lowercase_str(raw.as_str()) {
        proof {
            lemma_ascii_lowercase_idempotent(raw@);
        }
        raw
    } else {
        build_ascii_lowercase_string(raw.as_str())
    }
}

/// Lowercase ASCII letters in `Box<str>`, avoiding allocation when already lowercase.
pub(crate) fn ascii_lowercase_box_str(value: Box<str>) -> (out: Box<str>)
    ensures
        out@ == spec_ascii_lowercase(value@),
{
    let s = StrCarrier::as_str(&value);
    if is_ascii_lowercase_str(s) {
        proof {
            lemma_ascii_lowercase_idempotent(value@);
        }
        value
    } else {
        string_into_boxed_str(build_ascii_lowercase_string(s))
    }
}

/// Lowercase ASCII letters in `Cow<'_, str>`, keeping already-lowercase borrowed
/// inputs borrowed with zero allocation.
pub(crate) fn ascii_lowercase_cow_str(value: Cow<'_, str>) -> (out: Cow<'_, str>)
    ensures
        out@ == spec_ascii_lowercase(value@),
{
    let already_lower = is_ascii_lowercase_str(StrCarrier::as_str(&value));
    if already_lower {
        proof {
            lemma_ascii_lowercase_idempotent(value@);
        }
        value
    } else {
        Cow::Owned(build_ascii_lowercase_string(StrCarrier::as_str(&value)))
    }
}

/// Uppercase ASCII letters in `String`, avoiding allocation when already uppercase.
pub(crate) fn ascii_uppercase_string(raw: String) -> (out: String)
    ensures
        out@ == spec_ascii_uppercase(raw@),
{
    if is_ascii_uppercase_str(raw.as_str()) {
        proof {
            lemma_ascii_uppercase_idempotent(raw@);
        }
        raw
    } else {
        build_ascii_uppercase_string(raw.as_str())
    }
}

/// Uppercase ASCII letters in `Box<str>`, avoiding allocation when already uppercase.
pub(crate) fn ascii_uppercase_box_str(value: Box<str>) -> (out: Box<str>)
    ensures
        out@ == spec_ascii_uppercase(value@),
{
    let s = StrCarrier::as_str(&value);
    if is_ascii_uppercase_str(s) {
        proof {
            lemma_ascii_uppercase_idempotent(value@);
        }
        value
    } else {
        string_into_boxed_str(build_ascii_uppercase_string(s))
    }
}

/// Uppercase ASCII letters in `Cow<'_, str>`, keeping already-uppercase borrowed
/// inputs borrowed with zero allocation.
pub(crate) fn ascii_uppercase_cow_str(value: Cow<'_, str>) -> (out: Cow<'_, str>)
    ensures
        out@ == spec_ascii_uppercase(value@),
{
    let already_upper = is_ascii_uppercase_str(StrCarrier::as_str(&value));
    if already_upper {
        proof {
            lemma_ascii_uppercase_idempotent(value@);
        }
        value
    } else {
        Cow::Owned(build_ascii_uppercase_string(StrCarrier::as_str(&value)))
    }
}

// ─── Preservation Traits (`Preserves*`, `ARC-L1-02`, `VS-CORE-01`) ──────────
/// Verified preservation of `spec_is_trimmed` across an inner rule's
/// canonicalisation (`ARC-L1-02`, `VS-CORE-01`).
///
/// Required by [`Trim<R>`] so the inner rule cannot reintroduce leading or
/// trailing Unicode whitespace after trimming.
pub trait PreservesTrimmed<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Proves canonicalising an already-trimmed admissible string keeps it trimmed.
    proof fn lemma_preserves_trimmed(s: Seq<char>)
        requires
            Self::rule_wf(),
            spec_is_trimmed(s),
            Self::spec_admits(s),
        ensures
            spec_is_trimmed(Self::spec_canon(s)),
    ;
}

/// Verified preservation of `spec_is_ascii_lowercase` across an inner rule's
/// canonicalisation (`ARC-L1-02`, `VS-CORE-01`).
///
/// Required by [`AsciiLowercase<R>`] so the inner rule cannot reintroduce ASCII
/// uppercase letters after lowercasing.
pub trait PreservesAsciiLowercase<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Proves canonicalising an already-lowercased admissible string keeps it
    /// ASCII-lowercase.
    proof fn lemma_preserves_ascii_lowercase(s: Seq<char>)
        requires
            Self::rule_wf(),
            spec_is_ascii_lowercase(s),
            Self::spec_admits(s),
        ensures
            spec_is_ascii_lowercase(Self::spec_canon(s)),
    ;
}

/// Verified preservation of `spec_is_ascii_uppercase` across an inner rule's
/// canonicalisation (`ARC-L1-02`, `VS-CORE-01`).
///
/// Required by [`AsciiUppercase<R>`] so the inner rule cannot reintroduce ASCII
/// lowercase letters after uppercasing.
pub trait PreservesAsciiUppercase<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Proves canonicalising an already-uppercased admissible string keeps it
    /// ASCII-uppercase.
    proof fn lemma_preserves_ascii_uppercase(s: Seq<char>)
        requires
            Self::rule_wf(),
            spec_is_ascii_uppercase(s),
            Self::spec_admits(s),
        ensures
            spec_is_ascii_uppercase(Self::spec_canon(s)),
    ;
}

// ─── Stability Traits (`StableUnder*`, `ARC-L0-02`, `ARC-L1-02`) ────────────
/// Verified stability under Unicode `White_Space` trimming (`ARC-L0-02`,
/// `ARC-L1-02`).
///
/// Proves that whenever `s` is admissible under `Self`, `spec_trim(s)` is also
/// admissible under `Self`.
pub trait StableUnderTrim<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Proves `Self::spec_admits` is closed under [`spec_trim`].
    proof fn lemma_stable_under_trim(s: Seq<char>)
        requires
            Self::rule_wf(),
            Self::spec_admits(s),
        ensures
            Self::spec_admits(spec_trim(s)),
    ;
}

/// Verified stability under ASCII lowercasing (`ARC-L0-02`, `ARC-L1-02`).
///
/// Proves that whenever `s` is admissible under `Self`,
/// `spec_ascii_lowercase(s)` is also admissible under `Self`.
pub trait StableUnderAsciiLowercase<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Proves `Self::spec_admits` is closed under [`spec_ascii_lowercase`].
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>)
        requires
            Self::rule_wf(),
            Self::spec_admits(s),
        ensures
            Self::spec_admits(spec_ascii_lowercase(s)),
    ;
}

/// Verified stability under ASCII uppercasing (`ARC-L0-02`, `ARC-L1-02`).
///
/// Proves that whenever `s` is admissible under `Self`,
/// `spec_ascii_uppercase(s)` is also admissible under `Self`.
pub trait StableUnderAsciiUppercase<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Proves `Self::spec_admits` is closed under [`spec_ascii_uppercase`].
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>)
        requires
            Self::rule_wf(),
            Self::spec_admits(s),
        ensures
            Self::spec_admits(spec_ascii_uppercase(s)),
    ;
}

// ─── Canonicalising String Transformers (`Trim`, `AsciiLowercase`, `AsciiUppercase`) ─
/// Strip leading and trailing Unicode `White_Space` and delegate to `R`
/// (`ARC-L1-02`, `VS-CORE-01`).
///
/// Operates on every [`StrCarrier`] (`String`, `&str`, `Box<str>`,
/// `Cow<'_, str>`). Requires `R: PreservesTrimmed<S>` so the inner rule cannot
/// reintroduce surrounding whitespace.
///
/// # Whole-Pipeline Idempotence (`VS-CORE-01`)
///
/// Placing [`Trim`] on the left and a pure filter on the right compiles and
/// verifies:
///
/// ```
/// use vs_core::primitive::{LenChars, NonEmpty};
/// use vs_core::transform::Trim;
/// use vs_core::{And, Refined};
///
/// type TrimmedThree = And<Trim<NonEmpty>, LenChars<3, 3>>;
/// let ok = Refined::<String, TrimmedThree>::try_new("  abc  ".to_string()).unwrap();
/// assert_eq!(ok.as_inner(), "abc");
/// assert!(Refined::<String, TrimmedThree>::try_new(" a ".to_string()).is_err());
/// ```
///
/// Placing a length check on the left and [`Trim`] on the right is rejected at
/// compile time because `" a "` passes `LenChars<3, 3>` and trims to `"a"`,
/// breaking whole-pipeline idempotence:
///
/// ```compile_fail
/// use vs_core::primitive::{LenChars, NonEmpty};
/// use vs_core::transform::Trim;
/// use vs_core::{And, Refined};
///
/// type Invalid = And<LenChars<3, 3>, Trim<NonEmpty>>;
/// let _ = Refined::<String, Invalid>::try_new(" a ".to_string());
/// ```
#[verifier::reject_recursive_types(R)]
pub struct Trim<R>(RuleMarker<R>);

/// Lowercase ASCII letters (`'A'..='Z'` -> `'a'..='z'`) and delegate to `R`
/// (`ARC-L1-02`, `VS-CORE-01`).
///
/// Operates on owned / copy-on-write string carriers [`crate::primitive::OwnedStrCarrier`]
/// (`String`, `Box<str>`, `Cow<'_, str>`). Deliberately excluded from `&str`:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::NonEmpty;
/// use vs_core::transform::AsciiLowercase;
///
/// let _ = Refined::<&str, AsciiLowercase<NonEmpty>>::try_new("HELLO");
/// ```
///
/// Conflicting case-transformer stacking (`AsciiLowercase<AsciiUppercase<_>>`)
/// is rejected at compile time because [`AsciiUppercase`] does not implement
/// [`PreservesAsciiLowercase`]:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::NonEmpty;
/// use vs_core::transform::{AsciiLowercase, AsciiUppercase};
///
/// let _ = Refined::<String, AsciiLowercase<AsciiUppercase<NonEmpty>>>::try_new("hi".to_string());
/// ```
#[verifier::reject_recursive_types(R)]
pub struct AsciiLowercase<R>(RuleMarker<R>);

/// Uppercase ASCII letters (`'a'..='z'` -> `'A'..='Z'`) and delegate to `R`
/// (`ARC-L1-02`, `VS-CORE-01`).
///
/// Operates on owned / copy-on-write string carriers [`crate::primitive::OwnedStrCarrier`]
/// (`String`, `Box<str>`, `Cow<'_, str>`). Deliberately excluded from `&str`:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::NonEmpty;
/// use vs_core::transform::AsciiUppercase;
///
/// let _ = Refined::<&str, AsciiUppercase<NonEmpty>>::try_new("hello");
/// ```
///
/// Conflicting case-transformer stacking (`AsciiUppercase<AsciiLowercase<_>>`)
/// is rejected at compile time because [`AsciiLowercase`] does not implement
/// [`PreservesAsciiUppercase`]:
///
/// ```compile_fail
/// use vs_core::Refined;
/// use vs_core::primitive::NonEmpty;
/// use vs_core::transform::{AsciiLowercase, AsciiUppercase};
///
/// let _ = Refined::<String, AsciiUppercase<AsciiLowercase<NonEmpty>>>::try_new("hi".to_string());
/// ```
#[verifier::reject_recursive_types(R)]
pub struct AsciiUppercase<R>(RuleMarker<R>);

} // verus!

macro_rules! impl_trim_for_carrier {
    ([$($lt:lifetime,)?] $Carrier:ty, $trim_fn:ident) => {
        verus! {
        impl<$($lt,)? R: PreservesTrimmed<$Carrier>> SpecRule<$Carrier> for Trim<R> {
            type Error = R::Error;

            open spec fn rule_wf() -> bool {
                R::rule_wf()
            }

            open spec fn spec_admits(raw: Seq<char>) -> bool {
                R::spec_admits(spec_trim(raw))
            }

            open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
                R::spec_canon(spec_trim(raw))
            }

            open spec fn spec_carried(val: Seq<char>) -> bool {
                spec_is_trimmed(val) && R::spec_carried(val)
            }

            open spec fn spec_error(raw: Seq<char>) -> <R::Error as Model>::M {
                R::spec_error(spec_trim(raw))
            }

            proof fn lemma_canon_carried(raw: Seq<char>) {
                let trimmed = spec_trim(raw);
                lemma_trim_is_trimmed(raw);
                R::lemma_preserves_trimmed(trimmed);
                R::lemma_canon_carried(trimmed);
            }

            proof fn lemma_carried_admits(val: Seq<char>) {
                lemma_trimmed_idempotent(val);
                R::lemma_carried_admits(val);
            }

            proof fn lemma_carried_idempotent(val: Seq<char>) {
                lemma_trimmed_idempotent(val);
                R::lemma_carried_idempotent(val);
            }
        }

        impl<$($lt,)? R: Rule<$Carrier> + PreservesTrimmed<$Carrier>> Rule<$Carrier> for Trim<R> {
            #[inline]
            fn refine(raw: $Carrier) -> (res: Result<$Carrier, R::Error>) {
                let ghost raw_m = raw.model();
                let trimmed = $trim_fn(raw);
                proof {
                    lemma_trim_is_trimmed(raw_m);
                }
                match R::refine(trimmed) {
                    Ok(out) => {
                        proof {
                            R::lemma_preserves_trimmed(spec_trim(raw_m));
                        }
                        Ok(out)
                    },
                    Err(err) => Err(err),
                }
            }
        }
        }
    };
}

macro_rules! impl_case_for_carrier {
    (
        struct: $Struct:ident;
        preserves: $Preserves:ident;
        preserves_lemma: $preserves_lemma:ident;
        spec_canon_fn: $spec_canon:ident;
        spec_is_fn: $spec_is:ident;
        lemma_is: $lemma_is:ident;
        lemma_idem: $lemma_idem:ident;
        exec_fn: $exec_fn:ident;
        carrier: [$($lt:lifetime,)?] $Carrier:ty;
    ) => {
        verus! {
        impl<$($lt,)? R: $Preserves<$Carrier>> SpecRule<$Carrier> for $Struct<R> {
            type Error = R::Error;

            open spec fn rule_wf() -> bool {
                R::rule_wf()
            }

            open spec fn spec_admits(raw: Seq<char>) -> bool {
                R::spec_admits($spec_canon(raw))
            }

            open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
                R::spec_canon($spec_canon(raw))
            }

            open spec fn spec_carried(val: Seq<char>) -> bool {
                $spec_is(val) && R::spec_carried(val)
            }

            open spec fn spec_error(raw: Seq<char>) -> <R::Error as Model>::M {
                R::spec_error($spec_canon(raw))
            }

            proof fn lemma_canon_carried(raw: Seq<char>) {
                let folded = $spec_canon(raw);
                $lemma_is(raw);
                R::$preserves_lemma(folded);
                R::lemma_canon_carried(folded);
            }

            proof fn lemma_carried_admits(val: Seq<char>) {
                $lemma_idem(val);
                R::lemma_carried_admits(val);
            }

            proof fn lemma_carried_idempotent(val: Seq<char>) {
                $lemma_idem(val);
                R::lemma_carried_idempotent(val);
            }
        }

        impl<$($lt,)? R: Rule<$Carrier> + $Preserves<$Carrier>> Rule<$Carrier> for $Struct<R> {
            #[inline]
            fn refine(raw: $Carrier) -> (res: Result<$Carrier, R::Error>) {
                let ghost raw_m = raw.model();
                let folded = $exec_fn(raw);
                proof {
                    $lemma_is(raw_m);
                }
                match R::refine(folded) {
                    Ok(out) => {
                        proof {
                            R::$preserves_lemma($spec_canon(raw_m));
                        }
                        Ok(out)
                    },
                    Err(err) => Err(err),
                }
            }
        }
        }
    };
}

impl_trim_for_carrier!([] String, trim_string);
impl_trim_for_carrier!(['src,] &'src str, trim_str_slice);
impl_trim_for_carrier!([] Box<str>, trim_box_str);
impl_trim_for_carrier!(['src,] Cow<'src, str>, trim_cow_str);

impl_case_for_carrier!(
    struct: AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    preserves_lemma: lemma_preserves_ascii_lowercase;
    spec_canon_fn: spec_ascii_lowercase;
    spec_is_fn: spec_is_ascii_lowercase;
    lemma_is: lemma_ascii_lowercase_is_lowercase;
    lemma_idem: lemma_ascii_lowercase_idempotent;
    exec_fn: ascii_lowercase_string;
    carrier: [] String;
);
impl_case_for_carrier!(
    struct: AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    preserves_lemma: lemma_preserves_ascii_lowercase;
    spec_canon_fn: spec_ascii_lowercase;
    spec_is_fn: spec_is_ascii_lowercase;
    lemma_is: lemma_ascii_lowercase_is_lowercase;
    lemma_idem: lemma_ascii_lowercase_idempotent;
    exec_fn: ascii_lowercase_box_str;
    carrier: [] Box<str>;
);
impl_case_for_carrier!(
    struct: AsciiLowercase;
    preserves: PreservesAsciiLowercase;
    preserves_lemma: lemma_preserves_ascii_lowercase;
    spec_canon_fn: spec_ascii_lowercase;
    spec_is_fn: spec_is_ascii_lowercase;
    lemma_is: lemma_ascii_lowercase_is_lowercase;
    lemma_idem: lemma_ascii_lowercase_idempotent;
    exec_fn: ascii_lowercase_cow_str;
    carrier: ['src,] Cow<'src, str>;
);

impl_case_for_carrier!(
    struct: AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    preserves_lemma: lemma_preserves_ascii_uppercase;
    spec_canon_fn: spec_ascii_uppercase;
    spec_is_fn: spec_is_ascii_uppercase;
    lemma_is: lemma_ascii_uppercase_is_uppercase;
    lemma_idem: lemma_ascii_uppercase_idempotent;
    exec_fn: ascii_uppercase_string;
    carrier: [] String;
);
impl_case_for_carrier!(
    struct: AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    preserves_lemma: lemma_preserves_ascii_uppercase;
    spec_canon_fn: spec_ascii_uppercase;
    spec_is_fn: spec_is_ascii_uppercase;
    lemma_is: lemma_ascii_uppercase_is_uppercase;
    lemma_idem: lemma_ascii_uppercase_idempotent;
    exec_fn: ascii_uppercase_box_str;
    carrier: [] Box<str>;
);
impl_case_for_carrier!(
    struct: AsciiUppercase;
    preserves: PreservesAsciiUppercase;
    preserves_lemma: lemma_preserves_ascii_uppercase;
    spec_canon_fn: spec_ascii_uppercase;
    spec_is_fn: spec_is_ascii_uppercase;
    lemma_is: lemma_ascii_uppercase_is_uppercase;
    lemma_idem: lemma_ascii_uppercase_idempotent;
    exec_fn: ascii_uppercase_cow_str;
    carrier: ['src,] Cow<'src, str>;
);

// ─── Concrete-Carrier Coherence-Safe `Preserves*` Impls (`ARC-L1-02`) ───────
macro_rules! impl_preserves_for_carrier {
    (
        trait: $Trait:ident;
        lemma: $lemma:ident;
        carrier: [$($lt:lifetime,)?] $Carrier:ty;
    ) => {
        verus! {
        impl<$($lt,)? const MIN: usize, const MAX: usize> $Trait<$Carrier> for LenChars<MIN, MAX> {
            proof fn $lemma(s: Seq<char>) {}
        }

        impl<$($lt,)? const MIN: usize, const MAX: usize> $Trait<$Carrier> for LenBytes<MIN, MAX> {
            proof fn $lemma(s: Seq<char>) {}
        }

        impl<$($lt,)?> $Trait<$Carrier> for NonEmpty {
            proof fn $lemma(s: Seq<char>) {}
        }

        impl<$($lt,)? P: CharPredicate> $Trait<$Carrier> for EachChar<P> {
            proof fn $lemma(s: Seq<char>) {}
        }

        impl<$($lt,)? P: CharPredicate> $Trait<$Carrier> for FirstChar<P> {
            proof fn $lemma(s: Seq<char>) {}
        }

        #[cfg(feature = "hex")]
        impl<$($lt,)? const LEN: usize> $Trait<$Carrier> for HexFixedLower<LEN> {
            proof fn $lemma(s: Seq<char>) {}
        }

        #[cfg(feature = "hex")]
        impl<$($lt,)? const LEN: usize> $Trait<$Carrier> for HexFixedAny<LEN> {
            proof fn $lemma(s: Seq<char>) {}
        }

        impl<$($lt,)? P: Check<$Carrier>> $Trait<$Carrier> for Filter<P> {
            proof fn $lemma(s: Seq<char>) {}
        }

        impl<
            $($lt,)?
            A: $Trait<$Carrier> + PipelineCompatible<$Carrier, B>,
            B: $Trait<$Carrier>,
        > $Trait<$Carrier> for And<A, B>
        where
            B: SpecRule<$Carrier, Error = <A as SpecRule<$Carrier>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                A::$lemma(s);
                B::$lemma(A::spec_canon(s));
            }
        }

        impl<
            $($lt,)?
            A: $Trait<$Carrier> + OrCompatible<$Carrier, B>,
            B: $Trait<$Carrier>,
        > $Trait<$Carrier> for Or<A, B>
        where
            B: SpecRule<$Carrier, Error = <A as SpecRule<$Carrier>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                if A::spec_admits(s) {
                    A::$lemma(s);
                } else {
                    B::$lemma(s);
                }
            }
        }

        impl<
            $($lt,)?
            R: $Trait<$Carrier>,
            M: VerifiedErrorMapper<$Carrier, R>,
        > $Trait<$Carrier> for MapErr<R, M> {
            proof fn $lemma(s: Seq<char>) {
                R::$lemma(s);
            }
        }

        impl<
            $($lt,)?
            E: Model,
            R: $Trait<$Carrier>,
            L: ErrorLift<R::Error, E>,
        > $Trait<$Carrier> for LiftErr<R, L, E> {
            proof fn $lemma(s: Seq<char>) {
                R::$lemma(s);
            }
        }

        impl<
            $($lt,)?
            E: Model,
            A: $Trait<$Carrier> + PipelineCompatible<$Carrier, B>,
            LA: ErrorLift<A::Error, E>,
            B: $Trait<$Carrier>,
            LB: ErrorLift<B::Error, E>,
        > $Trait<$Carrier> for AndLift<A, LA, B, LB, E> {
            proof fn $lemma(s: Seq<char>) {
                A::$lemma(s);
                B::$lemma(A::spec_canon(s));
            }
        }

        // Base arity 2 for All, Any, AllLift.
        impl<
            $($lt,)?
            R1: $Trait<$Carrier> + PipelineCompatible<$Carrier, R2>,
            R2: $Trait<$Carrier>,
        > $Trait<$Carrier> for All<(R1, R2)>
        where
            R2: SpecRule<$Carrier, Error = <R1 as SpecRule<$Carrier>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                R1::$lemma(s);
                R2::$lemma(R1::spec_canon(s));
            }
        }

        impl<
            $($lt,)?
            R1: $Trait<$Carrier> + OrCompatible<$Carrier, R2>,
            R2: $Trait<$Carrier>,
        > $Trait<$Carrier> for Any<(R1, R2)>
        where
            R2: SpecRule<$Carrier, Error = <R1 as SpecRule<$Carrier>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                if R1::spec_admits(s) {
                    R1::$lemma(s);
                } else {
                    R2::$lemma(s);
                }
            }
        }

        impl<
            $($lt,)?
            E: Model,
            R1: $Trait<$Carrier> + PipelineCompatible<$Carrier, R2>,
            L1: ErrorLift<R1::Error, E>,
            R2: $Trait<$Carrier>,
            L2: ErrorLift<R2::Error, E>,
        > $Trait<$Carrier> for AllLift<((R1, L1), (R2, L2)), E> {
            proof fn $lemma(s: Seq<char>) {
                R1::$lemma(s);
                R2::$lemma(R1::spec_canon(s));
            }
        }
        }
    };
}

macro_rules! impl_preserves_nary_steps {
    (
        trait: $Trait:ident;
        lemma: $lemma:ident;
        carrier: [$($lt:lifetime,)?] $Carrier:ty;
    ) => {
        impl_preserves_all_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: (R1, R2); last: R3; base: (R1, R2); steps: [(All<(R1, R2)>, R3)];);
        impl_preserves_all_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: (R1, R2, R3); last: R4; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];);
        impl_preserves_all_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: (R1, R2, R3, R4); last: R5; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5)];);
        impl_preserves_all_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: (R1, R2, R3, R4, R5); last: R6; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5), (All<(R1, R2, R3, R4, R5)>, R6)];);
        impl_preserves_all_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: (R1, R2, R3, R4, R5, R6); last: R7; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5), (All<(R1, R2, R3, R4, R5)>, R6), (All<(R1, R2, R3, R4, R5, R6)>, R7)];);
        impl_preserves_all_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: (R1, R2, R3, R4, R5, R6, R7); last: R8; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5), (All<(R1, R2, R3, R4, R5)>, R6), (All<(R1, R2, R3, R4, R5, R6)>, R7), (All<(R1, R2, R3, R4, R5, R6, R7)>, R8)];);

        impl_preserves_any_step!($Trait, $lemma, [$($lt,)?] $Carrier; head: R1; tail: (R2, R3); prefixes: [(R1, Any<(R2, R3)>), (R2, R3)]; last: R3;);
        impl_preserves_any_step!($Trait, $lemma, [$($lt,)?] $Carrier; head: R1; tail: (R2, R3, R4); prefixes: [(R1, Any<(R2, R3, R4)>), (R2, Any<(R3, R4)>), (R3, R4)]; last: R4;);
        impl_preserves_any_step!($Trait, $lemma, [$($lt,)?] $Carrier; head: R1; tail: (R2, R3, R4, R5); prefixes: [(R1, Any<(R2, R3, R4, R5)>), (R2, Any<(R3, R4, R5)>), (R3, Any<(R4, R5)>), (R4, R5)]; last: R5;);
        impl_preserves_any_step!($Trait, $lemma, [$($lt,)?] $Carrier; head: R1; tail: (R2, R3, R4, R5, R6); prefixes: [(R1, Any<(R2, R3, R4, R5, R6)>), (R2, Any<(R3, R4, R5, R6)>), (R3, Any<(R4, R5, R6)>), (R4, Any<(R5, R6)>), (R5, R6)]; last: R6;);
        impl_preserves_any_step!($Trait, $lemma, [$($lt,)?] $Carrier; head: R1; tail: (R2, R3, R4, R5, R6, R7); prefixes: [(R1, Any<(R2, R3, R4, R5, R6, R7)>), (R2, Any<(R3, R4, R5, R6, R7)>), (R3, Any<(R4, R5, R6, R7)>), (R4, Any<(R5, R6, R7)>), (R5, Any<(R6, R7)>), (R6, R7)]; last: R7;);
        impl_preserves_any_step!($Trait, $lemma, [$($lt,)?] $Carrier; head: R1; tail: (R2, R3, R4, R5, R6, R7, R8); prefixes: [(R1, Any<(R2, R3, R4, R5, R6, R7, R8)>), (R2, Any<(R3, R4, R5, R6, R7, R8)>), (R3, Any<(R4, R5, R6, R7, R8)>), (R4, Any<(R5, R6, R7, R8)>), (R5, Any<(R6, R7, R8)>), (R6, Any<(R7, R8)>), (R7, R8)]; last: R8;);

        impl_preserves_all_lift_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: ((R1, L1), (R2, L2)); last: (R3, L3); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3)];);
        impl_preserves_all_lift_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: ((R1, L1), (R2, L2), (R3, L3)); last: (R4, L4); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4)];);
        impl_preserves_all_lift_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4)); last: (R5, L5); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5)];);
        impl_preserves_all_lift_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)); last: (R6, L6); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6)];);
        impl_preserves_all_lift_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)); last: (R7, L7); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7)];);
        impl_preserves_all_lift_step!($Trait, $lemma, [$($lt,)?] $Carrier; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)); last: (R8, L8); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)), E>, R8)];);
    };
}

macro_rules! impl_preserves_all_step {
    (
        $Trait:ident, $lemma:ident, [$($lt:lifetime,)?] $Carrier:ty;
        prev: ($First:ident $(, $P:ident)*);
        last: $Last:ident;
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            $($lt,)?
            $First: $Trait<$Carrier>,
            $($P: $Trait<$Carrier>,)*
            $Last: $Trait<$Carrier>,
        > $Trait<$Carrier> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<$Carrier, Error = <$First as SpecRule<$Carrier>>::Error>,)*
            $Last: SpecRule<$Carrier, Error = <$First as SpecRule<$Carrier>>::Error>,
            $B1: PipelineCompatible<$Carrier, $B2>,
            $($CL: PipelineCompatible<$Carrier, $CR, Error = <$First as SpecRule<$Carrier>>::Error>,)+
        {
            proof fn $lemma(s: Seq<char>) {
                All::<($First, $($P,)*)>::$lemma(s);
                $Last::$lemma(All::<($First, $($P,)*)>::spec_canon(s));
            }
        }
        }
    };
}

macro_rules! impl_preserves_any_step {
    (
        $Trait:ident, $lemma:ident, [$($lt:lifetime,)?] $Carrier:ty;
        head: $Head:ident;
        tail: ($($Tail:ident),+);
        prefixes: [($HeadPre:ident, $HeadRest:ty) $(, ($Pre:ident, $RestTy:ty))* $(,)?];
        last: $Last:ident;
    ) => {
        verus! {
        impl<
            $($lt,)?
            $HeadPre: $Trait<$Carrier> + OrCompatible<$Carrier, $HeadRest>,
            $($Pre: $Trait<$Carrier> + OrCompatible<$Carrier, $RestTy>,)*
            $Last: $Trait<$Carrier>,
        > $Trait<$Carrier> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<$Carrier, Error = <$HeadPre as SpecRule<$Carrier>>::Error>,)*
            $Last: SpecRule<$Carrier, Error = <$HeadPre as SpecRule<$Carrier>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                if $Head::spec_admits(s) {
                    $Head::$lemma(s);
                } else {
                    Any::<($($Tail,)+)>::$lemma(s);
                }
            }
        }
        }
    };
}

macro_rules! impl_preserves_all_lift_step {
    (
        $Trait:ident, $lemma:ident, [$($lt:lifetime,)?] $Carrier:ty;
        prev: ($(($P:ident, $PL:ident)),+);
        last: ($Last:ident, $LastLift:ident);
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            $($lt,)?
            E: Model,
            $($P: $Trait<$Carrier>, $PL: ErrorLift<$P::Error, E>,)+
            $Last: $Trait<$Carrier>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > $Trait<$Carrier> for AllLift<($(($P, $PL),)+ ($Last, $LastLift)), E>
        where
            $B1: PipelineCompatible<$Carrier, $B2>,
            $($CL: PipelineCompatible<$Carrier, $CR, Error = E>,)+
        {
            proof fn $lemma(s: Seq<char>) {
                AllLift::<($(($P, $PL),)+), E>::$lemma(s);
                $Last::$lemma(AllLift::<($(($P, $PL),)+), E>::spec_canon(s));
            }
        }
        }
    };
}

// PreservesTrimmed across all 4 concrete StrCarriers.
impl_preserves_for_carrier!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: [] String;);
impl_preserves_nary_steps!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: [] String;);
impl_preserves_for_carrier!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: ['src,] &'src str;);
impl_preserves_nary_steps!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: ['src,] &'src str;);
impl_preserves_for_carrier!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: [] Box<str>;);
impl_preserves_nary_steps!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: [] Box<str>;);
impl_preserves_for_carrier!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: ['src,] Cow<'src, str>;);
impl_preserves_nary_steps!(trait: PreservesTrimmed; lemma: lemma_preserves_trimmed; carrier: ['src,] Cow<'src, str>;);

// PreservesAsciiLowercase across all 3 concrete OwnedStrCarriers.
impl_preserves_for_carrier!(trait: PreservesAsciiLowercase; lemma: lemma_preserves_ascii_lowercase; carrier: [] String;);
impl_preserves_nary_steps!(trait: PreservesAsciiLowercase; lemma: lemma_preserves_ascii_lowercase; carrier: [] String;);
impl_preserves_for_carrier!(trait: PreservesAsciiLowercase; lemma: lemma_preserves_ascii_lowercase; carrier: [] Box<str>;);
impl_preserves_nary_steps!(trait: PreservesAsciiLowercase; lemma: lemma_preserves_ascii_lowercase; carrier: [] Box<str>;);
impl_preserves_for_carrier!(trait: PreservesAsciiLowercase; lemma: lemma_preserves_ascii_lowercase; carrier: ['src,] Cow<'src, str>;);
impl_preserves_nary_steps!(trait: PreservesAsciiLowercase; lemma: lemma_preserves_ascii_lowercase; carrier: ['src,] Cow<'src, str>;);

// PreservesAsciiUppercase across all 3 concrete OwnedStrCarriers.
impl_preserves_for_carrier!(trait: PreservesAsciiUppercase; lemma: lemma_preserves_ascii_uppercase; carrier: [] String;);
impl_preserves_nary_steps!(trait: PreservesAsciiUppercase; lemma: lemma_preserves_ascii_uppercase; carrier: [] String;);
impl_preserves_for_carrier!(trait: PreservesAsciiUppercase; lemma: lemma_preserves_ascii_uppercase; carrier: [] Box<str>;);
impl_preserves_nary_steps!(trait: PreservesAsciiUppercase; lemma: lemma_preserves_ascii_uppercase; carrier: [] Box<str>;);
impl_preserves_for_carrier!(trait: PreservesAsciiUppercase; lemma: lemma_preserves_ascii_uppercase; carrier: ['src,] Cow<'src, str>;);
impl_preserves_nary_steps!(trait: PreservesAsciiUppercase; lemma: lemma_preserves_ascii_uppercase; carrier: ['src,] Cow<'src, str>;);

// Stacked transformer preservation with inner-rule propagation (`ARC-L1-02`).
macro_rules! impl_stacked_preserves_trim {
    ([$($lt:lifetime,)?] $Carrier:ty) => {
        verus! {
        impl<$($lt,)? R: PreservesTrimmed<$Carrier>> PreservesTrimmed<$Carrier> for Trim<R> {
            proof fn lemma_preserves_trimmed(s: Seq<char>) {
                lemma_trimmed_idempotent(s);
                R::lemma_preserves_trimmed(s);
            }
        }
        }
    };
}

macro_rules! impl_stacked_preserves_owned {
    ([$($lt:lifetime,)?] $Carrier:ty) => {
        verus! {
        impl<$($lt,)? R: PreservesTrimmed<$Carrier> + PreservesAsciiLowercase<$Carrier>>
            PreservesAsciiLowercase<$Carrier> for Trim<R>
        {
            proof fn lemma_preserves_ascii_lowercase(s: Seq<char>) {
                lemma_trim_preserves_ascii_lowercase(s);
                R::lemma_preserves_ascii_lowercase(spec_trim(s));
            }
        }

        impl<$($lt,)? R: PreservesTrimmed<$Carrier> + PreservesAsciiUppercase<$Carrier>>
            PreservesAsciiUppercase<$Carrier> for Trim<R>
        {
            proof fn lemma_preserves_ascii_uppercase(s: Seq<char>) {
                lemma_trim_preserves_ascii_uppercase(s);
                R::lemma_preserves_ascii_uppercase(spec_trim(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiLowercase<$Carrier> + PreservesTrimmed<$Carrier>>
            PreservesTrimmed<$Carrier> for AsciiLowercase<R>
        {
            proof fn lemma_preserves_trimmed(s: Seq<char>) {
                lemma_ascii_lowercase_preserves_trimmed(s);
                R::lemma_preserves_trimmed(spec_ascii_lowercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiLowercase<$Carrier>>
            PreservesAsciiLowercase<$Carrier> for AsciiLowercase<R>
        {
            proof fn lemma_preserves_ascii_lowercase(s: Seq<char>) {
                lemma_ascii_lowercase_idempotent(s);
                R::lemma_preserves_ascii_lowercase(s);
            }
        }

        impl<$($lt,)? R: PreservesAsciiUppercase<$Carrier> + PreservesTrimmed<$Carrier>>
            PreservesTrimmed<$Carrier> for AsciiUppercase<R>
        {
            proof fn lemma_preserves_trimmed(s: Seq<char>) {
                lemma_ascii_uppercase_preserves_trimmed(s);
                R::lemma_preserves_trimmed(spec_ascii_uppercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiUppercase<$Carrier>>
            PreservesAsciiUppercase<$Carrier> for AsciiUppercase<R>
        {
            proof fn lemma_preserves_ascii_uppercase(s: Seq<char>) {
                lemma_ascii_uppercase_idempotent(s);
                R::lemma_preserves_ascii_uppercase(s);
            }
        }
        }
    };
}

impl_stacked_preserves_trim!([] String);
impl_stacked_preserves_trim!(['src,] &'src str);
impl_stacked_preserves_trim!([] Box<str>);
impl_stacked_preserves_trim!(['src,] Cow<'src, str>);

impl_stacked_preserves_owned!([] String);
impl_stacked_preserves_owned!([] Box<str>);
impl_stacked_preserves_owned!(['src,] Cow<'src, str>);

// ─── Proved `StableUnder*` Impls on Primitives, Combinators, & Transformers ─
verus! {

impl<S: StrCarrier, P: CharPredicate> StableUnderTrim<S> for EachChar<P> {
    proof fn lemma_stable_under_trim(s: Seq<char>) {
        let t = spec_trim(s);
        assert forall|i: int| 0 <= i < t.len() implies P::spec_matches(#[trigger] t[i]) by {
            lemma_trim_chars_in_source(s, i);
        }
    }
}

impl<S: StrCarrier, P: RejectsTrimWhitespace> StableUnderTrim<S> for FirstChar<P> {
    proof fn lemma_stable_under_trim(s: Seq<char>) {
        if s.len() > 0 {
            if is_white_space(s[0]) {
                P::lemma_rejects_trim_whitespace(s[0]);
            }
            lemma_trim_preserves_non_ws_head(s);
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> StableUnderTrim<S> for HexFixedLower<LEN> {
    proof fn lemma_stable_under_trim(s: Seq<char>) {
        if s.len() > 0 {
            assert(!is_white_space(s[0]));
            assert(!is_white_space(s.last()));
        }
        lemma_trimmed_idempotent(s);
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> StableUnderTrim<S> for HexFixedAny<LEN> {
    proof fn lemma_stable_under_trim(s: Seq<char>) {
        if s.len() > 0 {
            assert(!is_white_space(s[0]));
            assert(!is_white_space(s.last()));
        }
        lemma_trimmed_idempotent(s);
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> StableUnderAsciiLowercase<S> for LenChars<
    MIN,
    MAX,
> {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> StableUnderAsciiUppercase<S> for LenChars<
    MIN,
    MAX,
> {
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> StableUnderAsciiLowercase<S> for LenBytes<
    MIN,
    MAX,
> {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
        lemma_ascii_lowercase_preserves_utf8_len(s);
    }
}

impl<S: StrCarrier, const MIN: usize, const MAX: usize> StableUnderAsciiUppercase<S> for LenBytes<
    MIN,
    MAX,
> {
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
        lemma_ascii_uppercase_preserves_utf8_len(s);
    }
}

impl<S: StrCarrier> StableUnderAsciiLowercase<S> for NonEmpty {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
    }
}

impl<S: StrCarrier> StableUnderAsciiUppercase<S> for NonEmpty {
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
    }
}

impl<S: StrCarrier, P: CharStableUnderAsciiLowercase> StableUnderAsciiLowercase<S> for EachChar<P> {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
        let lo = spec_ascii_lowercase(s);
        assert forall|i: int| 0 <= i < lo.len() implies P::spec_matches(#[trigger] lo[i]) by {
            assert(P::spec_matches(s[i]));
            P::lemma_char_stable_under_ascii_lowercase(s[i]);
        }
    }
}

impl<S: StrCarrier, P: CharStableUnderAsciiUppercase> StableUnderAsciiUppercase<S> for EachChar<P> {
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
        let up = spec_ascii_uppercase(s);
        assert forall|i: int| 0 <= i < up.len() implies P::spec_matches(#[trigger] up[i]) by {
            assert(P::spec_matches(s[i]));
            P::lemma_char_stable_under_ascii_uppercase(s[i]);
        }
    }
}

impl<S: StrCarrier, P: CharStableUnderAsciiLowercase> StableUnderAsciiLowercase<S> for FirstChar<
    P,
> {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
        if s.len() > 0 {
            P::lemma_char_stable_under_ascii_lowercase(s[0]);
        }
    }
}

impl<S: StrCarrier, P: CharStableUnderAsciiUppercase> StableUnderAsciiUppercase<S> for FirstChar<
    P,
> {
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
        if s.len() > 0 {
            P::lemma_char_stable_under_ascii_uppercase(s[0]);
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> StableUnderAsciiLowercase<S> for HexFixedLower<LEN> {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
        lemma_ascii_lowercase_preserves_utf8_len(s);
        let lo = spec_ascii_lowercase(s);
        assert forall|i: int| 0 <= i < lo.len() implies (('0' <= (#[trigger] lo[i]) && lo[i] <= '9')
            || ('a' <= lo[i] && lo[i] <= 'f')) by {
            assert(('0' <= s[i] && s[i] <= '9') || ('a' <= s[i] && s[i] <= 'f'));
            assert(lo[i] == s[i]);
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> StableUnderAsciiLowercase<S> for HexFixedAny<LEN> {
    proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
        lemma_ascii_lowercase_preserves_utf8_len(s);
        let lo = spec_ascii_lowercase(s);
        assert forall|i: int| 0 <= i < lo.len() implies (('0' <= (#[trigger] lo[i]) && lo[i] <= '9')
            || ('A' <= lo[i] && lo[i] <= 'F') || ('a' <= lo[i] && lo[i] <= 'f')) by {
            assert(('0' <= s[i] && s[i] <= '9') || ('A' <= s[i] && s[i] <= 'F') || ('a' <= s[i]
                && s[i] <= 'f'));
        }
    }
}

#[cfg(feature = "hex")]
impl<S: StrCarrier, const LEN: usize> StableUnderAsciiUppercase<S> for HexFixedAny<LEN> {
    proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
        lemma_ascii_uppercase_preserves_utf8_len(s);
        let up = spec_ascii_uppercase(s);
        assert forall|i: int| 0 <= i < up.len() implies (('0' <= (#[trigger] up[i]) && up[i] <= '9')
            || ('A' <= up[i] && up[i] <= 'F') || ('a' <= up[i] && up[i] <= 'f')) by {
            assert(('0' <= s[i] && s[i] <= '9') || ('A' <= s[i] && s[i] <= 'F') || ('a' <= s[i]
                && s[i] <= 'f'));
        }
    }
}

} // verus!

// Stability propagation through transformers per concrete carrier.
macro_rules! impl_stable_trim_transformer {
    ([$($lt:lifetime,)?] $Carrier:ty) => {
        verus! {
        impl<$($lt,)? R: PreservesTrimmed<$Carrier>> StableUnderTrim<$Carrier> for Trim<R> {
            proof fn lemma_stable_under_trim(s: Seq<char>) {
                lemma_trim_is_trimmed(s);
                lemma_trimmed_idempotent(spec_trim(s));
            }
        }

        impl<$($lt,)? R: PreservesTrimmed<$Carrier> + StableUnderAsciiLowercase<$Carrier>>
            StableUnderAsciiLowercase<$Carrier> for Trim<R>
        {
            proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
                lemma_trim_commutes_ascii_lowercase(s);
                R::lemma_stable_under_ascii_lowercase(spec_trim(s));
            }
        }

        impl<$($lt,)? R: PreservesTrimmed<$Carrier> + StableUnderAsciiUppercase<$Carrier>>
            StableUnderAsciiUppercase<$Carrier> for Trim<R>
        {
            proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
                lemma_trim_commutes_ascii_uppercase(s);
                R::lemma_stable_under_ascii_uppercase(spec_trim(s));
            }
        }
        }
    };
}

macro_rules! impl_stable_case_transformers {
    ([$($lt:lifetime,)?] $Carrier:ty) => {
        verus! {
        impl<$($lt,)? R: PreservesAsciiLowercase<$Carrier> + StableUnderTrim<$Carrier>>
            StableUnderTrim<$Carrier> for AsciiLowercase<R>
        {
            proof fn lemma_stable_under_trim(s: Seq<char>) {
                lemma_trim_commutes_ascii_lowercase(s);
                R::lemma_stable_under_trim(spec_ascii_lowercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiLowercase<$Carrier>>
            StableUnderAsciiLowercase<$Carrier> for AsciiLowercase<R>
        {
            proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
                lemma_ascii_lowercase_is_lowercase(s);
                lemma_ascii_lowercase_idempotent(spec_ascii_lowercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiLowercase<$Carrier>>
            StableUnderAsciiUppercase<$Carrier> for AsciiLowercase<R>
        {
            proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
                assert(spec_ascii_lowercase(spec_ascii_uppercase(s)) =~= spec_ascii_lowercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiUppercase<$Carrier> + StableUnderTrim<$Carrier>>
            StableUnderTrim<$Carrier> for AsciiUppercase<R>
        {
            proof fn lemma_stable_under_trim(s: Seq<char>) {
                lemma_trim_commutes_ascii_uppercase(s);
                R::lemma_stable_under_trim(spec_ascii_uppercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiUppercase<$Carrier>>
            StableUnderAsciiLowercase<$Carrier> for AsciiUppercase<R>
        {
            proof fn lemma_stable_under_ascii_lowercase(s: Seq<char>) {
                assert(spec_ascii_uppercase(spec_ascii_lowercase(s)) =~= spec_ascii_uppercase(s));
            }
        }

        impl<$($lt,)? R: PreservesAsciiUppercase<$Carrier>>
            StableUnderAsciiUppercase<$Carrier> for AsciiUppercase<R>
        {
            proof fn lemma_stable_under_ascii_uppercase(s: Seq<char>) {
                lemma_ascii_uppercase_is_uppercase(s);
                lemma_ascii_uppercase_idempotent(spec_ascii_uppercase(s));
            }
        }
        }
    };
}

impl_stable_trim_transformer!([] String);
impl_stable_trim_transformer!(['src,] &'src str);
impl_stable_trim_transformer!([] Box<str>);
impl_stable_trim_transformer!(['src,] Cow<'src, str>);

impl_stable_case_transformers!([] String);
impl_stable_case_transformers!([] Box<str>);
impl_stable_case_transformers!(['src,] Cow<'src, str>);

// Stability propagation through composition combinators (`And`, `Or`, `MapErr`,
// `LiftErr`, `AndLift`, `All`, `Any`, `AllLift`).
macro_rules! impl_stable_combinators {
    ($Trait:ident, $lemma:ident, $op:ident) => {
        verus! {
        impl<
            T: StableModel<M = Seq<char>>,
            A: $Trait<T> + PureFilter<T> + PipelineCompatible<T, B>,
            B: $Trait<T>,
        > $Trait<T> for And<A, B>
        where
            B: SpecRule<T, Error = <A as SpecRule<T>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                A::lemma_pure_filter(s);
                A::$lemma(s);
                A::lemma_pure_filter($op(s));
                B::$lemma(s);
            }
        }

        impl<
            T: StableModel<M = Seq<char>> + VerifiedClone,
            A: $Trait<T> + OrCompatible<T, B>,
            B: $Trait<T>,
        > $Trait<T> for Or<A, B>
        where
            B: SpecRule<T, Error = <A as SpecRule<T>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                if A::spec_admits(s) {
                    A::$lemma(s);
                } else {
                    B::$lemma(s);
                }
            }
        }

        impl<
            T: StableModel<M = Seq<char>>,
            R: $Trait<T>,
            M: VerifiedErrorMapper<T, R>,
        > $Trait<T> for MapErr<R, M> {
            proof fn $lemma(s: Seq<char>) {
                R::$lemma(s);
            }
        }

        impl<
            T: StableModel<M = Seq<char>>,
            E: Model,
            R: $Trait<T>,
            L: ErrorLift<R::Error, E>,
        > $Trait<T> for LiftErr<R, L, E> {
            proof fn $lemma(s: Seq<char>) {
                R::$lemma(s);
            }
        }

        impl<
            T: StableModel<M = Seq<char>>,
            E: Model,
            A: $Trait<T> + PureFilter<T> + PipelineCompatible<T, B>,
            LA: ErrorLift<A::Error, E>,
            B: $Trait<T>,
            LB: ErrorLift<B::Error, E>,
        > $Trait<T> for AndLift<A, LA, B, LB, E> {
            proof fn $lemma(s: Seq<char>) {
                A::lemma_pure_filter(s);
                A::$lemma(s);
                A::lemma_pure_filter($op(s));
                B::$lemma(s);
            }
        }

        impl<
            T: StableModel<M = Seq<char>>,
            R1: $Trait<T> + PureFilter<T> + PipelineCompatible<T, R2>,
            R2: $Trait<T>,
        > $Trait<T> for All<(R1, R2)>
        where
            R2: SpecRule<T, Error = <R1 as SpecRule<T>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                R1::lemma_pure_filter(s);
                R1::$lemma(s);
                R1::lemma_pure_filter($op(s));
                R2::$lemma(s);
            }
        }

        impl<
            T: StableModel<M = Seq<char>> + VerifiedClone,
            R1: $Trait<T> + OrCompatible<T, R2>,
            R2: $Trait<T>,
        > $Trait<T> for Any<(R1, R2)>
        where
            R2: SpecRule<T, Error = <R1 as SpecRule<T>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                if R1::spec_admits(s) {
                    R1::$lemma(s);
                } else {
                    R2::$lemma(s);
                }
            }
        }

        impl<
            T: StableModel<M = Seq<char>>,
            E: Model,
            R1: $Trait<T> + PureFilter<T> + PipelineCompatible<T, R2>,
            L1: ErrorLift<R1::Error, E>,
            R2: $Trait<T>,
            L2: ErrorLift<R2::Error, E>,
        > $Trait<T> for AllLift<((R1, L1), (R2, L2)), E> {
            proof fn $lemma(s: Seq<char>) {
                R1::lemma_pure_filter(s);
                R1::$lemma(s);
                R1::lemma_pure_filter($op(s));
                R2::$lemma(s);
            }
        }
        }
    };
}

macro_rules! impl_stable_all_step {
    (
        $Trait:ident, $lemma:ident, $op:ident;
        prev: ($First:ident $(, $P:ident)*);
        last: $Last:ident;
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            T: StableModel<M = Seq<char>>,
            $First: $Trait<T> + PureFilter<T>,
            $($P: $Trait<T> + PureFilter<T>,)*
            $Last: $Trait<T>,
        > $Trait<T> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = <$First as SpecRule<T>>::Error>,)+
        {
            proof fn $lemma(s: Seq<char>) {
                All::<($First, $($P,)*)>::lemma_pure_filter(s);
                All::<($First, $($P,)*)>::$lemma(s);
                All::<($First, $($P,)*)>::lemma_pure_filter($op(s));
                $Last::$lemma(s);
            }
        }
        }
    };
}

macro_rules! impl_stable_any_step {
    (
        $Trait:ident, $lemma:ident;
        head: $Head:ident;
        tail: ($($Tail:ident),+);
        prefixes: [($HeadPre:ident, $HeadRest:ty) $(, ($Pre:ident, $RestTy:ty))* $(,)?];
        last: $Last:ident;
    ) => {
        verus! {
        impl<
            T: StableModel<M = Seq<char>> + VerifiedClone,
            $HeadPre: $Trait<T> + OrCompatible<T, $HeadRest>,
            $($Pre: $Trait<T> + OrCompatible<T, $RestTy>,)*
            $Last: $Trait<T>,
        > $Trait<T> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,
        {
            proof fn $lemma(s: Seq<char>) {
                if $Head::spec_admits(s) {
                    $Head::$lemma(s);
                } else {
                    Any::<($($Tail,)+)>::$lemma(s);
                }
            }
        }
        }
    };
}

macro_rules! impl_stable_all_lift_step {
    (
        $Trait:ident, $lemma:ident, $op:ident;
        prev: ($(($P:ident, $PL:ident)),+);
        last: ($Last:ident, $LastLift:ident);
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            T: StableModel<M = Seq<char>>,
            E: Model,
            $($P: $Trait<T> + PureFilter<T>, $PL: ErrorLift<$P::Error, E>,)+
            $Last: $Trait<T>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > $Trait<T> for AllLift<($(($P, $PL),)+ ($Last, $LastLift)), E>
        where
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            proof fn $lemma(s: Seq<char>) {
                AllLift::<($(($P, $PL),)+), E>::lemma_pure_filter(s);
                AllLift::<($(($P, $PL),)+), E>::$lemma(s);
                AllLift::<($(($P, $PL),)+), E>::lemma_pure_filter($op(s));
                $Last::$lemma(s);
            }
        }
        }
    };
}

macro_rules! impl_stable_nary_steps {
    ($Trait:ident, $lemma:ident, $op:ident) => {
        impl_stable_all_step!($Trait, $lemma, $op; prev: (R1, R2); last: R3; base: (R1, R2); steps: [(All<(R1, R2)>, R3)];);
        impl_stable_all_step!($Trait, $lemma, $op; prev: (R1, R2, R3); last: R4; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];);
        impl_stable_all_step!($Trait, $lemma, $op; prev: (R1, R2, R3, R4); last: R5; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5)];);
        impl_stable_all_step!($Trait, $lemma, $op; prev: (R1, R2, R3, R4, R5); last: R6; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5), (All<(R1, R2, R3, R4, R5)>, R6)];);
        impl_stable_all_step!($Trait, $lemma, $op; prev: (R1, R2, R3, R4, R5, R6); last: R7; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5), (All<(R1, R2, R3, R4, R5)>, R6), (All<(R1, R2, R3, R4, R5, R6)>, R7)];);
        impl_stable_all_step!($Trait, $lemma, $op; prev: (R1, R2, R3, R4, R5, R6, R7); last: R8; base: (R1, R2); steps: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4), (All<(R1, R2, R3, R4)>, R5), (All<(R1, R2, R3, R4, R5)>, R6), (All<(R1, R2, R3, R4, R5, R6)>, R7), (All<(R1, R2, R3, R4, R5, R6, R7)>, R8)];);

        impl_stable_any_step!($Trait, $lemma; head: R1; tail: (R2, R3); prefixes: [(R1, Any<(R2, R3)>), (R2, R3)]; last: R3;);
        impl_stable_any_step!($Trait, $lemma; head: R1; tail: (R2, R3, R4); prefixes: [(R1, Any<(R2, R3, R4)>), (R2, Any<(R3, R4)>), (R3, R4)]; last: R4;);
        impl_stable_any_step!($Trait, $lemma; head: R1; tail: (R2, R3, R4, R5); prefixes: [(R1, Any<(R2, R3, R4, R5)>), (R2, Any<(R3, R4, R5)>), (R3, Any<(R4, R5)>), (R4, R5)]; last: R5;);
        impl_stable_any_step!($Trait, $lemma; head: R1; tail: (R2, R3, R4, R5, R6); prefixes: [(R1, Any<(R2, R3, R4, R5, R6)>), (R2, Any<(R3, R4, R5, R6)>), (R3, Any<(R4, R5, R6)>), (R4, Any<(R5, R6)>), (R5, R6)]; last: R6;);
        impl_stable_any_step!($Trait, $lemma; head: R1; tail: (R2, R3, R4, R5, R6, R7); prefixes: [(R1, Any<(R2, R3, R4, R5, R6, R7)>), (R2, Any<(R3, R4, R5, R6, R7)>), (R3, Any<(R4, R5, R6, R7)>), (R4, Any<(R5, R6, R7)>), (R5, Any<(R6, R7)>), (R6, R7)]; last: R7;);
        impl_stable_any_step!($Trait, $lemma; head: R1; tail: (R2, R3, R4, R5, R6, R7, R8); prefixes: [(R1, Any<(R2, R3, R4, R5, R6, R7, R8)>), (R2, Any<(R3, R4, R5, R6, R7, R8)>), (R3, Any<(R4, R5, R6, R7, R8)>), (R4, Any<(R5, R6, R7, R8)>), (R5, Any<(R6, R7, R8)>), (R6, Any<(R7, R8)>), (R7, R8)]; last: R8;);

        impl_stable_all_lift_step!($Trait, $lemma, $op; prev: ((R1, L1), (R2, L2)); last: (R3, L3); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3)];);
        impl_stable_all_lift_step!($Trait, $lemma, $op; prev: ((R1, L1), (R2, L2), (R3, L3)); last: (R4, L4); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4)];);
        impl_stable_all_lift_step!($Trait, $lemma, $op; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4)); last: (R5, L5); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5)];);
        impl_stable_all_lift_step!($Trait, $lemma, $op; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)); last: (R6, L6); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6)];);
        impl_stable_all_lift_step!($Trait, $lemma, $op; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)); last: (R7, L7); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7)];);
        impl_stable_all_lift_step!($Trait, $lemma, $op; prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)); last: (R8, L8); base: (R1, R2); steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3), (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7), (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)), E>, R8)];);
    };
}

impl_stable_combinators!(StableUnderTrim, lemma_stable_under_trim, spec_trim);
impl_stable_nary_steps!(StableUnderTrim, lemma_stable_under_trim, spec_trim);
impl_stable_combinators!(
    StableUnderAsciiLowercase,
    lemma_stable_under_ascii_lowercase,
    spec_ascii_lowercase
);
impl_stable_nary_steps!(
    StableUnderAsciiLowercase,
    lemma_stable_under_ascii_lowercase,
    spec_ascii_lowercase
);
impl_stable_combinators!(
    StableUnderAsciiUppercase,
    lemma_stable_under_ascii_uppercase,
    spec_ascii_uppercase
);
impl_stable_nary_steps!(
    StableUnderAsciiUppercase,
    lemma_stable_under_ascii_uppercase,
    spec_ascii_uppercase
);
