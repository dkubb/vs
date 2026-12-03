//! Retained `SPIKE-02` proof and execution witnesses for deep-model
//! `Trim<String>` (`Seq<char>`) and `AllItems<Trim<NonEmpty>>` (`Seq<Seq<char>>`).
//!
//! Proves with ZERO `assume_specification`, `external_body`, `admit`, or
//! `assume`:
//! - A pure Verus single-pass O(n) UTF-8/char loop `trim_bounds` / `trim_string`
//!   using `vstd::std_specs::char::is_white_space` (`char::is_whitespace`),
//!   `char::len_utf8`, and `vstd::utf8` boundary/injectivity lemmas.
//! - Local stubs `StubNonEmpty`, `PreservesTrimmed`, `StubTrim<R>`, and
//!   `StubAllItems<R>` implementing Layer 0 `SpecRule` + `Rule` over `String`
//!   and `Vec<T>` (specialized to `Vec<String>` -> deep `Seq<Seq<char>>`).
//! - Named proof witness lemmas `lemma_trim_string_canonicalises_and_idempotent`
//!   and `lemma_all_items_trim_deep_model_canonicalises_and_idempotent`.
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

use crate::kernel::carrier::Refined;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel};
use crate::trusted_std::RuleMarker;
use alloc::borrow::ToOwned;
use alloc::string::String;
use alloc::vec::Vec;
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

// ─── Pure Seq<char> Unicode White_Space trim specification ──────────────────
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

/// Exact fixed-point predicate: empty or neither leading nor trailing Unicode
/// `White_Space`.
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

/// Soundness of `spec_trim`: every output satisfies `spec_is_trimmed`.
pub proof fn lemma_trim_is_trimmed(s: Seq<char>)
    ensures
        spec_is_trimmed(spec_trim(s)),
{
    lemma_trim_start_not_leading_ws(s);
    lemma_trim_end_preserves_head_and_trims_tail(spec_trim_start(s));
}

/// Fixed-point idempotence of `spec_trim` on already-trimmed sequences.
pub proof fn lemma_trimmed_idempotent(s: Seq<char>)
    requires
        spec_is_trimmed(s),
    ensures
        spec_trim(s) == s,
{
}

// ─── Pure UTF-8 boundary and injectivity lemmas over vstd::utf8 ─────────────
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

// ─── Pure Verus O(n) UTF-8/char trim loop ───────────────────────────────────
/// Compute exact UTF-8 byte boundaries `(start, end, byte_len)` of `spec_trim(s@)`
/// in a single O(n) pass over `s.chars()` using `char::is_whitespace` and
/// `char::len_utf8`.
pub fn trim_bounds(s: &str) -> (bounds: (usize, usize, usize))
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

/// Canonicalise `raw: String` by stripping leading and trailing Unicode
/// `White_Space`, avoiding reallocation when `raw` is already trimmed.
pub fn trim_string(raw: String) -> (out: String)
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
        let s = raw.as_str();
        let (prefix, _) = s.split_at(end);
        proof {
            encode_utf8_valid_utf8(s@);
            lemma_is_char_boundary_prefix(s.spec_bytes(), start as int, end as int);
            assert(prefix.spec_bytes() == s.spec_bytes().subrange(0, end as int));
        }
        let (_, trimmed_slice) = prefix.split_at(start);
        let out = trimmed_slice.to_owned();
        proof {
            assert(trimmed_slice.spec_bytes() =~= s.spec_bytes().subrange(
                start as int,
                end as int,
            ));
            lemma_encode_utf8_injective(trimmed_slice@, spec_trim(raw@));
        }
        out
    }
}

// ─── Local Layer-1 stubs: StubNonEmpty, PreservesTrimmed, StubTrim<R> ───────
/// Local error stub for `StubNonEmpty`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StubStringError {
    /// String was empty (or all whitespace after `StubTrim`).
    Empty,
}

impl Model for StubStringError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Local stub `NonEmpty` rule over `String`.
pub struct StubNonEmpty;

impl SpecRule<String> for StubNonEmpty {
    type Error = StubStringError;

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

    open spec fn spec_error(_raw: Seq<char>) -> StubStringError {
        StubStringError::Empty
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<String> for StubNonEmpty {
    fn refine(raw: String) -> (res: Result<String, StubStringError>) {
        if raw.is_empty() {
            Err(StubStringError::Empty)
        } else {
            Ok(raw)
        }
    }
}

/// Local preview of `ARC-L1-02` `PreservesTrimmed`: proves an inner rule's
/// canonicalisation never reintroduces leading or trailing Unicode whitespace.
pub trait PreservesTrimmed<T: StableModel<M = Seq<char>>>: SpecRule<T> {
    /// Canonicalising an already-trimmed admissible string keeps it trimmed.
    proof fn lemma_preserves_trimmed(s: Seq<char>)
        requires
            Self::rule_wf(),
            spec_is_trimmed(s),
            Self::spec_admits(s),
        ensures
            spec_is_trimmed(Self::spec_canon(s)),
    ;
}

impl PreservesTrimmed<String> for StubNonEmpty {
    proof fn lemma_preserves_trimmed(s: Seq<char>) {
    }
}

/// Local `Trim<R>` transformer stub over `String` (`ARC-L1-02`).
#[verifier::reject_recursive_types(R)]
pub struct StubTrim<R>(RuleMarker<R>);

impl<R: PreservesTrimmed<String>> SpecRule<String> for StubTrim<R> {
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

impl<R: Rule<String> + PreservesTrimmed<String>> Rule<String> for StubTrim<R> {
    fn refine(raw: String) -> (res: Result<String, R::Error>) {
        let ghost raw_m = raw.model();
        let trimmed = trim_string(raw);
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

// ─── Local Layer-1 stub: StubAllItems<R> over Vec<T> (deep Seq<T::M>) ───────
/// Specification model for [`StubCollectionError`], carrying `int` index so
/// `spec_error` is total over arbitrary mathematical sequences.
#[cfg_attr(
    not(verus_only),
    expect(
        dead_code,
        reason = "spec-only error model enum referenced by Model::M and spec_error"
    )
)]
pub enum SpecCollectionError<EM> {
    /// First element failing `R` at index `index`.
    BadItem { index: int, source: EM },
}

/// Runtime error stub for [`StubAllItems`], carrying an injective [`Model`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum StubCollectionError<E> {
    /// First element failing `R` at index `index`.
    BadItem { index: usize, source: E },
}

impl<E: Model> Model for StubCollectionError<E> {
    type M = SpecCollectionError<E::M>;

    open spec fn model(&self) -> SpecCollectionError<E::M> {
        match self {
            Self::BadItem { index, source } => SpecCollectionError::BadItem {
                index: *index as int,
                source: source.model(),
            },
        }
    }
}

/// Deterministic specification of the first index `>= from` failing `R` in
/// `raw` (or `raw.len()` when all elements from `from` onward are admitted).
pub open spec fn spec_first_bad_item<T: StableModel, R: SpecRule<T>>(
    raw: Seq<T::M>,
    from: int,
) -> int
    decreases raw.len() - from,
{
    if from < 0 || from >= raw.len() {
        raw.len() as int
    } else if !R::spec_admits(raw[from]) {
        from
    } else {
        spec_first_bad_item::<T, R>(raw, from + 1)
    }
}

proof fn lemma_first_bad_item_exact<T: StableModel, R: SpecRule<T>>(
    raw: Seq<T::M>,
    from: int,
    idx: int,
)
    requires
        0 <= from <= idx < raw.len(),
        forall|j: int| from <= j < idx ==> R::spec_admits(#[trigger] raw[j]),
        !R::spec_admits(raw[idx]),
    ensures
        spec_first_bad_item::<T, R>(raw, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(R::spec_admits(raw[from]));
        lemma_first_bad_item_exact::<T, R>(raw, from + 1, idx);
    }
}

proof fn lemma_first_bad_item_witness<T: StableModel, R: SpecRule<T>>(raw: Seq<T::M>, from: int)
    requires
        0 <= from <= raw.len(),
        exists|k: int| from <= k < raw.len() && !R::spec_admits(#[trigger] raw[k]),
    ensures
        from <= spec_first_bad_item::<T, R>(raw, from) < raw.len(),
        !R::spec_admits(raw[spec_first_bad_item::<T, R>(raw, from)]),
        forall|j: int|
            from <= j < spec_first_bad_item::<T, R>(raw, from) ==> R::spec_admits(
                #[trigger] raw[j],
            ),
    decreases raw.len() - from,
{
    if R::spec_admits(raw[from]) {
        lemma_first_bad_item_witness::<T, R>(raw, from + 1);
    }
}

/// Local `AllItems<R>` stub over `Vec<T>` (`ARC-L1-03`).
#[verifier::reject_recursive_types(R)]
pub struct StubAllItems<R>(RuleMarker<R>);

impl<T: StableModel, R: SpecRule<T>> SpecRule<Vec<T>> for StubAllItems<R> {
    type Error = StubCollectionError<R::Error>;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        forall|i: int| 0 <= i < raw.len() ==> R::spec_admits(#[trigger] raw[i])
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        Seq::new(raw.len(), |i: int| R::spec_canon(raw[i]))
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        forall|i: int| 0 <= i < val.len() ==> R::spec_carried(#[trigger] val[i])
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<<R::Error as Model>::M> {
        let idx = spec_first_bad_item::<T, R>(raw, 0);
        SpecCollectionError::BadItem { index: idx, source: R::spec_error(raw[idx]) }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
        let canon = Self::spec_canon(raw);
        assert forall|i: int| 0 <= i < canon.len() implies R::spec_carried(#[trigger] canon[i]) by {
            assert(R::spec_admits(raw[i]));
            R::lemma_canon_carried(raw[i]);
        }
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
        assert forall|i: int| 0 <= i < val.len() implies R::spec_admits(#[trigger] val[i]) by {
            assert(R::spec_carried(val[i]));
            R::lemma_carried_admits(val[i]);
        }
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
        let canon = Self::spec_canon(val);
        assert forall|i: int| 0 <= i < val.len() implies canon[i] == val[i] by {
            assert(R::spec_carried(val[i]));
            R::lemma_carried_idempotent(val[i]);
        }
        assert(canon =~= val);
    }
}

impl<T: StableModel, R: Rule<T>> Rule<Vec<T>> for StubAllItems<R> {
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, StubCollectionError<R::Error>>) {
        let ghost raw_seq = raw@;
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut out: Vec<T> = Vec::with_capacity(len);
        let mut iter = raw.into_iter();
        let mut idx: usize = 0;

        loop
            invariant
                R::rule_wf(),
                len as int == raw_seq.len(),
                raw_model == raw.model(),
                raw_model == Seq::new(raw_seq.len(), |i: int| raw_seq[i].model()),
                0 <= idx <= len,
                out@.len() == idx,
                iter.obeys_prophetic_iter_laws(),
                iter.remaining() == raw_seq.subrange(idx as int, raw_seq.len() as int),
                forall|j: int| 0 <= j < idx ==> R::spec_admits(#[trigger] raw_model[j]),
                forall|j: int|
                    0 <= j < idx ==> (#[trigger] out@[j]).model() == R::spec_canon(raw_model[j])
                        && R::spec_carried(out@[j].model()),
            decreases len - idx,
        {
            if let Some(item) = iter.next() {
                let item_res = R::refine(item);
                proof {
                    assert(item == raw_seq[idx as int]);
                    assert(item.model() == raw_model[idx as int]);
                }
                match item_res {
                    Ok(canon) => {
                        out.push(canon);
                        #[expect(
                            clippy::arithmetic_side_effects,
                            reason = "Verus proves iter.remaining().len() > 0 so idx < len <= usize::MAX"
                        )]
                        {
                            idx += 1;
                        }
                    },
                    Err(source) => {
                        proof {
                            lemma_first_bad_item_exact::<T, R>(raw_model, 0, idx as int);
                            assert(!Self::spec_admits(raw_model));
                        }
                        return Err(StubCollectionError::BadItem { index: idx, source });
                    },
                }
            } else {
                proof {
                    assert(idx == len);
                    assert(out.model() =~= Self::spec_canon(raw_model));
                    assert(Self::spec_admits(raw_model));
                    assert(Self::spec_carried(out.model()));
                }
                return Ok(out);
            }
        }
    }
}

// ─── Named SPIKE-02 proof witness lemmas & end-to-end Refined witnesses ─────
/// Named `SPIKE-02` proof witness: `Trim<NonEmpty>` over `String` (`Seq<char>`)
/// satisfies canonicalisation, carried fixed-point idempotence, and exact
/// rejection error projection.
pub proof fn lemma_trim_string_canonicalises_and_idempotent(raw: Seq<char>)
    ensures
        <StubTrim<StubNonEmpty> as SpecRule<String>>::rule_wf(),
        <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_admits(raw) ==> (<StubTrim<
            StubNonEmpty,
        > as SpecRule<String>>::spec_canon(raw) == spec_trim(raw) && <StubTrim<
            StubNonEmpty,
        > as SpecRule<String>>::spec_carried(
            <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_canon(raw),
        ) && <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_canon(
            <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_canon(raw),
        ) == <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_canon(raw)),
        <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_carried(raw) ==> (<StubTrim<
            StubNonEmpty,
        > as SpecRule<String>>::spec_admits(raw) && <StubTrim<StubNonEmpty> as SpecRule<
            String,
        >>::spec_canon(raw) == raw),
        !<StubTrim<StubNonEmpty> as SpecRule<String>>::spec_admits(raw) ==> (<StubTrim<
            StubNonEmpty,
        > as SpecRule<String>>::spec_error(raw) == StubStringError::Empty),
{
    if <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_admits(raw) {
        <StubTrim<StubNonEmpty> as SpecRule<String>>::lemma_canon_carried(raw);
        let canon = <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_canon(raw);
        <StubTrim<StubNonEmpty> as SpecRule<String>>::lemma_carried_idempotent(canon);
    }
    if <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_carried(raw) {
        <StubTrim<StubNonEmpty> as SpecRule<String>>::lemma_carried_admits(raw);
        <StubTrim<StubNonEmpty> as SpecRule<String>>::lemma_carried_idempotent(raw);
    }
}

/// Named `SPIKE-02` proof witness: `AllItems<Trim<NonEmpty>>` over
/// `Vec<String>` (`Seq<Seq<char>>`) satisfies deep elementwise canonicalisation,
/// carried fixed-point idempotence, and exact first-failing-index errors.
pub proof fn lemma_all_items_trim_deep_model_canonicalises_and_idempotent(raw: Seq<Seq<char>>)
    ensures
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::rule_wf(),
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw) ==> (
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_carried(
            <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw),
        ) && <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(
            <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw),
        ) == <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw) && (
        forall|i: int|
            0 <= i < raw.len() ==> #[trigger] <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<
                Vec<String>,
            >>::spec_canon(raw)[i] == spec_trim(raw[i]) && spec_is_trimmed(
                <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw)[i],
            ))),
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_carried(raw) ==> (
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw)
            && <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(raw)
            == raw),
        !<StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw) ==> ({
            let idx = spec_first_bad_item::<String, StubTrim<StubNonEmpty>>(raw, 0);
            0 <= idx < raw.len() && !<StubTrim<StubNonEmpty> as SpecRule<String>>::spec_admits(
                raw[idx],
            ) && (forall|j: int|
                0 <= j < idx ==> <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_admits(
                    #[trigger] raw[j],
                )) && <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_error(
                raw,
            ) == SpecCollectionError::BadItem { index: idx, source: StubStringError::Empty }
        }),
{
    if <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_admits(raw) {
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::lemma_canon_carried(raw);
        let canon = <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_canon(
            raw,
        );
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::lemma_carried_idempotent(
            canon,
        );
    } else {
        lemma_first_bad_item_witness::<String, StubTrim<StubNonEmpty>>(raw, 0);
    }
    if <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::spec_carried(raw) {
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::lemma_carried_admits(raw);
        <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<Vec<String>>>::lemma_carried_idempotent(
            raw,
        );
    }
}

/// End-to-end executable witness: refining a `String` through
/// `Refined<String, StubTrim<StubNonEmpty>>` canonicalises to `spec_trim`,
/// carries fixed-point idempotence across re-refinement, and reports exact errors.
pub fn witness_refine_trim_string(raw: String) -> (res: Result<
    Refined<String, StubTrim<StubNonEmpty>>,
    StubStringError,
>)
    ensures
        res.is_ok() <==> <StubTrim<StubNonEmpty> as SpecRule<String>>::spec_admits(raw.model()),
        match res {
            Ok(v) => v.model() == spec_trim(raw.model()) && spec_is_trimmed(v.model())
                && v.model().len() > 0,
            Err(e) => e.model() == StubStringError::Empty,
        },
{
    let ghost raw_m = raw.model();
    proof {
        lemma_trim_string_canonicalises_and_idempotent(raw_m);
    }
    Refined::<String, StubTrim<StubNonEmpty>>::try_new(raw)
}

/// End-to-end executable witness: re-refining a carried `Refined<String, StubTrim<StubNonEmpty>>`
/// is statically proved to succeed with the identical logical `Seq<char>` model.
pub fn witness_trim_roundtrip_idempotent(v: Refined<String, StubTrim<StubNonEmpty>>) -> (res:
    Result<Refined<String, StubTrim<StubNonEmpty>>, StubStringError>)
    ensures
        res.is_ok(),
        res.unwrap().model() == v.model(),
{
    let inner = v.into_inner();
    proof {
        lemma_trim_string_canonicalises_and_idempotent(inner.model());
    }
    Refined::<String, StubTrim<StubNonEmpty>>::try_new(inner)
}

/// Shorthand for the nested `AllItems<Trim<NonEmpty>>` refined vector type.
pub type RefinedTrimmedVec = Refined<Vec<String>, StubAllItems<StubTrim<StubNonEmpty>>>;

/// Shorthand for the nested `AllItems<Trim<NonEmpty>>` rejection error type.
pub type TrimmedVecError = StubCollectionError<StubStringError>;

/// End-to-end executable witness: re-refining a carried
/// `Refined<Vec<String>, StubAllItems<StubTrim<StubNonEmpty>>>` is statically
/// proved to succeed with the identical deep `Seq<Seq<char>>` model.
pub fn witness_all_items_trim_roundtrip_idempotent(v: RefinedTrimmedVec) -> (res: Result<
    RefinedTrimmedVec,
    TrimmedVecError,
>)
    ensures
        res.is_ok(),
        res.unwrap().model() == v.model(),
{
    let inner = v.into_inner();
    proof {
        lemma_all_items_trim_deep_model_canonicalises_and_idempotent(inner.model());
    }
    Refined::<Vec<String>, StubAllItems<StubTrim<StubNonEmpty>>>::try_new(inner)
}

/// End-to-end executable witness: refining `Vec<String>` through
/// `Refined<Vec<String>, StubAllItems<StubTrim<StubNonEmpty>>>` proves deep
/// `Seq<Seq<char>>` canonicalisation and exact first-failing-index errors.
pub fn witness_refine_all_items_trim(raw: Vec<String>) -> (res: Result<
    RefinedTrimmedVec,
    TrimmedVecError,
>)
    ensures
        res.is_ok() <==> <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<
            Vec<String>,
        >>::spec_admits(raw.model()),
        match res {
            Ok(v) => v.model() == <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<
                Vec<String>,
            >>::spec_canon(raw.model()) && <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<
                Vec<String>,
            >>::spec_carried(v.model()),
            Err(e) => e.model() == <StubAllItems<StubTrim<StubNonEmpty>> as SpecRule<
                Vec<String>,
            >>::spec_error(raw.model()),
        },
{
    let ghost raw_m = raw.model();
    proof {
        lemma_all_items_trim_deep_model_canonicalises_and_idempotent(raw_m);
    }
    Refined::<Vec<String>, StubAllItems<StubTrim<StubNonEmpty>>>::try_new(raw)
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;

    use super::{
        StubAllItems, StubCollectionError, StubNonEmpty, StubStringError, StubTrim, trim_string,
        witness_all_items_trim_roundtrip_idempotent, witness_refine_all_items_trim,
        witness_refine_trim_string, witness_trim_roundtrip_idempotent,
    };
    use crate::kernel::traits::Rule;

    #[test]
    fn trim_string_handles_ascii_unicode_whitespace_and_fast_path() {
        // Already trimmed (fast path: start == 0 && end == byte_len)
        assert_eq!(trim_string(String::new()), "");
        assert_eq!(trim_string(String::from("hello")), "hello");
        assert_eq!(trim_string(String::from("café🦀")), "café🦀");

        // Leading only, trailing only, and both ASCII whitespace
        assert_eq!(trim_string(String::from("  \t\nhello")), "hello");
        assert_eq!(trim_string(String::from("hello \r\n")), "hello");
        assert_eq!(
            trim_string(String::from(" \t hello world \n ")),
            "hello world"
        );

        // Multi-byte Unicode White_Space (NBSP U+00A0, ideographic space U+3000,
        // Ogham space mark U+1680, em space U+2003) around multi-byte scalars.
        assert_eq!(
            trim_string(String::from(
                "\u{00A0}\u{3000}héllo 世界 🦀\u{1680}\u{2003}"
            )),
            "héllo 世界 🦀"
        );

        // Single-char and internal Unicode whitespace preservation.
        assert_eq!(trim_string(String::from("a")), "a");
        assert_eq!(trim_string(String::from(" a ")), "a");
        assert_eq!(trim_string(String::from("\u{3000}🦀\u{00A0}")), "🦀");
        assert_eq!(
            trim_string(String::from(" \t a\u{3000}b \n ")),
            "a\u{3000}b"
        );

        // U+200B ZERO WIDTH SPACE is NOT Unicode White_Space and MUST be preserved.
        assert_eq!(trim_string(String::from(" \u{200B} ")), "\u{200B}");

        // All-whitespace strings trim to empty.
        assert_eq!(trim_string(String::from("   \t\n\u{00A0}\u{3000}")), "");
    }

    #[test]
    fn trim_non_empty_canonicalises_rejects_whitespace_and_is_idempotent() {
        // Admitted inputs canonicalise and remain fixed points on re-refinement.
        let refined = witness_refine_trim_string(String::from("\u{3000}  hello 🦀 \u{00A0}"))
            .expect("non-whitespace content is admitted");
        assert_eq!(refined.as_inner(), "hello 🦀");

        let re_refined = witness_trim_roundtrip_idempotent(refined)
            .expect("carried value is always re-admitted");
        assert_eq!(re_refined.as_inner(), "hello 🦀");

        // Empty and all-whitespace inputs fail with StubStringError::Empty.
        assert_eq!(
            witness_refine_trim_string(String::new()),
            Err(StubStringError::Empty)
        );
        assert_eq!(
            witness_refine_trim_string(String::from(" \t\r\n\u{00A0}\u{3000}")),
            Err(StubStringError::Empty)
        );
        assert!(<StubTrim<StubNonEmpty> as Rule<String>>::accepts(
            String::from(" ok ")
        ));
        assert!(!<StubTrim<StubNonEmpty> as Rule<String>>::accepts(
            String::from("   ")
        ));
    }

    #[test]
    fn all_items_trim_non_empty_verifies_deep_vec_string_and_first_bad_index() {
        // Empty vec is vacuously admitted.
        let empty = witness_refine_all_items_trim(Vec::new()).expect("empty vec admitted");
        assert_eq!(empty.as_inner(), &Vec::<String>::new());

        // Multi-item vec with ASCII + Unicode whitespace and multi-byte scalars.
        let raw = vec![
            String::from("  alpha  "),
            String::from("\u{00A0}βeta\u{3000}"),
            String::from("gamma🦀"),
        ];
        let refined = witness_refine_all_items_trim(raw).expect("all items non-empty after trim");
        assert_eq!(
            refined.as_inner(),
            &vec![
                String::from("alpha"),
                String::from("βeta"),
                String::from("gamma🦀"),
            ]
        );

        // Idempotence: re-refining carried Vec<String> succeeds identically.
        let again = witness_all_items_trim_roundtrip_idempotent(refined)
            .expect("carried vec is a fixed point");
        assert_eq!(
            again.as_inner(),
            &vec![
                String::from("alpha"),
                String::from("βeta"),
                String::from("gamma🦀"),
            ]
        );

        // Exact first-failing-index error (both index 0 and later index with multiple bad items).
        let err_first = witness_refine_all_items_trim(vec![
            String::from("   "),
            String::from("ok"),
            String::new(),
        ])
        .expect_err("index 0 fails first");
        assert_eq!(
            err_first,
            StubCollectionError::BadItem {
                index: 0,
                source: StubStringError::Empty,
            }
        );

        let err_middle = witness_refine_all_items_trim(vec![
            String::from(" ok "),
            String::from("\u{3000}\t"),
            String::new(),
        ])
        .expect_err("index 1 fails before index 2");
        assert_eq!(
            err_middle,
            StubCollectionError::BadItem {
                index: 1,
                source: StubStringError::Empty,
            }
        );

        assert!(<StubAllItems<StubTrim<StubNonEmpty>> as Rule<
            Vec<String>,
        >>::accepts(vec![String::from(" x ")]));
        assert!(!<StubAllItems<StubTrim<StubNonEmpty>> as Rule<
            Vec<String>,
        >>::accepts(vec![String::from(" ")]));
    }
}
