//! Layer 2 self-hosted [`ClosedSetError`] and verified UTF-8-safe char-prefix
//! truncation (`ARC-L2-03`, `ARC-MIG-01`, `VS-SELF-03`, `VS-PRIM-06`,
//! `VS-CORE-05`, `VS-VERUS-04`).
//!
//! Stores the offending input preview inside `Refined<String, LenChars<0, 64>>`
//! built via a pure-Verus scalar-prefix loop (never slicing UTF-8 bytes
//! directly, zero TCB bridges, zero panics), and projects the expected member
//! table directly from the single authoritative [`ClosedSet::members`] source
//! of truth via a zero-sized `RuleMarker<E>` so error payloads carry zero
//! redundant slice state.

use crate::kernel::carrier::Refined;
#[cfg(verus_only)]
use crate::kernel::traits::SpecRule;
use crate::kernel::traits::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
use crate::primitive::closed_set_core::ClosedSet;
use crate::primitive::string::{LenChars, str_cmp};
use crate::trusted_std::RuleMarker;
use alloc::string::String;
use core::cmp::Ordering;
use core::fmt::{self, Debug, Display, Formatter};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::cmp::PartialEqSpecImpl;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

/// Maximum number of Unicode scalar values retained in a [`ClosedSetError`]
/// offending-input preview (`ARC-L2-03`, `VS-SELF-03`).
pub const CLOSED_SET_ERROR_MAX_CHARS: usize = 64;

/// Maximum number of expected member wire strings rendered by
/// [`ClosedSetError`]'s [`Display`] implementation before emitting an
/// `… (N total)` summary suffix (`ARC-MIG-01`).
const MAX_RENDERED_MEMBERS: usize = 8;

/// Exact mathematical prefix of `s` truncated to at most `max_chars` Unicode
/// scalar values.
pub open spec fn spec_truncate_chars(s: Seq<char>, max_chars: int) -> Seq<char> {
    if max_chars <= 0 {
        Seq::empty()
    } else if s.len() <= max_chars {
        s
    } else {
        s.subrange(0, max_chars)
    }
}

/// Mathematical specification of exact closed-set wire-string lookup over
/// `E::spec_members()`.
pub open spec fn spec_closed_set_parse<E: ClosedSet>(raw: Seq<char>) -> Option<E> {
    if exists|i: int|
        0 <= i < E::spec_members().len() && (#[trigger] E::spec_members()[i]).0 == raw {
        let i = choose|i: int|
            0 <= i < E::spec_members().len() && (#[trigger] E::spec_members()[i]).0 == raw;
        Some(E::spec_members()[i].1)
    } else {
        None
    }
}

/// Verified UTF-8-safe char-prefix truncation returning a self-hosted
/// `Refined<String, LenChars<0, 64>>` (`ARC-L2-03`, `VS-SELF-03`).
///
/// Iterates Unicode scalar values via `str::chars()` and copies at most
/// [`CLOSED_SET_ERROR_MAX_CHARS`] scalars into a fresh `String`, so it can
/// never slice mid-UTF-8 codepoint or panic on multi-byte boundaries.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "loop guard `count < CLOSED_SET_ERROR_MAX_CHARS` (64) proves `count += 1` cannot overflow"
)]
#[cfg_attr(
    not(verus_only),
    expect(
        clippy::semicolon_if_nothing_returned,
        reason = "trailing Verus proof block erases in ordinary cargo"
    )
)]
#[must_use]
pub fn truncate_char_prefix(raw: &str) -> (out: Refined<
    String,
    LenChars<0, CLOSED_SET_ERROR_MAX_CHARS>,
>)
    ensures
        out.model() == spec_truncate_chars(raw@, CLOSED_SET_ERROR_MAX_CHARS as int),
        out.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
        out.model().len() <= raw@.len(),
        forall|i: int| 0 <= i < out.model().len() ==> out.model()[i] == raw@[i],
{
    let mut out = String::new();
    let mut iter = raw.chars();
    let mut count: usize = 0;

    while count < CLOSED_SET_ERROR_MAX_CHARS
        invariant
            0 <= count <= CLOSED_SET_ERROR_MAX_CHARS,
            count as int <= raw@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == raw@.subrange(count as int, raw@.len() as int),
            out@ == raw@.subrange(0, count as int),
        decreases CLOSED_SET_ERROR_MAX_CHARS - count,
    {
        if let Some(ch) = iter.next() {
            out.push(ch);
            proof {
                assert(ch == raw@[count as int]);
                assert(out@ =~= raw@.subrange(0, count as int + 1));
            }
            count += 1;
            proof {
                assert(iter.remaining() =~= raw@.subrange(count as int, raw@.len() as int));
            }
        } else {
            proof {
                assert(count as int == raw@.len());
                assert(out@ =~= raw@);
                assert(out@ =~= spec_truncate_chars(raw@, CLOSED_SET_ERROR_MAX_CHARS as int));
                assert(<LenChars<0, CLOSED_SET_ERROR_MAX_CHARS> as SpecRule<String>>::rule_wf());
                assert(<LenChars<0, CLOSED_SET_ERROR_MAX_CHARS> as SpecRule<String>>::spec_carried(
                    out.model(),
                ));
            }
            return Refined::<String, LenChars<0, CLOSED_SET_ERROR_MAX_CHARS>>::from_proven(out);
        }
    }

    proof {
        assert(count == CLOSED_SET_ERROR_MAX_CHARS);
        if raw@.len() <= CLOSED_SET_ERROR_MAX_CHARS as int {
            assert(raw@.subrange(0, count as int) =~= raw@);
        }
        assert(out@ =~= spec_truncate_chars(raw@, CLOSED_SET_ERROR_MAX_CHARS as int));
        assert(<LenChars<0, CLOSED_SET_ERROR_MAX_CHARS> as SpecRule<String>>::rule_wf());
        assert(<LenChars<0, CLOSED_SET_ERROR_MAX_CHARS> as SpecRule<String>>::spec_carried(
            out.model(),
        ));
    }
    Refined::<String, LenChars<0, CLOSED_SET_ERROR_MAX_CHARS>>::from_proven(out)
}

/// Self-hosted rejection error returned when a wire string does not match any
/// member of closed set `E` (`ARC-L2-03`, `VS-SELF-03`, `VS-PRIM-06`,
/// `VS-CORE-05`).
///
/// Carries the offending input preview in a verified
/// `Refined<String, LenChars<0, 64>>` carrier built by
/// [`truncate_char_prefix`] and exposes the expected member table directly
/// from [`ClosedSet::members`] without storing a redundant slice pointer.
///
/// External callers cannot bypass bounded construction via struct literals:
///
/// ```compile_fail
/// use vs_core::{ClosedSet, ClosedSetError, LenChars, Refined};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// enum Toggle {
///     On,
///     Off,
/// }
///
/// impl ClosedSet for Toggle {
///     fn members() -> &'static [(&'static str, Self)] {
///         &[("on", Self::On), ("off", Self::Off)]
///     }
///
///     fn index_of(self) -> usize {
///         match self {
///             Self::On => 0,
///             Self::Off => 1,
///         }
///     }
///
///     fn as_str(self) -> &'static str {
///         match self {
///             Self::On => "on",
///             Self::Off => "off",
///         }
///     }
/// }
///
/// let preview = Refined::<String, LenChars<0, 64>>::try_new(String::from("bad")).unwrap();
/// let _bypass = ClosedSetError::<Toggle> { value: preview, marker: core::marker::PhantomData };
/// ```
#[verifier::reject_recursive_types(E)]
#[repr(transparent)]
pub struct ClosedSetError<E: ClosedSet> {
    value: Refined<String, LenChars<0, CLOSED_SET_ERROR_MAX_CHARS>>,
    marker: RuleMarker<E>,
}

impl<E: ClosedSet> Model for ClosedSetError<E> {
    type M = Seq<char>;

    closed spec fn model(&self) -> Seq<char> {
        self.value.model()
    }
}

impl<E: ClosedSet> StableModel for ClosedSetError<E> {

}

impl<E: ClosedSet> VerifiedClone for ClosedSetError<E> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        proof {
            use_type_invariant(self);
        }
        Self { value: self.value.verified_clone(), marker: RuleMarker::new() }
    }
}

impl<E: ClosedSet> VerifiedEq for ClosedSetError<E> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.value.verified_eq(&other.value)
    }
}

impl<E: ClosedSet> VerifiedOrd for ClosedSetError<E> {
    open spec fn spec_lt(a: Seq<char>, b: Seq<char>) -> bool {
        <String as VerifiedOrd>::spec_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<char>) {
        <String as VerifiedOrd>::lemma_ord_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>) {
        <String as VerifiedOrd>::lemma_ord_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<char>, b: Seq<char>) {
        <String as VerifiedOrd>::lemma_ord_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        self.value.verified_cmp(&other.value)
    }
}

impl<E: ClosedSet> ClosedSetError<E> {
    /// Type invariant ensuring the offending-value preview never exceeds
    /// [`CLOSED_SET_ERROR_MAX_CHARS`] Unicode scalar values.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.value.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int
    }

    /// Expose the carried bounded-length invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            self.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
    {
        use_type_invariant(self);
    }

    /// Build a bounded closed-set rejection error for `raw`, truncating the
    /// retained preview to at most [`CLOSED_SET_ERROR_MAX_CHARS`] Unicode
    /// scalar values without splitting UTF-8 codepoints.
    #[inline]
    #[must_use]
    pub fn new(raw: &str) -> (out: Self)
        ensures
            out.model() == spec_truncate_chars(raw@, CLOSED_SET_ERROR_MAX_CHARS as int),
            out.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
            out.model().len() <= raw@.len(),
            forall|i: int| 0 <= i < out.model().len() ==> (#[trigger] out.model()[i]) == raw@[i],
    {
        let value = truncate_char_prefix(raw);
        Self { value, marker: RuleMarker::new() }
    }

    /// Borrow the verified length-bounded offending input preview carrier.
    #[inline]
    #[must_use]
    pub const fn bounded_value(&self) -> (ret: &Refined<
        String,
        LenChars<0, CLOSED_SET_ERROR_MAX_CHARS>,
    >)
        ensures
            ret.model() == self.model(),
            ret.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
    {
        proof {
            use_type_invariant(self);
        }
        &self.value
    }

    /// Consume `self` and return the verified length-bounded offending input
    /// preview carrier.
    #[inline]
    #[must_use]
    pub fn into_bounded_value(self) -> (ret: Refined<
        String,
        LenChars<0, CLOSED_SET_ERROR_MAX_CHARS>,
    >)
        ensures
            ret.model() == self.model(),
            ret.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
    {
        proof {
            use_type_invariant(&self);
        }
        self.value
    }

    /// Borrow the offending input preview as a `&str` (guaranteed at most
    /// [`CLOSED_SET_ERROR_MAX_CHARS`] Unicode scalar values).
    #[inline]
    #[must_use]
    pub const fn value(&self) -> (ret: &str)
        ensures
            ret@ == self.model(),
            ret@.len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
    {
        proof {
            use_type_invariant(self);
        }
        self.value.as_inner().as_str()
    }

    /// Borrow the authoritative expected member table [`ClosedSet::members`]
    /// for `E`.
    #[inline]
    #[must_use]
    pub fn expected(&self) -> (table: &'static [(&'static str, E)])
        ensures
            table@.len() == E::spec_members().len(),
            forall|i: int|
                #![trigger table@[i]]
                #![trigger E::spec_members()[i]]
                0 <= i < table@.len() ==> table@[i].0@ == E::spec_members()[i].0 && table@[i].1
                    == E::spec_members()[i].1,
    {
        E::members()
    }
}

impl<E: ClosedSet> Clone for ClosedSetError<E> {
    #[inline]
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

#[cfg(verus_only)]
impl<E: ClosedSet> PartialEqSpecImpl for ClosedSetError<E> {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.model() == other.model()
    }
}

impl<E: ClosedSet> PartialEq for ClosedSetError<E> {
    #[inline]
    fn eq(&self, other: &Self) -> (eq: bool)
        ensures
            eq <==> (self.model() == other.model()),
    {
        self.verified_eq(other)
    }
}

impl<E: ClosedSet> Eq for ClosedSetError<E> {

}

/// Parse a wire string against `E`'s authoritative [`ClosedSet::members`]
/// table, returning [`ClosedSetError`] on mismatch (`VS-PRIM-06`, `ARC-L2-03`).
///
/// Matching is exact (case-sensitive, no trimming). Under Verus, proves
/// biconditional agreement with `spec_closed_set_parse` and exact lossless
/// round-trip with [`ClosedSet::as_str`].
///
/// # Errors
///
/// Returns [`ClosedSetError<E>`] carrying the input truncated to at most
/// [`CLOSED_SET_ERROR_MAX_CHARS`] Unicode scalars when `raw` does not match
/// any wire string in [`ClosedSet::members`].
pub fn parse_closed_set<E: ClosedSet>(raw: &str) -> (res: Result<E, ClosedSetError<E>>)
    ensures
        match res {
            Ok(v) => {
                &&& spec_closed_set_parse::<E>(raw@) == Some(v)
                &&& E::spec_members()[E::spec_index(v)].0 == raw@
            },
            Err(e) => {
                &&& spec_closed_set_parse::<E>(raw@) is None
                &&& e.model() == spec_truncate_chars(raw@, CLOSED_SET_ERROR_MAX_CHARS as int)
                &&& e.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int
            },
        },
{
    proof {
        E::lemma_table_wf();
    }
    let table = E::members();
    let len = table.len();
    let mut idx: usize = 0;

    while idx < len
        invariant
            0 <= idx <= len,
            len == table@.len(),
            table@.len() == E::spec_members().len(),
            forall|i: int|
                #![trigger table@[i]]
                #![trigger E::spec_members()[i]]
                0 <= i < table@.len() ==> table@[i].0@ == E::spec_members()[i].0 && table@[i].1
                    == E::spec_members()[i].1,
            forall|j: int| 0 <= j < idx ==> (#[trigger] E::spec_members()[j]).0 != raw@,
        decreases len - idx,
    {
        #[expect(
            clippy::indexing_slicing,
            reason = "loop guard `idx < len` proves `idx < table.len()` in Verus"
        )]
        let (wire, variant) = table[idx];
        if matches!(str_cmp(wire, raw), Ordering::Equal) {
            proof {
                E::lemma_table_wf();
                E::lemma_bijection(variant);
                assert(E::spec_members()[idx as int].0 == raw@);
                assert(E::spec_members()[idx as int].1 == variant);
                assert(exists|i: int|
                    0 <= i < E::spec_members().len() && (#[trigger] E::spec_members()[i]).0
                        == raw@);
                let chosen = choose|i: int|
                    0 <= i < E::spec_members().len() && (#[trigger] E::spec_members()[i]).0 == raw@;
                if chosen != idx as int {
                    if chosen < idx as int {
                        assert(E::spec_members()[chosen].0 != E::spec_members()[idx as int].0);
                    } else {
                        assert(E::spec_members()[idx as int].0 != E::spec_members()[chosen].0);
                    }
                    assert(false);
                }
                assert(chosen == idx as int);
                let v_idx = E::spec_index(variant);
                if v_idx != idx as int {
                    if v_idx < idx as int {
                        assert(E::spec_members()[v_idx].1 != E::spec_members()[idx as int].1);
                    } else {
                        assert(E::spec_members()[idx as int].1 != E::spec_members()[v_idx].1);
                    }
                    assert(false);
                }
                assert(v_idx == idx as int);
            }
            return Ok(variant);
        }
        proof {
            assert(E::spec_members()[idx as int].0 != raw@);
        }
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "loop guard `idx < len` proves `idx + 1 <= usize::MAX`"
        )]
        {
            idx += 1;
        }
    }

    proof {
        assert(forall|i: int|
            0 <= i < E::spec_members().len() ==> (#[trigger] E::spec_members()[i]).0 != raw@);
    }
    Err(ClosedSetError::new(raw))
}

} // verus!
/// Non-generic renderer for a bounded quoted list of expected [`ClosedSet`]
/// wire strings (`<= MAX_RENDERED_MEMBERS`, plus an overflow summary).
pub(crate) fn fmt_expected_members(
    f: &mut Formatter<'_>,
    total: usize,
    names: &mut dyn Iterator<Item = &'static str>,
) -> fmt::Result {
    for (i, name) in names.take(MAX_RENDERED_MEMBERS).enumerate() {
        if i > 0 {
            f.write_str(", ")?;
        }
        write!(f, "\"{name}\"")?;
    }
    if total > MAX_RENDERED_MEMBERS {
        write!(f, ", … ({total} total)")?;
    }
    Ok(())
}

/// Non-generic renderer for [`ClosedSetError`]'s [`Display`] output so the
/// cap condition (`total > MAX_RENDERED_MEMBERS`) and every formatter error
/// branch live in one monomorphic function (`ARC-MIG-01`).
fn fmt_closed_set_error(
    f: &mut Formatter<'_>,
    value: &str,
    total: usize,
    names: &mut dyn Iterator<Item = &'static str>,
) -> fmt::Result {
    write!(
        f,
        "invalid value \"{}\": expected one of ",
        value.escape_debug(),
    )?;
    fmt_expected_members(f, total, names)
}

impl<E: ClosedSet + Debug> Debug for ClosedSetError<E> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClosedSetError")
            .field("value", &self.value())
            .field("expected", &self.expected())
            .finish()
    }
}

impl<E: ClosedSet> Display for ClosedSetError<E> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let expected = self.expected();
        fmt_closed_set_error(
            f,
            self.value(),
            expected.len(),
            &mut expected.iter().map(|&(wire, _)| wire),
        )
    }
}

impl<E: ClosedSet + Debug> core::error::Error for ClosedSetError<E> {}

#[cfg(any(test, verus_only))]
verus! {

use crate::primitive::closed_set_witnesses::WitnessStatus;

/// Proof witness: `parse_closed_set` is the exact lossless left inverse of
/// `ClosedSet::as_str`.
fn witness_parse_as_str_roundtrip(v: WitnessStatus) -> (res: Result<
    WitnessStatus,
    ClosedSetError<WitnessStatus>,
>)
    ensures
        res == Ok(v),
{
    let wire = v.as_str();
    let res = parse_closed_set::<WitnessStatus>(wire);
    proof {
        WitnessStatus::lemma_table_wf();
        WitnessStatus::lemma_bijection(v);
        let vi = WitnessStatus::spec_index(v);
        assert(WitnessStatus::spec_members()[vi].0 == wire@);
        assert(exists|i: int|
            0 <= i < WitnessStatus::spec_members().len() && (
            #[trigger] WitnessStatus::spec_members()[i]).0 == wire@);
        match res {
            Ok(out) => {
                let oi = WitnessStatus::spec_index(out);
                WitnessStatus::lemma_bijection(out);
                if oi != vi {
                    if oi < vi {
                        assert(WitnessStatus::spec_members()[oi].0
                            != WitnessStatus::spec_members()[vi].0);
                    } else {
                        assert(WitnessStatus::spec_members()[vi].0
                            != WitnessStatus::spec_members()[oi].0);
                    }
                    assert(false);
                }
                assert(out == v);
            },
            Err(_) => {
                assert(false);
            },
        }
    }
    res
}

/// Proof witness: `ClosedSetError::new` preserves short strings verbatim and
/// truncates strings exceeding 64 Unicode scalars to exact 64-char prefixes.
fn witness_error_truncation_and_eq(a: &str, b: &str) -> (pair: (
    ClosedSetError<WitnessStatus>,
    ClosedSetError<WitnessStatus>,
))
    ensures
        pair.0.model() == spec_truncate_chars(a@, CLOSED_SET_ERROR_MAX_CHARS as int),
        pair.1.model() == spec_truncate_chars(b@, CLOSED_SET_ERROR_MAX_CHARS as int),
        pair.0.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
        pair.1.model().len() <= CLOSED_SET_ERROR_MAX_CHARS as int,
{
    let ea = ClosedSetError::<WitnessStatus>::new(a);
    let eb = ClosedSetError::<WitnessStatus>::new(b);
    proof {
        ea.lemma_wf();
        eb.lemma_wf();
    }
    (ea, eb)
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::{String, ToString};
    use core::cmp::Ordering;
    use core::fmt::{self, Write as _};
    use core::mem::{align_of, size_of};

    use super::{
        CLOSED_SET_ERROR_MAX_CHARS, ClosedSetError, parse_closed_set, truncate_char_prefix,
        witness_error_truncation_and_eq, witness_parse_as_str_roundtrip,
    };
    use crate::kernel::traits::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
    use crate::primitive::closed_set_core::{ClosedSet, verify_table};
    use crate::primitive::closed_set_witnesses::WitnessStatus;

    fn assert_stable<T: Model + StableModel>() {}
    fn assert_error<E: core::error::Error>() {}

    /// Handwritten 8-member closed set exercising the exact `MAX_RENDERED_MEMBERS`
    /// boundary (must NOT emit the `… (N total)` overflow suffix).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Octet {
        O0,
        O1,
        O2,
        O3,
        O4,
        O5,
        O6,
        O7,
    }

    const OCTET_MEMBERS: [(&str, Octet); 8] = [
        ("o0", Octet::O0),
        ("o1", Octet::O1),
        ("o2", Octet::O2),
        ("o3", Octet::O3),
        ("o4", Octet::O4),
        ("o5", Octet::O5),
        ("o6", Octet::O6),
        ("o7", Octet::O7),
    ];

    impl ClosedSet for Octet {
        fn members() -> &'static [(&'static str, Self)] {
            &OCTET_MEMBERS
        }

        fn index_of(self) -> usize {
            match self {
                Self::O0 => 0,
                Self::O1 => 1,
                Self::O2 => 2,
                Self::O3 => 3,
                Self::O4 => 4,
                Self::O5 => 5,
                Self::O6 => 6,
                Self::O7 => 7,
            }
        }

        fn as_str(self) -> &'static str {
            match self {
                Self::O0 => "o0",
                Self::O1 => "o1",
                Self::O2 => "o2",
                Self::O3 => "o3",
                Self::O4 => "o4",
                Self::O5 => "o5",
                Self::O6 => "o6",
                Self::O7 => "o7",
            }
        }
    }

    /// Handwritten 10-member closed set exercising the > 8 Display cap.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Digit {
        D0,
        D1,
        D2,
        D3,
        D4,
        D5,
        D6,
        D7,
        D8,
        D9,
    }

    const DIGIT_MEMBERS: [(&str, Digit); 10] = [
        ("zero", Digit::D0),
        ("one", Digit::D1),
        ("two", Digit::D2),
        ("three", Digit::D3),
        ("four", Digit::D4),
        ("five", Digit::D5),
        ("six", Digit::D6),
        ("seven", Digit::D7),
        ("eight", Digit::D8),
        ("nine", Digit::D9),
    ];

    impl ClosedSet for Digit {
        fn members() -> &'static [(&'static str, Self)] {
            &DIGIT_MEMBERS
        }

        fn index_of(self) -> usize {
            match self {
                Self::D0 => 0,
                Self::D1 => 1,
                Self::D2 => 2,
                Self::D3 => 3,
                Self::D4 => 4,
                Self::D5 => 5,
                Self::D6 => 6,
                Self::D7 => 7,
                Self::D8 => 8,
                Self::D9 => 9,
            }
        }

        fn as_str(self) -> &'static str {
            match self {
                Self::D0 => "zero",
                Self::D1 => "one",
                Self::D2 => "two",
                Self::D3 => "three",
                Self::D4 => "four",
                Self::D5 => "five",
                Self::D6 => "six",
                Self::D7 => "seven",
                Self::D8 => "eight",
                Self::D9 => "nine",
            }
        }
    }

    /// Writer that fails on the `fail_at`-th `write_str` call (0-based) so
    /// every `?` error branch in `fmt_closed_set_error` is exercised.
    struct FailingAfter {
        remaining: usize,
    }

    impl fmt::Write for FailingAfter {
        fn write_str(&mut self, _s: &str) -> fmt::Result {
            if self.remaining == 0 {
                return Err(fmt::Error);
            }
            self.remaining = self.remaining.wrapping_sub(1);
            Ok(())
        }
    }

    #[test]
    fn layout_traits_and_basic_error_surface() {
        assert_stable::<ClosedSetError<WitnessStatus>>();
        assert_error::<ClosedSetError<WitnessStatus>>();
        assert_eq!(verify_table::<Digit>(), Ok(()));

        // Zero redundant slice pointer: transparent wrapper over String.
        assert_eq!(
            size_of::<ClosedSetError<WitnessStatus>>(),
            size_of::<String>()
        );
        assert_eq!(
            align_of::<ClosedSetError<WitnessStatus>>(),
            align_of::<String>()
        );

        let err = ClosedSetError::<WitnessStatus>::new("actve");
        assert_eq!(err.value(), "actve");
        assert_eq!(err.bounded_value().as_inner(), "actve");
        assert_eq!(err.expected(), WitnessStatus::members());

        let cloned = err.clone();
        assert_eq!(cloned, err);
        assert_eq!(err.verified_clone(), err);
        assert!(cloned.verified_eq(&err));
        assert_eq!(cloned.verified_cmp(&err), Ordering::Equal);

        let other = ClosedSetError::<WitnessStatus>::new("zzz");
        assert_ne!(err, other);
        assert_eq!(err.verified_cmp(&other), Ordering::Less);
        assert_eq!(other.verified_cmp(&err), Ordering::Greater);

        let owned = cloned.into_bounded_value();
        assert_eq!(owned.as_inner(), "actve");

        let debug = format!("{err:?}");
        assert!(debug.contains("ClosedSetError"));
        assert!(debug.contains("actve"));
        assert!(debug.contains("Active"));

        let (wa, wb) = witness_error_truncation_and_eq("alpha", "beta");
        assert_eq!(wa.value(), "alpha");
        assert_eq!(wb.value(), "beta");
    }

    #[test]
    fn utf8_multibyte_char_truncation_boundaries_63_64_65() {
        // 1-byte ASCII, 2-byte 'é', 3-byte '€', 4-byte '🦀' at boundaries 0, 63, 64, 65.
        assert_eq!(truncate_char_prefix("").as_inner(), "");

        for ch in ['a', 'é', '€', '🦀'] {
            let s63: String = core::iter::repeat_n(ch, 63).collect();
            let s64: String = core::iter::repeat_n(ch, 64).collect();
            let s65: String = core::iter::repeat_n(ch, 65).collect();
            let s80: String = core::iter::repeat_n(ch, 80).collect();

            let r63 = truncate_char_prefix(&s63);
            assert_eq!(r63.as_inner(), &s63);
            assert_eq!(r63.as_inner().chars().count(), 63);

            let r64 = truncate_char_prefix(&s64);
            assert_eq!(r64.as_inner(), &s64);
            assert_eq!(r64.as_inner().chars().count(), CLOSED_SET_ERROR_MAX_CHARS);

            let r65 = truncate_char_prefix(&s65);
            assert_eq!(r65.as_inner(), &s64);
            assert_eq!(r65.as_inner().chars().count(), CLOSED_SET_ERROR_MAX_CHARS);

            let err = ClosedSetError::<WitnessStatus>::new(&s80);
            assert_eq!(err.value(), &s64);
            assert_eq!(err.value().chars().count(), CLOSED_SET_ERROR_MAX_CHARS);
        }

        // Mixed-width string where byte 64 falls strictly INSIDE a 4-byte emoji.
        let mut mixed = String::new();
        for _ in 0..63 {
            mixed.push('x');
        }
        mixed.push('🦀');
        mixed.push('é');
        assert_eq!(mixed.chars().count(), 65);
        assert_eq!(mixed.len(), 63 + 4 + 2);

        let truncated = ClosedSetError::<WitnessStatus>::new(&mixed);
        assert_eq!(truncated.value().chars().count(), 64);
        assert_eq!(truncated.value().len(), 63 + 4);
        assert!(truncated.value().ends_with('🦀'));
    }

    #[test]
    fn parse_closed_set_roundtrips_and_rejects_case_and_unknown() {
        for &(_, variant) in WitnessStatus::members() {
            assert_eq!(witness_parse_as_str_roundtrip(variant), Ok(variant));
            assert_eq!(
                parse_closed_set::<WitnessStatus>(variant.as_str()),
                Ok(variant)
            );
        }

        let err = parse_closed_set::<WitnessStatus>("ACTIVE")
            .expect_err("case-sensitive matching must reject ACTIVE");
        assert_eq!(err.value(), "ACTIVE");
        assert_eq!(
            err.to_string(),
            r#"invalid value "ACTIVE": expected one of "active", "pending", "closed""#
        );

        let ctrl = parse_closed_set::<WitnessStatus>("bad\n\"val")
            .expect_err("control chars must be rejected and escaped");
        assert_eq!(
            ctrl.to_string(),
            r#"invalid value "bad\n\"val": expected one of "active", "pending", "closed""#
        );
    }

    #[test]
    fn display_caps_large_sets_and_propagates_writer_errors() {
        assert_eq!(verify_table::<Octet>(), Ok(()));

        // Exact MAX_RENDERED_MEMBERS (8) boundary: lists all 8 with NO overflow suffix.
        let exact_cap = parse_closed_set::<Octet>("o8").expect_err("unknown octet must fail");
        assert_eq!(
            exact_cap.to_string(),
            r#"invalid value "o8": expected one of "o0", "o1", "o2", "o3", "o4", "o5", "o6", "o7""#
        );

        let err = parse_closed_set::<Digit>("ten").expect_err("unknown digit must fail");
        assert_eq!(
            err.to_string(),
            r#"invalid value "ten": expected one of "zero", "one", "two", "three", "four", "five", "six", "seven", … (10 total)"#
        );
        let mut fail_debug = FailingAfter { remaining: 0 };
        assert_eq!(write!(fail_debug, "{err:?}"), Err(fmt::Error));

        // Exercise every single `?` failure point in `fmt_closed_set_error`
        // (prefix write, first item, comma separator, subsequent items, and
        // overflow suffix).
        let mut successes = 0_usize;
        for fail_at in 0..64 {
            let mut writer = FailingAfter { remaining: fail_at };
            if write!(writer, "{err}").is_ok() {
                successes += 1;
                break;
            }
        }
        assert_eq!(
            successes, 1,
            "formatting must eventually succeed once budget suffices"
        );
    }
}
