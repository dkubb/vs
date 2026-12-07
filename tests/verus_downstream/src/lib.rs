//! Standalone downstream consumer verification fixture for `vs-core`
//! (`SPIKE-01`, `ARC-TC-01`, `ARC-L3-01`).
//!
//! Exercises:
//! 1. Declarative TT-matching splitting nested `>>` and `>>>` generic closes
//!    (`And<Trim<NonEmpty>, EachChar<CharEither<AsciiLower, AsciiDigit>>>` and
//!    `And<Trim<NonEmpty>, EachChar<AsciiLower>>`) into flat Verus specs proved
//!    equivalent to `SpecRule<String>` and exposing derived ASCII
//!    `byte_len == char_len`.
//! 2. Consumer `DomainType` (`Model + StableModel + VerifiedClone`),
//!    `record!`-style `Check`/`Filter` over `DomainType`, `Vec<DomainType>`,
//!    and `Opaque<CopyThirdParty>` with `Clone` + `VerifiedClone`.

#![no_std]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use core::marker::PhantomData;
use vs_core::{
    Check, Filter, Model, Opaque, PureFilter, Refined, Rule, SpecRule, StableModel, VerifiedClone,
};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::char::is_white_space;
use vstd::string::StrSliceExecFns;

// ─── Local Prototype Stub Rules (pure Verus, zero TCB) ──────────────────────

#[cfg_attr(verus_only, allow(missing_docs))]
mod stub_error_scope {
    use vs_core::{Model, StableModel};
    use vstd::prelude::*;

    verus! {
        /// Structured error produced by the local prototype string rules.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum StubError {
            /// Input was empty after canonicalisation.
            Empty,
            /// Character at `index` failed the character predicate.
            BadChar {
                /// Zero-based character index of the first failing character.
                index: usize,
            },
        }

        impl Model for StubError {
            type M = Self;

            open spec fn model(&self) -> Self {
                *self
            }
        }

        impl StableModel for StubError {}
    }
}

pub use stub_error_scope::StubError;

verus! {

/// Predicate over Unicode scalar values (prototype for Layer 1 `CharPredicate`).
pub trait CharPredicate {
    /// Mathematical predicate on `char`.
    spec fn spec_matches(c: char) -> bool;

    /// Executable check agreeing with [`Self::spec_matches`].
    fn test(c: char) -> (ok: bool)
        ensures
            ok == Self::spec_matches(c),
    ;
}

/// Lowercase ASCII letters `'a'..='z'`.
pub struct AsciiLower;

impl CharPredicate for AsciiLower {
    open spec fn spec_matches(c: char) -> bool {
        'a' <= c && c <= 'z'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    fn test(c: char) -> (ok: bool) {
        'a' <= c && c <= 'z'
    }
}

/// ASCII decimal digits `'0'..='9'`.
pub struct AsciiDigit;

impl CharPredicate for AsciiDigit {
    open spec fn spec_matches(c: char) -> bool {
        '0' <= c && c <= '9'
    }

    #[expect(
        clippy::manual_range_contains,
        reason = "Verus verifies scalar range comparisons directly"
    )]
    fn test(c: char) -> (ok: bool) {
        '0' <= c && c <= '9'
    }
}

/// Disjunction of two character predicates (`A` or `B`).
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct CharEither<A, B>(PhantomData<(A, B)>);

impl<A: CharPredicate, B: CharPredicate> CharPredicate for CharEither<A, B> {
    open spec fn spec_matches(c: char) -> bool {
        A::spec_matches(c) || B::spec_matches(c)
    }

    fn test(c: char) -> (ok: bool) {
        A::test(c) || B::test(c)
    }
}

/// Local prototype marker for pure stub rules (downstream crates cannot
/// implement `vs_core::PureFilter`, which is sealed).
pub trait StubPureRule<T: StableModel>: Rule<T> {
    /// Proves identity canonicalisation and `carried == adm`.
    proof fn lemma_stub_pure(x: T::M)
        requires
            Self::rule_wf(),
        ensures
            Self::spec_admits(x) ==> Self::spec_canon(x) == x,
            Self::spec_carried(x) <==> Self::spec_admits(x),
    ;
}

/// Prototype non-empty string rule.
pub struct NonEmpty;

impl SpecRule<String> for NonEmpty {
    type Error = StubError;

    open spec fn rule_wf() -> bool {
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

    open spec fn spec_error(_raw: Seq<char>) -> StubError {
        StubError::Empty
    }

    proof fn lemma_canon_carried(_raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(_val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(_val: Seq<char>) {
    }
}

impl Rule<String> for NonEmpty {
    fn refine(raw: String) -> (res: Result<String, StubError>) {
        if raw.is_empty() {
            Err(StubError::Empty)
        } else {
            Ok(raw)
        }
    }
}

impl StubPureRule<String> for NonEmpty {
    proof fn lemma_stub_pure(_x: Seq<char>) {
    }
}

/// First character index in `s` that fails `P::spec_matches`, if any.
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

/// Prototype per-character predicate rule `EachChar<P>`.
#[verifier::reject_recursive_types(P)]
pub struct EachChar<P>(PhantomData<P>);

impl<P: CharPredicate> SpecRule<String> for EachChar<P> {
    type Error = StubError;

    open spec fn rule_wf() -> bool {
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

    open spec fn spec_error(raw: Seq<char>) -> StubError {
        StubError::BadChar { index: spec_first_bad_char::<P>(raw, 0) as usize }
    }

    proof fn lemma_canon_carried(_raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(_val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(_val: Seq<char>) {
    }
}

impl<P: CharPredicate> Rule<String> for EachChar<P> {
    fn refine(raw: String) -> (res: Result<String, StubError>) {
        let len = raw.as_str().unicode_len();
        let mut idx: usize = 0;
        while idx < len
            invariant
                len as nat == raw@.len(),
                0 <= idx <= len,
                forall|j: int| 0 <= j < idx ==> P::spec_matches(#[trigger] raw@[j]),
                spec_first_bad_char::<P>(raw@, 0) == spec_first_bad_char::<P>(raw@, idx as int),
            decreases len - idx,
        {
            let ch = raw.as_str().get_char(idx);
            if !P::test(ch) {
                proof {
                    assert(!P::spec_matches(raw@[idx as int]));
                    assert(spec_first_bad_char::<P>(raw@, idx as int) == idx as int);
                }
                return Err(StubError::BadChar { index: idx });
            }
            idx += 1;
        }
        Ok(raw)
    }
}

impl<P: CharPredicate> StubPureRule<String> for EachChar<P> {
    proof fn lemma_stub_pure(_x: Seq<char>) {
    }
}

/// True iff `s` has no leading or trailing Unicode whitespace.
pub open spec fn is_trimmed(s: Seq<char>) -> bool {
    s.len() == 0 || (!is_white_space(s[0]) && !is_white_space(s[s.len() - 1]))
}

/// Strip leading Unicode whitespace characters.
pub open spec fn spec_trim_start(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        spec_trim_start(s.drop_first())
    } else {
        s
    }
}

/// Strip trailing Unicode whitespace characters.
pub open spec fn spec_trim_end(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[s.len() - 1]) {
        spec_trim_end(s.drop_last())
    } else {
        s
    }
}

/// Strip leading and trailing Unicode whitespace.
pub open spec fn spec_trim(s: Seq<char>) -> Seq<char> {
    spec_trim_end(spec_trim_start(s))
}

proof fn lemma_trim_start_head(s: Seq<char>)
    ensures
        spec_trim_start(s).len() == 0 || !is_white_space(spec_trim_start(s)[0]),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        lemma_trim_start_head(s.drop_first());
    }
}

proof fn lemma_trim_end_preserves_head_and_trims_tail(s: Seq<char>)
    requires
        s.len() == 0 || !is_white_space(s[0]),
    ensures
        is_trimmed(spec_trim_end(s)),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[s.len() - 1]) {
        assert(s.len() > 1);
        assert(s.drop_last()[0] == s[0]);
        lemma_trim_end_preserves_head_and_trims_tail(s.drop_last());
    }
}

/// Proves `spec_trim(s)` always satisfies [`is_trimmed`].
pub proof fn lemma_trim_is_trimmed(s: Seq<char>)
    ensures
        is_trimmed(spec_trim(s)),
{
    lemma_trim_start_head(s);
    lemma_trim_end_preserves_head_and_trims_tail(spec_trim_start(s));
}

/// Proves `spec_trim` is idempotent on already-trimmed sequences.
pub proof fn lemma_trim_idempotent(s: Seq<char>)
    requires
        is_trimmed(s),
    ensures
        spec_trim(s) == s,
{
}

/// Find first non-whitespace character index in `s`.
fn find_trim_start(s: &str) -> (start: usize)
    ensures
        0 <= start <= s@.len(),
        spec_trim_start(s@) == s@.subrange(start as int, s@.len() as int),
{
    let len = s.unicode_len();
    let mut start: usize = 0;
    proof {
        assert(s@.subrange(0, len as int) =~= s@);
    }
    while start < len && s.get_char(start).is_whitespace()
        invariant
            len as nat == s@.len(),
            0 <= start <= len,
            spec_trim_start(s@) == spec_trim_start(s@.subrange(start as int, len as int)),
        decreases len - start,
    {
        proof {
            let sub = s@.subrange(start as int, len as int);
            assert(sub.len() > 0);
            assert(sub[0] == s@[start as int]);
            assert(sub.drop_first() =~= s@.subrange(start as int + 1, len as int));
        }
        start += 1;
    }
    proof {
        let sub = s@.subrange(start as int, len as int);
        assert(sub.len() == 0 || !is_white_space(sub[0]));
        assert(spec_trim_start(s@) == sub);
    }
    start
}

/// Find exclusive end index after stripping trailing whitespace from `s[start..]`.
fn find_trim_end(s: &str, start: usize) -> (end: usize)
    requires
        0 <= start <= s@.len(),
        spec_trim_start(s@) == s@.subrange(start as int, s@.len() as int),
    ensures
        start <= end <= s@.len(),
        spec_trim(s@) == s@.subrange(start as int, end as int),
{
    let len = s.unicode_len();
    let mut end: usize = len;
    while end > start && s.get_char(end - 1).is_whitespace()
        invariant
            len as nat == s@.len(),
            0 <= start <= end <= len,
            spec_trim_start(s@) == s@.subrange(start as int, len as int),
            spec_trim(s@) == spec_trim_end(s@.subrange(start as int, end as int)),
        decreases end - start,
    {
        proof {
            let sub = s@.subrange(start as int, end as int);
            assert(sub.len() > 0);
            assert(sub[sub.len() - 1] == s@[end as int - 1]);
            assert(sub.drop_last() =~= s@.subrange(start as int, end as int - 1));
        }
        end -= 1;
    }
    proof {
        let sub = s@.subrange(start as int, end as int);
        assert(sub.len() == 0 || !is_white_space(sub[sub.len() - 1]));
        assert(spec_trim(s@) == sub);
    }
    end
}

/// Copy characters `start..end` of `s` into a freshly allocated `String`.
fn copy_char_subrange(s: &str, start: usize, end: usize) -> (out: String)
    requires
        0 <= start <= end <= s@.len(),
    ensures
        out@ == s@.subrange(start as int, end as int),
{
    let mut out = String::new();
    let mut idx: usize = start;
    while idx < end
        invariant
            0 <= start <= idx <= end <= s@.len(),
            out@ =~= s@.subrange(start as int, idx as int),
        decreases end - idx,
    {
        let ch = s.get_char(idx);
        out.push(ch);
        proof {
            assert(out@ =~= s@.subrange(start as int, idx as int + 1));
        }
        idx += 1;
    }
    proof {
        assert(out@ =~= s@.subrange(start as int, end as int));
    }
    out
}

/// Executable whitespace trim proved equal to [`spec_trim`].
fn exec_trim(raw: String) -> (out: String)
    ensures
        out@ == spec_trim(raw@),
{
    let s = raw.as_str();
    let start = find_trim_start(s);
    let end = find_trim_end(s, start);
    copy_char_subrange(s, start, end)
}

/// Prototype trimming canonicaliser `Trim<R>`.
#[verifier::reject_recursive_types(R)]
pub struct Trim<R>(PhantomData<R>);

impl<R: StubPureRule<String>> SpecRule<String> for Trim<R> {
    type Error = R::Error;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        R::spec_admits(spec_trim(raw))
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        spec_trim(raw)
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        is_trimmed(val) && R::spec_carried(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> <R::Error as Model>::M {
        R::spec_error(spec_trim(raw))
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
        lemma_trim_is_trimmed(raw);
        R::lemma_stub_pure(spec_trim(raw));
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
        lemma_trim_idempotent(val);
        R::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
        lemma_trim_idempotent(val);
    }
}

impl<R: StubPureRule<String>> Rule<String> for Trim<R> {
    fn refine(raw: String) -> (res: Result<String, R::Error>) {
        let trimmed = exec_trim(raw);
        proof {
            lemma_trim_is_trimmed(raw@);
            R::lemma_stub_pure(trimmed@);
        }
        R::refine(trimmed)
    }
}

/// Prototype sequential conjunction `And<A, B>` where `B` is a pure stub rule.
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct And<A, B>(PhantomData<(A, B)>);

impl<T: StableModel, A: Rule<T>, B: StubPureRule<T, Error = A::Error>> SpecRule<T> for And<A, B> {
    type Error = A::Error;

    open spec fn rule_wf() -> bool {
        A::rule_wf() && B::rule_wf()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        A::spec_admits(raw) && B::spec_admits(A::spec_canon(raw))
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        A::spec_canon(raw)
    }

    open spec fn spec_carried(val: T::M) -> bool {
        A::spec_carried(val) && B::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> <A::Error as Model>::M {
        if !A::spec_admits(raw) {
            A::spec_error(raw)
        } else {
            B::spec_error(A::spec_canon(raw))
        }
    }

    proof fn lemma_canon_carried(raw: T::M) {
        A::lemma_canon_carried(raw);
        B::lemma_stub_pure(A::spec_canon(raw));
    }

    proof fn lemma_carried_admits(val: T::M) {
        A::lemma_carried_admits(val);
        A::lemma_carried_idempotent(val);
        B::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        A::lemma_carried_idempotent(val);
    }
}

impl<T: StableModel, A: Rule<T>, B: StubPureRule<T, Error = A::Error>> Rule<T> for And<A, B> {
    fn refine(raw: T) -> (res: Result<T, A::Error>) {
        match A::refine(raw) {
            Err(err) => Err(err),
            Ok(mid) => {
                proof {
                    B::lemma_stub_pure(mid.model());
                }
                B::refine(mid)
            },
        }
    }
}

} // verus!

// ─── Declarative TT-Matcher Prototype (splits nested `>>` / `>>>` closes) ───

/// Prototype declarative `refinement!` macro demonstrating nested `>>` / `>>>`
/// token splitting, flat Verus spec generation, equivalence proofs against
/// `<Rule as SpecRule<String>>`, and derived ASCII `byte_len == char_len`.
macro_rules! proto_refinement {
    // Public entry point.
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident (String) : $($rest:tt)+
    ) => {
        proto_refinement!(@norm
            [$(#[$meta])*] [$vis] [$name] [] [] [$($rest)+]
        );
    };

    // Phase 1: Normalize token stream by splitting every `>>` right-shift token
    // into two separate `>` tokens, while retaining raw Rust type tokens.
    (@norm
        $metas:tt $vis:tt $name:tt [$($raw:tt)*] [$($norm:tt)*] [;]
    ) => {
        proto_refinement!(@parse_rule
            $metas $vis $name [$($raw)*] [$($norm)*] [(done)]
        );
    };
    (@norm
        $metas:tt $vis:tt $name:tt [$($raw:tt)*] [$($norm:tt)*] [>> $($rest:tt)*]
    ) => {
        proto_refinement!(@norm
            $metas $vis $name [$($raw)* >>] [$($norm)* > >] [$($rest)*]
        );
    };
    (@norm
        $metas:tt $vis:tt $name:tt [$($raw:tt)*] [$($norm:tt)*] [$head:tt $($rest:tt)*]
    ) => {
        proto_refinement!(@norm
            $metas $vis $name [$($raw)* $head] [$($norm)* $head] [$($rest)*]
        );
    };

    // Phase 2: CPS recursive-descent parser over normalized rule tokens.
    (@parse_rule
        $metas:tt $vis:tt $name:tt $raw:tt [NonEmpty $($rest:tt)*] $stack:tt
    ) => {
        proto_refinement!(@cont_rule
            $metas $vis $name $raw (non_empty) [$($rest)*] $stack
        );
    };
    (@parse_rule
        $metas:tt $vis:tt $name:tt $raw:tt [Trim < $($rest:tt)*] [$($stack:tt)*]
    ) => {
        proto_refinement!(@parse_rule
            $metas $vis $name $raw [$($rest)*] [(trim) $($stack)*]
        );
    };
    (@parse_rule
        $metas:tt $vis:tt $name:tt $raw:tt [EachChar < $($rest:tt)*] [$($stack:tt)*]
    ) => {
        proto_refinement!(@parse_pred
            $metas $vis $name $raw [$($rest)*] [(each_char) $($stack)*]
        );
    };
    (@parse_rule
        $metas:tt $vis:tt $name:tt $raw:tt [And < $($rest:tt)*] [$($stack:tt)*]
    ) => {
        proto_refinement!(@parse_rule
            $metas $vis $name $raw [$($rest)*] [(and_lhs) $($stack)*]
        );
    };

    // Rule continuations.
    (@cont_rule
        $metas:tt $vis:tt $name:tt $raw:tt $ast:tt [> $($rest:tt)*] [(trim) $($stack:tt)*]
    ) => {
        proto_refinement!(@cont_rule
            $metas $vis $name $raw (trim $ast) [$($rest)*] [$($stack)*]
        );
    };
    (@cont_rule
        $metas:tt $vis:tt $name:tt $raw:tt $lhs:tt [, $($rest:tt)*] [(and_lhs) $($stack:tt)*]
    ) => {
        proto_refinement!(@parse_rule
            $metas $vis $name $raw [$($rest)*] [(and_rhs $lhs) $($stack)*]
        );
    };
    (@cont_rule
        $metas:tt $vis:tt $name:tt $raw:tt $rhs:tt [> $($rest:tt)*] [(and_rhs $lhs:tt) $($stack:tt)*]
    ) => {
        proto_refinement!(@cont_rule
            $metas $vis $name $raw (and $lhs $rhs) [$($rest)*] [$($stack)*]
        );
    };
    (@cont_rule
        $metas:tt $vis:tt $name:tt $raw:tt $ast:tt [] [(done)]
    ) => {
        proto_refinement!(@eval_canon
            $ast (raw) [(after_canon $metas $vis $name $raw $ast raw val)]
        );
    };

    // Character predicate parser.
    (@parse_pred
        $metas:tt $vis:tt $name:tt $raw:tt [AsciiLower $($rest:tt)*] $stack:tt
    ) => {
        proto_refinement!(@cont_pred
            $metas $vis $name $raw (ascii_lower) [$($rest)*] $stack
        );
    };
    (@parse_pred
        $metas:tt $vis:tt $name:tt $raw:tt [AsciiDigit $($rest:tt)*] $stack:tt
    ) => {
        proto_refinement!(@cont_pred
            $metas $vis $name $raw (ascii_digit) [$($rest)*] $stack
        );
    };
    (@parse_pred
        $metas:tt $vis:tt $name:tt $raw:tt [CharEither < $($rest:tt)*] [$($stack:tt)*]
    ) => {
        proto_refinement!(@parse_pred
            $metas $vis $name $raw [$($rest)*] [(either_lhs) $($stack)*]
        );
    };

    // Character predicate continuations.
    (@cont_pred
        $metas:tt $vis:tt $name:tt $raw:tt $lhs:tt [, $($rest:tt)*] [(either_lhs) $($stack:tt)*]
    ) => {
        proto_refinement!(@parse_pred
            $metas $vis $name $raw [$($rest)*] [(either_rhs $lhs) $($stack)*]
        );
    };
    (@cont_pred
        $metas:tt $vis:tt $name:tt $raw:tt $rhs:tt [> $($rest:tt)*] [(either_rhs $lhs:tt) $($stack:tt)*]
    ) => {
        proto_refinement!(@cont_pred
            $metas $vis $name $raw (char_either $lhs $rhs) [$($rest)*] [$($stack)*]
        );
    };
    (@cont_pred
        $metas:tt $vis:tt $name:tt $raw:tt $pred:tt [> $($rest:tt)*] [(each_char) $($stack:tt)*]
    ) => {
        proto_refinement!(@cont_rule
            $metas $vis $name $raw (each_char $pred) [$($rest)*] [$($stack)*]
        );
    };

    // Phase 3a: Evaluate flat `spec_canon(raw)` token tree via CPS.
    (@eval_canon (non_empty) $val:tt $cont:tt) => {
        proto_refinement!(@apply_expr $val $cont);
    };
    (@eval_canon (each_char $pred:tt) $val:tt $cont:tt) => {
        proto_refinement!(@apply_expr $val $cont);
    };
    (@eval_canon (trim $inner:tt) ($($val:tt)*) $cont:tt) => {
        proto_refinement!(@eval_canon $inner (spec_trim($($val)*)) $cont);
    };
    (@eval_canon (and $lhs:tt $rhs:tt) $val:tt [$($cont:tt)*]) => {
        proto_refinement!(@eval_canon $lhs $val [(canon_then $rhs) $($cont)*]);
    };

    // Phase 3b: Evaluate flat character predicate over identifier `c`.
    (@eval_pred (ascii_lower) $ch:ident $cont:tt) => {
        proto_refinement!(@apply_expr ('a' <= $ch && $ch <= 'z') $cont);
    };
    (@eval_pred (ascii_digit) $ch:ident $cont:tt) => {
        proto_refinement!(@apply_expr ('0' <= $ch && $ch <= '9') $cont);
    };
    (@eval_pred (char_either $lhs:tt $rhs:tt) $ch:ident [$($cont:tt)*]) => {
        proto_refinement!(@eval_pred $lhs $ch [(pred_or_lhs $rhs $ch) $($cont)*]);
    };

    // Phase 3c: Evaluate flat `spec_admits(raw)` token tree via CPS.
    (@eval_admits (non_empty) ($($val:tt)*) $cont:tt) => {
        proto_refinement!(@apply_expr (($($val)*).len() > 0) $cont);
    };
    (@eval_admits (trim $inner:tt) ($($val:tt)*) $cont:tt) => {
        proto_refinement!(@eval_admits $inner (spec_trim($($val)*)) $cont);
    };
    (@eval_admits (each_char $pred:tt) $val:tt [$($cont:tt)*]) => {
        proto_refinement!(@eval_pred $pred c [(wrap_forall $val c) $($cont)*]);
    };
    (@eval_admits (and $lhs:tt $rhs:tt) $val:tt [$($cont:tt)*]) => {
        proto_refinement!(@eval_admits $lhs $val [(admits_and_lhs $lhs $rhs $val) $($cont)*]);
    };

    // Phase 3d: Evaluate flat `spec_carried(val)` token tree via CPS.
    (@eval_carried (non_empty) ($($val:tt)*) $cont:tt) => {
        proto_refinement!(@apply_expr (($($val)*).len() > 0) $cont);
    };
    (@eval_carried (trim $inner:tt) ($($val:tt)*) [$($cont:tt)*]) => {
        proto_refinement!(@eval_carried $inner ($($val)*) [(wrap_trimmed ($($val)*)) $($cont)*]);
    };
    (@eval_carried (each_char $pred:tt) $val:tt [$($cont:tt)*]) => {
        proto_refinement!(@eval_pred $pred c [(wrap_forall $val c) $($cont)*]);
    };
    (@eval_carried (and $lhs:tt $rhs:tt) $val:tt [$($cont:tt)*]) => {
        proto_refinement!(@eval_carried $lhs $val [(carried_and_lhs $rhs $val) $($cont)*]);
    };

    // Expression continuations shared across Phases 3a–3d.
    (@apply_expr $expr:tt [(canon_then $rhs:tt) $($cont:tt)*]) => {
        proto_refinement!(@eval_canon $rhs $expr [$($cont)*]);
    };
    (@apply_expr $lhs_expr:tt [(pred_or_lhs $rhs:tt $ch:ident) $($cont:tt)*]) => {
        proto_refinement!(@eval_pred $rhs $ch [(pred_or_rhs $lhs_expr) $($cont)*]);
    };
    (@apply_expr ($($rhs_expr:tt)*) [(pred_or_rhs ($($lhs_expr:tt)*)) $($cont:tt)*]) => {
        proto_refinement!(@apply_expr (($($lhs_expr)*) || ($($rhs_expr)*)) [$($cont)*]);
    };
    (@apply_expr ($($pred_expr:tt)*) [(wrap_forall ($($val:tt)*) $ch:ident) $($cont:tt)*]) => {
        proto_refinement!(@apply_expr
            (forall|i: int| 0 <= i < ($($val)*).len() ==> ({
                let $ch = #[trigger] ($($val)*)[i];
                $($pred_expr)*
            }))
            [$($cont)*]
        );
    };
    (@apply_expr $lhs_expr:tt [(admits_and_lhs $lhs:tt $rhs:tt $val:tt) $($cont:tt)*]) => {
        proto_refinement!(@eval_canon $lhs $val [(admits_and_canon $lhs_expr $rhs) $($cont)*]);
    };
    (@apply_expr $mid_val:tt [(admits_and_canon $lhs_expr:tt $rhs:tt) $($cont:tt)*]) => {
        proto_refinement!(@eval_admits $rhs $mid_val [(join_and $lhs_expr) $($cont)*]);
    };
    (@apply_expr ($($inner_expr:tt)*) [(wrap_trimmed ($($val:tt)*)) $($cont:tt)*]) => {
        proto_refinement!(@apply_expr (is_trimmed($($val)*) && ($($inner_expr)*)) [$($cont)*]);
    };
    (@apply_expr $lhs_expr:tt [(carried_and_lhs $rhs:tt $val:tt) $($cont:tt)*]) => {
        proto_refinement!(@eval_carried $rhs $val [(join_and $lhs_expr) $($cont)*]);
    };
    (@apply_expr ($($rhs_expr:tt)*) [(join_and ($($lhs_expr:tt)*)) $($cont:tt)*]) => {
        proto_refinement!(@apply_expr (($($lhs_expr)*) && ($($rhs_expr)*)) [$($cont)*]);
    };

    // Pipeline stage transitions (threading binder idents to preserve macro hygiene).
    (@apply_expr $canon_expr:tt [(after_canon $metas:tt $vis:tt $name:tt $raw:tt $ast:tt $raw_id:ident $val_id:ident)]) => {
        proto_refinement!(@eval_admits
            $ast ($raw_id) [(after_admits $metas $vis $name $raw $ast $raw_id $val_id $canon_expr)]
        );
    };
    (@apply_expr $admits_expr:tt [(after_admits $metas:tt $vis:tt $name:tt $raw:tt $ast:tt $raw_id:ident $val_id:ident $canon_expr:tt)]) => {
        proto_refinement!(@eval_carried
            $ast ($val_id) [(after_carried $metas $vis $name $raw $ast $raw_id $val_id $canon_expr $admits_expr)]
        );
    };
    (@apply_expr $carried_expr:tt [(after_carried $metas:tt $vis:tt $name:tt $raw:tt $ast:tt $raw_id:ident $val_id:ident $canon_expr:tt $admits_expr:tt)]) => {
        proto_refinement!(@is_ascii_rule
            $ast [(after_ascii $metas $vis $name $raw $raw_id $val_id $canon_expr $admits_expr $carried_expr)]
        );
    };

    // Phase 4: Static ASCII predicate analysis on the parsed AST.
    (@is_ascii_rule (non_empty) $cont:tt) => {
        proto_refinement!(@apply_bool false $cont);
    };
    (@is_ascii_rule (trim $inner:tt) $cont:tt) => {
        proto_refinement!(@is_ascii_rule $inner $cont);
    };
    (@is_ascii_rule (each_char $pred:tt) $cont:tt) => {
        proto_refinement!(@is_ascii_pred $pred $cont);
    };
    (@is_ascii_rule (and $lhs:tt $rhs:tt) [$($cont:tt)*]) => {
        proto_refinement!(@is_ascii_rule $lhs [(bool_or $rhs) $($cont)*]);
    };

    (@is_ascii_pred (ascii_lower) $cont:tt) => {
        proto_refinement!(@apply_bool true $cont);
    };
    (@is_ascii_pred (ascii_digit) $cont:tt) => {
        proto_refinement!(@apply_bool true $cont);
    };
    (@is_ascii_pred (char_either $lhs:tt $rhs:tt) [$($cont:tt)*]) => {
        proto_refinement!(@is_ascii_pred $lhs [(pred_bool_and $rhs) $($cont)*]);
    };

    (@apply_bool true [(bool_or $_rhs:tt) $($cont:tt)*]) => {
        proto_refinement!(@apply_bool true [$($cont)*]);
    };
    (@apply_bool false [(bool_or $rhs:tt) $($cont:tt)*]) => {
        proto_refinement!(@is_ascii_rule $rhs [$($cont)*]);
    };
    (@apply_bool true [(pred_bool_and $rhs:tt) $($cont:tt)*]) => {
        proto_refinement!(@is_ascii_pred $rhs [$($cont)*]);
    };
    (@apply_bool false [(pred_bool_and $_rhs:tt) $($cont:tt)*]) => {
        proto_refinement!(@apply_bool false [$($cont)*]);
    };

    (@apply_bool $is_ascii:ident [(after_ascii $metas:tt $vis:tt $name:tt $raw:tt $raw_id:ident $val_id:ident $canon_expr:tt $admits_expr:tt $carried_expr:tt)]) => {
        proto_refinement!(@emit_final
            $metas $vis $name $raw $raw_id $val_id $canon_expr $admits_expr $carried_expr $is_ascii
        );
    };

    // Phase 5: Emit complete Verus-verified consumer domain type.
    (@emit_final
        [$(#[$meta:meta])*]
        [$vis:vis]
        [$name:ident]
        [$($rule:tt)+]
        $raw_id:ident
        $val_id:ident
        ($($canon_expr:tt)+)
        ($($admits_expr:tt)+)
        ($($carried_expr:tt)+)
        $is_ascii:ident
    ) => {
        verus! {
            $(#[$meta])*
            #[derive(Debug, PartialEq, Eq)]
            $vis struct $name(Refined<String, $($rule)+>);

            impl Model for $name {
                type M = Seq<char>;

                closed spec fn model(&self) -> Seq<char> {
                    self.0.model()
                }
            }

            impl StableModel for $name {}

            impl VerifiedClone for $name {
                fn verified_clone(&self) -> (out: Self) {
                    Self(self.0.verified_clone())
                }
            }

            impl Clone for $name {
                fn clone(&self) -> Self {
                    self.verified_clone()
                }
            }

            impl AsRef<String> for $name {
                fn as_ref(&self) -> &String {
                    self.as_inner()
                }
            }

            #[cfg(verus_only)]
            impl vstd::std_specs::convert::TryFromSpecImpl<String> for $name {
                open spec fn obeys_try_from_spec() -> bool {
                    false
                }

                open spec fn try_from_spec(_raw: String) -> Result<Self, Self::Error> {
                    arbitrary()
                }
            }

            impl TryFrom<String> for $name {
                type Error = <$($rule)+ as SpecRule<String>>::Error;

                fn try_from(raw: String) -> Result<Self, Self::Error> {
                    Self::try_new(raw)
                }
            }

            impl $name {
                /// Flat unfolded admission predicate emitted by the TT-matcher.
                pub open spec fn spec_admits($raw_id: Seq<char>) -> bool {
                    $($admits_expr)+
                }

                /// Flat unfolded canonicalisation emitted by the TT-matcher.
                pub open spec fn spec_canon($raw_id: Seq<char>) -> Seq<char> {
                    $($canon_expr)+
                }

                /// Flat unfolded carried-set predicate emitted by the TT-matcher.
                pub open spec fn spec_carried($val_id: Seq<char>) -> bool {
                    $($carried_expr)+
                }

                /// Proves the flat `spec_admits` equals `<Rule as SpecRule<String>>::spec_admits`.
                pub proof fn lemma_flat_admits_equiv(raw: Seq<char>)
                    ensures
                        Self::spec_admits(raw) <==> <$($rule)+ as SpecRule<String>>::spec_admits(raw),
                {
                }

                /// Proves the flat `spec_canon` equals `<Rule as SpecRule<String>>::spec_canon`.
                pub proof fn lemma_flat_canon_equiv(raw: Seq<char>)
                    ensures
                        Self::spec_canon(raw) == <$($rule)+ as SpecRule<String>>::spec_canon(raw),
                {
                }

                /// Proves the flat `spec_carried` equals `<Rule as SpecRule<String>>::spec_carried`.
                pub proof fn lemma_flat_carried_equiv(val: Seq<char>)
                    ensures
                        Self::spec_carried(val) <==> <$($rule)+ as SpecRule<String>>::spec_carried(val),
                {
                }

                /// Wrap an already verified `Refined<String, Rule>`.
                #[must_use]
                $vis fn from_refined(refined: Refined<String, $($rule)+>) -> (out: Self)
                    ensures
                        out.model() == refined.model(),
                {
                    Self(refined)
                }

                /// Validate and canonicalise `raw` with flat postconditions.
                ///
                /// # Errors
                ///
                /// Returns the rule's structured error when `raw` is rejected.
                $vis fn try_new(raw: String) -> (res: Result<Self, <$($rule)+ as SpecRule<String>>::Error>)
                    ensures
                        res.is_ok() <==> Self::spec_admits(raw@),
                        match res {
                            Ok(v) => v.model() == Self::spec_canon(raw@) && Self::spec_carried(v.model()),
                            Err(e) => e.model() == <$($rule)+ as SpecRule<String>>::spec_error(raw@),
                        },
                {
                    proof {
                        Self::lemma_flat_admits_equiv(raw@);
                        Self::lemma_flat_canon_equiv(raw@);
                    }
                    match Refined::<String, $($rule)+>::try_new(raw) {
                        Ok(refined) => {
                            proof {
                                Self::lemma_flat_carried_equiv(refined.model());
                            }
                            Ok(Self(refined))
                        },
                        Err(err) => Err(err),
                    }
                }

                /// Borrow the canonicalised `String` with flat carried postcondition.
                #[must_use]
                $vis fn as_inner(&self) -> (ret: &String)
                    ensures
                        ret@ == self.model(),
                        Self::spec_carried(ret@),
                {
                    let inner = self.0.as_inner();
                    proof {
                        Self::lemma_flat_carried_equiv(inner@);
                    }
                    inner
                }

                /// Consume `self` and return the inner `String` with flat carried postcondition.
                #[must_use]
                $vis fn into_inner(self) -> (ret: String)
                    ensures
                        ret@ == self.model(),
                        Self::spec_carried(ret@),
                {
                    let inner = self.0.into_inner();
                    proof {
                        Self::lemma_flat_carried_equiv(inner@);
                    }
                    inner
                }
            }
        }

        proto_refinement!(@emit_ascii_derived $vis $name $is_ascii);
    };

    // Derived ASCII `byte_len == char_len` broadcast lemma & exec accessor.
    (@emit_ascii_derived $vis:vis $name:ident true) => {
        verus! {
            impl $name {
                /// Derived ASCII broadcast lemma proving UTF-8 byte length equals character length.
                pub broadcast proof fn lemma_carried_ascii_byte_eq_char(val: Seq<char>)
                    requires
                        #[trigger] Self::spec_carried(val),
                    ensures
                        vstd::utf8::is_ascii_chars(val),
                        vstd::utf8::encode_utf8(val).len() == val.len(),
                {
                    assert(vstd::utf8::is_ascii_chars(val));
                    vstd::utf8::is_ascii_chars_encode_utf8(val);
                }

                /// Returns UTF-8 byte length (`s.as_bytes().len()` == `s.len()`),
                /// proved equal to character length.
                #[must_use]
                $vis fn byte_len(&self) -> (len: usize)
                    ensures
                        len as nat == self.model().len(),
                {
                    let s = self.as_inner().as_str();
                    let bytes = s.as_bytes();
                    proof {
                        Self::lemma_carried_ascii_byte_eq_char(s@);
                        assert(bytes@ == vstd::string::StringSliceAdditionalSpecFns::spec_bytes(s));
                        assert(bytes@.len() == s@.len());
                    }
                    bytes.len()
                }
            }
        }
    };
    (@emit_ascii_derived $vis:vis $name:ident false) => {};
}

// ─── Macro-Generated Consumer Domain Types ───────────────────────────────────

proto_refinement! {
    /// Trimmed non-empty lowercase ASCII alphanumeric identifier (`>>>` close).
    pub struct DomainType(String): And<Trim<NonEmpty>, EachChar<CharEither<AsciiLower, AsciiDigit>>>;
}

proto_refinement! {
    /// Trimmed non-empty lowercase ASCII word (`>>` close).
    pub struct LowerWord(String): And<Trim<NonEmpty>, EachChar<AsciiLower>>;
}

proto_refinement! {
    /// Trimmed non-empty arbitrary Unicode text (non-ASCII branch of TT-matcher).
    pub struct TrimmedText(String): Trim<NonEmpty>;
}

// ─── Foreign `Copy` Type + `record!`-Style `Check`/`Filter` Composition ──────

verus! {

/// Simulated third-party `Copy` type (such as `uuid::Uuid`) with no `Model`,
/// `StableModel`, or `VerifiedClone` implementation of its own, refined via
/// `vs_core::Opaque<CopyThirdParty>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CopyThirdParty {
    /// High 64 bits of the opaque identifier.
    pub hi: u64,
    /// Low 64 bits of the opaque identifier.
    pub lo: u64,
}

/// Structured error for [`RecordCheck`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecordError {
    /// The `tags` vector must contain at least one [`DomainType`].
    EmptyTags,
    /// The opaque third-party identifier must not be all-zero.
    NilExternalId,
}

impl Model for RecordError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for RecordError {

}

/// `record!`-style consumer payload combining `DomainType`, `Vec<DomainType>`,
/// and `Opaque<CopyThirdParty>`.
#[derive(Debug, PartialEq, Eq)]
pub struct RecordRaw {
    /// Primary domain slug.
    pub primary: DomainType,
    /// Additional domain tags.
    pub tags: Vec<DomainType>,
    /// Third-party `Copy` identifier wrapped in `Opaque`.
    pub external_id: Opaque<CopyThirdParty>,
}

impl Model for RecordRaw {
    type M = (Seq<char>, Seq<Seq<char>>, CopyThirdParty);

    open spec fn model(&self) -> Self::M {
        (self.primary.model(), self.tags.model(), self.external_id.model())
    }
}

impl StableModel for RecordRaw {

}

impl VerifiedClone for RecordRaw {
    fn verified_clone(&self) -> (out: Self) {
        let primary = self.primary.verified_clone();
        let tags = self.tags.verified_clone();
        let external_id = self.external_id.verified_clone();
        Self { primary, tags, external_id }
    }
}

impl Clone for RecordRaw {
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

/// Consumer `Check` rule verifying non-empty `tags` and non-nil `external_id`.
pub struct RecordCheck;

impl Check<RecordRaw> for RecordCheck {
    type Error = RecordError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: (Seq<char>, Seq<Seq<char>>, CopyThirdParty)) -> bool {
        raw.1.len() > 0 && (raw.2.hi != 0 || raw.2.lo != 0)
    }

    open spec fn spec_error(raw: (Seq<char>, Seq<Seq<char>>, CopyThirdParty)) -> RecordError {
        if raw.1.len() == 0 {
            RecordError::EmptyTags
        } else {
            RecordError::NilExternalId
        }
    }

    fn check(v: &RecordRaw) -> (res: Result<(), RecordError>) {
        if v.tags.is_empty() {
            Err(RecordError::EmptyTags)
        } else if v.external_id.0.hi == 0 && v.external_id.0.lo == 0 {
            Err(RecordError::NilExternalId)
        } else {
            Ok(())
        }
    }
}

/// Compile-time witness that `R` satisfies `vs_core`'s sealed `PureFilter`.
fn assert_pure_filter<T: StableModel, R: PureFilter<T>>() {
}

/// Verified consumer record backed by `Refined<RecordRaw, Filter<RecordCheck>>`.
pub type VerifiedRecord = Refined<RecordRaw, Filter<RecordCheck>>;

/// Downstream witness proving `Filter<RecordCheck>` exposes sealed `PureFilter`
/// laws, and `VerifiedRecord` supports `try_new`, `Clone`, `VerifiedClone`, and
/// preserves both record-level and nested `DomainType` ASCII invariants.
pub fn downstream_round_trip(
    primary: DomainType,
    tags: Vec<DomainType>,
    external_id: Opaque<CopyThirdParty>,
) -> (res: Result<(VerifiedRecord, VerifiedRecord, usize), RecordError>)
    ensures
        res.is_ok() <==> (tags@.len() > 0 && (external_id.0.hi != 0 || external_id.0.lo != 0)),
        match res {
            Ok((rec, cloned, primary_bytes)) => {
                &&& rec.model() == (primary.model(), tags.model(), external_id.model())
                &&& cloned.model() == rec.model()
                &&& primary_bytes as nat == primary.model().len()
                &&& primary_bytes > 0
            },
            Err(_) => true,
        },
{
    assert_pure_filter::<RecordRaw, Filter<RecordCheck>>();
    let raw = RecordRaw { primary, tags, external_id };
    proof {
        <Filter<RecordCheck> as PureFilter<RecordRaw>>::lemma_pure_filter(raw.model());
    }
    let rec = VerifiedRecord::try_new(raw)?;
    let cloned = rec.verified_clone();
    let _std_clone = rec.clone();
    let inner = rec.as_inner();
    let primary_bytes = inner.primary.byte_len();
    let _p_str = inner.primary.as_inner();
    proof {
        assert(DomainType::spec_carried(_p_str@));
        assert(_p_str@.len() > 0);
    }
    Ok((rec, cloned, primary_bytes))
}

/// Consumer `Check` rule directly refining `Opaque<CopyThirdParty>`.
pub struct NonNilExternalIdCheck;

impl Check<Opaque<CopyThirdParty>> for NonNilExternalIdCheck {
    type Error = RecordError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: CopyThirdParty) -> bool {
        raw.hi != 0 || raw.lo != 0
    }

    open spec fn spec_error(_raw: CopyThirdParty) -> RecordError {
        RecordError::NilExternalId
    }

    fn check(v: &Opaque<CopyThirdParty>) -> (res: Result<(), RecordError>) {
        if v.0.hi == 0 && v.0.lo == 0 {
            Err(RecordError::NilExternalId)
        } else {
            Ok(())
        }
    }
}

/// Verified non-nil `Opaque<CopyThirdParty>` with `Clone` + `VerifiedClone`.
pub type VerifiedExternalId = Refined<Opaque<CopyThirdParty>, Filter<NonNilExternalIdCheck>>;

/// Witness proving `Refined<Opaque<CopyThirdParty>, Filter<...>>` implements
/// both `Clone` and `VerifiedClone` in a downstream crate.
pub fn clone_verified_external_id(id: Opaque<CopyThirdParty>) -> (res: Result<
    (VerifiedExternalId, VerifiedExternalId),
    RecordError,
>)
    ensures
        res.is_ok() <==> (id.0.hi != 0 || id.0.lo != 0),
        match res {
            Ok((first, second)) => first.model() == id.model() && second.model() == first.model(),
            Err(e) => e == RecordError::NilExternalId,
        },
{
    let first = VerifiedExternalId::try_new(id)?;
    let second = first.verified_clone();
    #[expect(
        clippy::clone_on_copy,
        reason = "explicitly verifying Clone impl on Copy Refined<Opaque<CopyThirdParty>, _>"
    )]
    let _copied: VerifiedExternalId = first.clone();
    Ok((first, second))
}

/// Witness proving `DomainType::lemma_carried_ascii_byte_eq_char` fires via
/// `broadcast use` to expose `encode_utf8(s).len() == s.len()`.
pub proof fn witness_broadcast_ascii_byte_eq_char(s: Seq<char>)
    requires
        DomainType::spec_carried(s),
    ensures
        vstd::utf8::is_ascii_chars(s),
        vstd::utf8::encode_utf8(s).len() == s.len(),
{
    broadcast use DomainType::lemma_carried_ascii_byte_eq_char;

}

/// Downstream witness proving `LowerWord` (`>>` close) exposes flat specs and
/// derived ASCII `byte_len == char_len`.
pub fn lower_word_byte_len(word: &LowerWord) -> (len: usize)
    ensures
        len as nat == word.model().len(),
        len > 0,
{
    let _s = word.as_inner();
    word.byte_len()
}

} // verus!

// ─── Production Layer 3 `vs::refinement!` Downstream Witnesses (`L3-01`) ────

/// Production `vs::refinement!`, `vs::record!`, and `vs::closed_set!`
/// downstream verification witnesses covering nested `>>>` flat specs, derived
/// ASCII broadcast lemmas, Z3-proved dead `unreachable` error arms, Tier-2
/// opaque aliases, cross-module `weaken`, pure + split `record!`, and
/// `closed_set!` (`parse`, `as_str`, `schema()`, and `TotalMap`).
pub mod l3_production {
    use alloc::string::String;
    use alloc::vec::Vec;
    use vs::And;
    #[cfg(verus_only)]
    use vs::Model;
    #[cfg(verus_only)]
    use vs::algebra::{SpecSchemaValue, spec_closed_set_parse};
    use vs::primitive::{
        AsciiAlphanumeric, AsciiDigit, AsciiLowercase, CharEither, EachChar, LenChars, NonEmpty,
        Positive, StringError,
    };
    use vs::transform::Trim;
    #[cfg(verus_only)]
    use vs::ClosedSet;
    use vs::{ClosedSetError, Schema, TotalMap};
    use vstd::prelude::*;

    vs::refinement! {
        /// Production trimmed lowercase alphanumeric slug (`>>>` close) with
        /// flat Verus specs, ASCII broadcast lemma, and Z3-proved dead arms.
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub ProdSlug: String, And<Trim<NonEmpty>, EachChar<CharEither<AsciiLowercase, AsciiDigit>>>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;
        no_proptest;
        verified(Clone, Eq, Ord);

        /// Flat domain error for [`ProdSlug`].
        #[derive(Clone, Copy)]
        error StringError => pub ProdSlugError {
            /// Input was empty after trimming Unicode whitespace.
            StringError::Empty => Empty: "slug must not be empty",
            /// Character at UTF-8 byte `offset` was neither lowercase ASCII nor digit.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of offending character.
                offset: usize,
            }: "invalid slug character at byte offset {offset}",
            unreachable StringError::CharCountOutOfRange { .. }
                | StringError::ByteLenOutOfRange { .. }
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    vs::refinement! {
        /// Production IATA-style flight code (`3..=8` ASCII alphanumerics) with
        /// Z3-proved dead `unreachable` arms.
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub ProdFlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;

        /// Flat domain error for [`ProdFlightCode`].
        #[derive(Clone, Copy)]
        error StringError => pub ProdFlightCodeError {
            /// Character count outside `3..=8`.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count.
                actual: usize,
            }: "flight code length {actual} not in 3..=8",
            /// Character is not ASCII alphanumeric.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of offending character.
                offset: usize,
            }: "flight code character at byte offset {offset} is not ASCII alphanumeric",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    vs_core::refinement! {
        /// Tier-2 opaque alias (`Positive`) verified in a downstream crate.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub ProdPositive: i32, Positive;
    }

    vs::refinement! {
        /// Portable relative path verified in a downstream crate (`DOG-06`).
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub ProdRelPath: String, vs::RelativePath;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;
        verified(Clone, Eq);
    }

    vs::refinement! {
        /// Normalised relative path (rejecting `.` segments) with `impl AsRef<str>`
        /// and lossless weakening to [`ProdRelPath`] (`DOG-04`, `DOG-06`).
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub ProdNormalPath: String, vs::NormalRelativePath;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;
        verified(Clone, Eq);
        weaken => ProdRelPath;
        weaken into_rel_path => ProdRelPath;
    }

    /// Producer module defining a wide port type.
    pub mod wide_ports {
        use vs_core::primitive::Within;

        vs_core::refinement! {
            /// Any port number in `0..=60000`.
            #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub WidePort: u16, Within<0, 60_000>;
            const try_new;
            verified(Clone, Eq, Ord);
        }
    }

    /// Separate module weakening `ActivePort` into `wide_ports::WidePort`
    /// across module boundaries without accessing `WidePort`'s private field or
    /// naming its rule.
    pub mod active_ports {
        use vs_core::primitive::Within;

        vs_core::refinement! {
            /// Non-zero port (`1..=60000`) weakening across modules to `WidePort`.
            #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub ActivePort: u16, Within<1, 60_000>;
            const try_new;
            verified(Clone, Eq, Ord);
            weaken => super::wide_ports::WidePort;
            weaken into_wide_port => super::wide_ports::WidePort;
        }
    }

    verus! {

/// Proves `ProdSlug::lemma_carried_derived` fires via `broadcast use` in a
/// downstream crate.
pub proof fn witness_prod_slug_ascii_broadcast(s: Seq<char>)
    requires
        ProdSlug::spec_carried(s),
    ensures
        vstd::utf8::is_ascii_chars(s),
        vstd::utf8::encode_utf8(s).len() == s.len(),
{
    broadcast use ProdSlug::lemma_carried_derived;

}

/// Proves `ProdSlug::try_new` rejects whitespace-only strings with exact
/// `ProdSlugError::Empty` in a downstream crate.
pub fn witness_prod_slug_rejects_blank(raw: String) -> (err: ProdSlugError)
    requires
        vs::transform::spec_trim(raw@).len() == 0,
    ensures
        err == ProdSlugError::Empty,
{
    match ProdSlug::try_new(raw) {
        Ok(_) => {
            proof {
                assert(!ProdSlug::spec_admits(raw@));
                assert(false);
            }
            ProdSlugError::Empty
        },
        Err(e) => {
            proof {
                let src = StringError::Empty;
                assert(src.model() == vs_core::primitive::SpecStringError::Empty);
                assert(ProdSlugError::spec_try_map_source(src) == Some(ProdSlugError::Empty));
            }
            e
        },
    }
}

/// Proves cross-module `weaken` preserves the model value and target
/// carried invariant without naming `WidePort`'s rule.
pub fn witness_cross_module_port_weaken(port: active_ports::ActivePort) -> (wide:
    wide_ports::WidePort)
    ensures
        wide.model() == port.model(),
        1 <= wide.model() && wide.model() <= 60_000,
{
    port.into_wide_port()
}

/// Proves Tier-2 opaque alias `ProdPositive` exposes its carried invariant.
pub fn witness_prod_positive(p: ProdPositive) -> (v: i32)
    ensures
        v > 0,
{
    p.into_inner()
}

/// Proves `NormalRelativePath` weakens losslessly to `RelativePath` in a
/// downstream Verus crate (`DOG-06`).
pub fn witness_normal_relative_path_weaken(
    path: vs::Refined<String, vs::NormalRelativePath>,
) -> (rel: vs::Refined<String, vs::RelativePath>)
    ensures
        rel.model() == path.model(),
{
    path.weaken()
}

/// Proves `ProdNormalPath` weakens losslessly to `ProdRelPath` in a
/// downstream Verus crate (`DOG-06`).
pub fn witness_prod_normal_path_weaken(path: ProdNormalPath) -> (rel: ProdRelPath)
    ensures
        rel.model() == path.model(),
{
    path.into_rel_path()
}

/// Recursive specification sum for downstream split-form `vs::record!`.
pub open spec fn spec_batch_sum(xs: Seq<int>) -> int
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        spec_batch_sum(xs.drop_last()) + xs.last()
    }
}

/// Verified exec loop summing up to 512 `u16` weights into a `u64`.
#[expect(
        clippy::ptr_arg,
        reason = "Verus specification calls `weights.model()` on `&Vec<u16>`"
    )]
fn sum_batch_weights(weights: &Vec<u16>) -> (total: u64)
    requires
        weights@.len() <= 512,
    ensures
        total as int == spec_batch_sum(weights.model()),
{
    let mut total: u64 = 0;
    let mut i: usize = 0;
    while i < weights.len()
        invariant
            weights@.len() <= 512,
            0 <= i <= weights@.len(),
            total as int == spec_batch_sum(weights.model().subrange(0, i as int)),
            total as int <= (i as int) * (u16::MAX as int),
        decreases weights@.len() - i,
    {
        let w = weights[i];
        proof {
            let next = weights.model().subrange(0, i as int + 1);
            assert(next.drop_last() =~= weights.model().subrange(0, i as int));
            assert(next.last() == w as int);
        }
        total += w as u64;
        i += 1;
    }
    proof {
        assert(weights.model().subrange(0, weights@.len() as int) =~= weights.model());
    }
    total
}

} // verus!

    vs::record! {
        /// Downstream pure single-source `vs::record!` enforcing `lo <= hi`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct ProdBounds {
            /// Inclusive lower bound.
            lo: u32,
            /// Inclusive upper bound.
            hi: u32,
        }

        rule(lo, hi) {
            if *lo <= *hi {
                Ok(())
            } else {
                Err(ProdBoundsError::Inverted)
            }
        }

        verified(Clone, Eq, Ord)

        /// Error returned by [`ProdBounds::try_new`].
        #[derive(Clone, Copy)]
        error ProdBoundsError {
            /// Lower bound exceeds upper bound.
            Inverted => "lo must be <= hi",
        }
    }

    vs::record! {
        /// Downstream split `exec_rule`/`spec_rule`/`proof_equiv` `vs::record!`
        /// validating a loop-computed sum against a `cap` (with `#[derive(Clone)]`
        /// over non-`Copy` `Vec<u16>`).
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct ProdBatch {
            /// Item weights (at most 512 items).
            weights: Vec<u16>,
            /// Maximum total weight.
            cap: u64,
        }

        exec_rule(weights, cap) {
            if weights.len() > 512 {
                Err(ProdBatchError::TooMany { count: weights.len() })
            } else {
                let total = sum_batch_weights(weights);
                if total > *cap {
                    Err(ProdBatchError::OverCap { total, cap: *cap })
                } else {
                    Ok(())
                }
            }
        }

        spec_rule(weights, cap) {
            if weights.len() > 512 {
                Err(ProdBatchError::TooMany { count: weights.len() as usize })
            } else {
                let total = spec_batch_sum(weights);
                if total > cap {
                    Err(ProdBatchError::OverCap {
                        total: total as u64,
                        cap: cap as u64,
                    })
                } else {
                    Ok(())
                }
            }
        }

        proof_equiv(weights, cap) {
            let _ = (weights, cap);
        }

        verified(Clone, Eq)

        /// Error returned by [`ProdBatch::try_new`].
        #[derive(Clone, Copy)]
        error ProdBatchError {
            /// Too many weights supplied.
            TooMany {
                /// Observed count.
                count: usize,
            } => "batch count {count} exceeds 512",
            /// Sum of weights exceeds `cap`.
            OverCap {
                /// Observed sum.
                total: u64,
                /// Configured cap.
                cap: u64,
            } => "batch total {total} exceeds cap {cap}",
        }
    }

    vs::closed_set! {
        /// Downstream `vs::closed_set!` with equal-length shared-prefix wire
        /// strings (`"state_a"`, `"state_b"`, `"state_c"`).
        pub enum ProdState {
            /// Initial state.
            Alpha = "state_a",
            /// Active state.
            Beta = "state_b",
            /// Terminal state.
            Gamma = "state_c",
        }
    }

    vs::record! {
        /// Downstream `vs::record!` composing a `vs::refinement!` domain type
        /// (`ActivePort`) and a `vs::closed_set!` enum (`ProdState`) with a
        /// cross-field invariant (`Gamma` requires an unprivileged port `>= 1024`).
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub struct ProdEndpoint {
            /// Active port (`1..=60_000`).
            port: active_ports::ActivePort,
            /// Lifecycle state.
            state: ProdState,
        }

        exec_rule(port, state) {
            let p = *port.as_inner();
            if matches!(*state, ProdState::Gamma) && p < 1024 {
                Err(ProdEndpointError::PrivilegedPortInGamma { port: p })
            } else {
                Ok(())
            }
        }

        spec_rule(port, state) {
            if state == ProdState::Gamma && port < 1024 {
                Err(ProdEndpointError::PrivilegedPortInGamma { port: port as u16 })
            } else {
                Ok(())
            }
        }

        proof_equiv(port, state) {
            let _ = (port, state);
        }

        verified(Clone, Eq)

        /// Error returned by [`ProdEndpoint::try_new`].
        #[derive(Clone, Copy)]
        error ProdEndpointError {
            /// Terminal `Gamma` endpoints must use an unprivileged port (`>= 1024`).
            PrivilegedPortInGamma {
                /// Observed port number.
                port: u16,
            } => "gamma endpoint cannot use privileged port {port}",
        }
    }

    verus! {

/// Proves downstream pure `vs::record!` carries exact `lo <= hi` across
/// `try_new`, `as_inner`, and `into_inner`.
pub fn witness_prod_bounds(lo: u32, hi: u32) -> (res: Result<(u32, u32), ProdBoundsError>)
    ensures
        res.is_ok() <==> lo <= hi,
        match res {
            Ok((a, b)) => a == lo && b == hi && a <= b,
            Err(e) => e == ProdBoundsError::Inverted,
        },
{
    let b = ProdBounds::try_new(lo, hi)?;
    let _r = b.as_inner();
    Ok(b.into_inner())
}

/// Proves downstream split `vs::record!` matches `spec_batch_sum` and preserves
/// error precedence.
pub fn witness_prod_batch(weights: Vec<u16>, cap: u64) -> (res: Result<ProdBatch, ProdBatchError>)
    ensures
        weights@.len() > 512 ==> res == Err(
            ProdBatchError::TooMany { count: weights@.len() as usize },
        ),
        (weights@.len() <= 512 && spec_batch_sum(weights.model()) > cap as int) ==> res == Err(
            ProdBatchError::OverCap { total: spec_batch_sum(weights.model()) as u64, cap },
        ),
        (weights@.len() <= 512 && spec_batch_sum(weights.model()) <= cap as int) ==> res.is_ok(),
{
    ProdBatch::try_new(weights, cap)
}

/// Proves downstream `vs::closed_set!` round-trips `as_str` -> `parse`,
/// exposes exact `schema()` denotation, and supports panic-free `TotalMap`.
pub fn witness_prod_state_end_to_end(s: ProdState) -> (out: (
    Result<ProdState, ClosedSetError<ProdState>>,
    Schema,
    u32,
))
    ensures
        out.0 == Ok(s),
        forall|sv: SpecSchemaValue| #[trigger]
            out.1.model().denotes(sv) <==> match sv {
                SpecSchemaValue::Str(chars) => spec_closed_set_parse::<ProdState>(chars) is Some,
                _ => false,
            },
        out.2 == match s {
            ProdState::Alpha => 1u32,
            ProdState::Beta => 2u32,
            ProdState::Gamma => 3u32,
        },
{
    let wire = s.as_str();
    let parsed = ProdState::parse(wire);
    let schema = ProdState::schema();
    let map = TotalMap::<ProdState, u32>::from_fn(
        |st: ProdState| -> (v: u32)
            ensures
                v == match st {
                    ProdState::Alpha => 1u32,
                    ProdState::Beta => 2u32,
                    ProdState::Gamma => 3u32,
                },
            {
                match st {
                    ProdState::Alpha => 1,
                    ProdState::Beta => 2,
                    ProdState::Gamma => 3,
                }
            },
    );
    let code = *map.get(s);
    proof {
        ProdState::lemma_table_wf();
        ProdState::lemma_bijection(s);
        let si = ProdState::spec_index(s);
        assert(ProdState::spec_members()[si].0 == wire@);
        assert(exists|i: int|
            0 <= i < ProdState::spec_members().len() && (#[trigger] ProdState::spec_members()[i]).0
                == wire@);
        match parsed {
            Ok(back) => {
                ProdState::lemma_bijection(back);
                let bi = ProdState::spec_index(back);
                if bi != si {
                    if bi < si {
                        assert(ProdState::spec_members()[bi].0 != ProdState::spec_members()[si].0);
                    } else {
                        assert(ProdState::spec_members()[si].0 != ProdState::spec_members()[bi].0);
                    }
                    assert(false);
                }
                assert(back == s);
            },
            Err(_) => {
                assert(false);
            },
        }
    }
    (parsed, schema, code)
}

/// Proves downstream `vs::record!` composing a `vs::refinement!` domain type
/// (`ActivePort`) and a `vs::closed_set!` enum (`ProdState`) preserves both
/// per-field and cross-field invariants.
pub fn witness_prod_endpoint(port: active_ports::ActivePort, state: ProdState) -> (res: Result<
    ProdEndpoint,
    ProdEndpointError,
>)
    ensures
        res.is_ok() <==> !(state == ProdState::Gamma && port.model() < 1024),
        match res {
            Ok(ep) => ep.model() == (port.model(), state),
            Err(e) => {
                &&& state == ProdState::Gamma
                &&& port.model() < 1024
                &&& e == ProdEndpointError::PrivilegedPortInGamma { port: port.model() as u16 }
            },
        },
{
    ProdEndpoint::try_new(port, state)
}

/// Downstream Verus witness exercising Layer 4 `boundary/float` rules and
/// zero-check `weaken` edges (`InClosedRange -> Finite -> NotNan`).
pub fn witness_prod_float_weaken(raw: f64) -> (res: Result<
    vs::Refined<f64, vs::NotNan>,
    vs::FloatError,
>)
    ensures
        res.is_ok() <==> <vs::InClosedRange<0, 1, 1, 1> as vs::SpecRule<f64>>::spec_admits(
            raw.model(),
        ),
{
    let unit: vs::Refined<f64, vs::InClosedRange<0, 1, 1, 1>> = vs::Refined::try_new(raw)?;
    let fin: vs::Refined<f64, vs::Finite> = unit.weaken();
    Ok(fin.weaken())
}

#[cfg(feature = "downstream_all")]
/// Downstream Verus witness exercising `vs::float_range!` end-to-end.
pub fn witness_prod_float_range_macro(raw: f64) -> (res: Result<
    vs::Refined<f64, vs::float_range!(0.0..=1.0)>,
    vs::FloatError,
>)
    ensures
        res.is_ok() <==> <vs::InClosedRange<0, 1, 1, 1> as vs::SpecRule<f64>>::spec_admits(
            raw.model(),
        ),
{
    vs::Refined::try_new(raw)
}

#[cfg(feature = "downstream_all")]
/// Downstream Verus witness exercising `vs::duration!` end-to-end (`ARC-L3-03`).
pub fn witness_prod_duration_macro(raw: core::time::Duration) -> (res: Result<
    vs::Refined<core::time::Duration, vs::duration!(250ms..=30s)>,
    vs::DurationError,
>)
    ensures
        res.is_ok() <==> (250_000_000 <= raw.model() && raw.model() <= 30_000_000_000),
{
    vs::Refined::try_new(raw)
}

#[cfg(feature = "downstream_all")]
/// Downstream Verus witness exercising Layer 1 `HexFixedLower<4>` (`hex` feature).
pub fn witness_prod_hex_fixed(raw: String) -> (res: Result<
    vs::Refined<String, vs::HexFixedLower<4>>,
    vs::StringError,
>)
    ensures
        res.is_ok() <==> <vs::HexFixedLower<4> as vs::SpecRule<String>>::spec_admits(raw.model()),
{
    vs::Refined::try_new(raw)
}

#[cfg(feature = "downstream_all")]
/// Downstream Verus witness exercising Layer 4 `PrintableChar` (`unicode` feature).
pub fn witness_prod_unicode_printable(raw: String) -> (res: Result<
    vs::Refined<String, vs::EachChar<vs::unicode::PrintableChar>>,
    vs::StringError,
>)
    ensures
        res.is_ok() <==> <vs::EachChar<vs::unicode::PrintableChar> as vs::SpecRule<
            String,
        >>::spec_admits(raw.model()),
{
    vs::Refined::try_new(raw)
}

#[cfg(feature = "downstream_all")]
/// Downstream Verus witness exercising `vs::date!` end-to-end (`ARC-L3-03`).
pub fn witness_prod_date_macro<D>(raw: D) -> (res: Result<
    vs::Refined<D, vs::date!(2020 - 01 - 01..=2030 - 12 - 31)>,
    vs::DateError,
>) where
    D: vs::StableModel,
    vs::date!(2020 - 01 - 01..=2030 - 12 - 31): vs::Rule<D, Error = vs::DateError>,
    requires
        <vs::date!(2020 - 01 - 01..=2030 - 12 - 31) as vs::SpecRule<D>>::rule_wf(),
    ensures
        res.is_ok() <==> <vs::date!(2020 - 01 - 01..=2030 - 12 - 31) as vs::SpecRule<
            D,
        >>::spec_admits(raw.model()),
{
    vs::Refined::try_new(raw)
}

#[cfg(feature = "downstream_all")]
/// Downstream Verus witness exercising `vs::decimal!` end-to-end (`ARC-L3-03`).
pub fn witness_prod_decimal_macro<D>(raw: D) -> (res: Result<
    vs::Refined<D, vs::decimal!(0.01..=999.99)>,
    vs::DecimalError,
>) where
    D: vs::StableModel,
    vs::decimal!(0.01..=999.99): vs::Rule<D, Error = vs::DecimalError>,
    requires
        <vs::decimal!(0.01..=999.99) as vs::SpecRule<D>>::rule_wf(),
    ensures
        res.is_ok() <==> <vs::decimal!(0.01..=999.99) as vs::SpecRule<D>>::spec_admits(
            raw.model(),
        ),
{
    vs::Refined::try_new(raw)
}

/// Error returned by [`ProdMultipleOf`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ProdNotMultiple;

impl vs::Model for ProdNotMultiple {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl vs::StableModel for ProdNotMultiple {

}

/// Downstream custom rule accepting `u64` values divisible by `N > 0`, used to
/// exercise both `vs::deserialize_rule!` and `vs::admitted_set!` opaque fallback.
pub struct ProdMultipleOf<const N: u64>;

impl<const N: u64> vs::SpecRule<u64> for ProdMultipleOf<N> {
    type Error = ProdNotMultiple;

    open spec fn rule_wf() -> bool {
        N > 0
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        N > 0 && raw % (N as int) == 0
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        N > 0 && val % (N as int) == 0
    }

    open spec fn spec_error(_raw: int) -> ProdNotMultiple {
        ProdNotMultiple
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<const N: u64> vs::Rule<u64> for ProdMultipleOf<N> {
    fn refine(raw: u64) -> (res: Result<u64, ProdNotMultiple>) {
        if raw % N == 0 {
            Ok(raw)
        } else {
            Err(ProdNotMultiple)
        }
    }
}

/// Downstream Verus witness proving `ProdMultipleOf<5>` accepts exact multiples of 5.
pub fn witness_prod_multiple_of_five(raw: u64) -> (res: Result<
    vs::Refined<u64, ProdMultipleOf<5>>,
    ProdNotMultiple,
>)
    ensures
        res.is_ok() <==> (raw as int) % 5 == 0,
{
    vs::Refined::try_new(raw)
}

#[cfg(feature = "downstream_codecs")]
/// Downstream carrier exercising `vs::serialize_flat!` without mirrored features.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ProdFlatRecord {
    /// Packed `(id, weight)` tuple serialized as flat JSON object fields.
    pub parts: (u64, u32),
}

#[cfg(feature = "downstream_codecs")]
impl ProdFlatRecord {
    /// Construct a [`ProdFlatRecord`] preserving both coordinates.
    #[must_use]
    pub const fn new(id: u64, weight: u32) -> (out: Self)
        ensures
            out.parts.0 == id && out.parts.1 == weight,
    {
        Self { parts: (id, weight) }
    }
}

} // verus!

impl core::fmt::Display for ProdNotMultiple {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("value is not a multiple of N")
    }
}

/// Downstream witness exercising `vs::admitted_set!` on both a `SchemaRule`
/// (`Within`) and an opaque custom rule (`ProdMultipleOf`).
#[must_use]
pub fn witness_prod_admitted_set() -> (String, String) {
    (
        vs::admitted_set!(u16, vs::primitive::Within<1, 60_000>),
        vs::admitted_set!(u64, ProdMultipleOf<5>),
    )
}

#[cfg(feature = "downstream_codecs")]
vs::deserialize_rule! {
    impl[const N: u64] DeserializeRule<u64> for ProdMultipleOf<N>
}

#[cfg(feature = "downstream_codecs")]
vs::serialize_flat! {
    impl Serialize for ProdFlatRecord as |rec| {
        "id" => rec.parts.0,
        "weight" => rec.parts.1,
    }
}

#[cfg(feature = "downstream_all")]
vs::define_pattern!(
    /// Downstream compile-time validated regex rule (`regex` feature).
    pub ProdCodePattern = "^[A-Z]{2}[0-9]{4}$"
);

#[cfg(feature = "downstream_all")]
verus! {

/// Downstream Verus witness exercising Layer 4 `define_pattern!` + `Pattern` (`regex` feature).
pub fn witness_prod_pattern(raw: String) -> (res: Result<
    vs::Refined<String, ProdCodePattern>,
    vs::PatternError,
>)
    ensures
        res.is_ok() <==> <ProdCodePattern as vs::SpecRule<String>>::spec_admits(raw.model()),
{
    vs::Refined::try_new(raw)
}

} // verus!
}

#[cfg(test)]
mod tests {
    use alloc::string::{String, ToString};
    use alloc::vec;
    use vs_core::{Opaque, VerifiedClone};

    use super::{
        CopyThirdParty, DomainType, LowerWord, RecordError, StubError, TrimmedText,
        clone_verified_external_id, downstream_round_trip, l3_production, lower_word_byte_len,
    };

    #[test]
    fn domain_type_trims_and_rejects_invalid_inputs() {
        let ok = DomainType::try_new(String::from("  abc123 \t")).expect("valid slug");
        assert_eq!(ok.as_inner(), "abc123");
        assert_eq!(ok.byte_len(), 6);
        assert_eq!(ok.clone(), ok);

        assert_eq!(
            DomainType::try_new(String::from("   ")),
            Err(StubError::Empty)
        );
        assert_eq!(
            DomainType::try_new(String::from(" ab-1 ")),
            Err(StubError::BadChar { index: 2 })
        );

        let unicode = TrimmedText::try_new(String::from("  héllo  ")).expect("valid text");
        assert_eq!(unicode.as_inner(), "héllo");
    }

    #[test]
    fn lower_word_accepts_lowercase_and_rejects_digits() {
        let word = LowerWord::try_new(String::from(" hello ")).expect("valid word");
        assert_eq!(word.as_inner(), "hello");
        assert_eq!(lower_word_byte_len(&word), 5);

        assert_eq!(
            LowerWord::try_new(String::from("hi2")),
            Err(StubError::BadChar { index: 2 })
        );
    }

    #[test]
    fn record_round_trip_preserves_domain_vec_and_opaque_clone() {
        let primary = DomainType::try_new(String::from("root1")).expect("primary");
        let tag = DomainType::try_new(String::from("tag2")).expect("tag");
        let id = Opaque(CopyThirdParty { hi: 1, lo: 42 });
        assert_eq!(id.verified_clone(), id);

        let (ext1, ext2) = clone_verified_external_id(id).expect("non-nil id");
        assert_eq!(ext1, ext2);
        assert_eq!(
            clone_verified_external_id(Opaque(CopyThirdParty { hi: 0, lo: 0 })),
            Err(RecordError::NilExternalId)
        );

        let (rec, cloned, bytes) =
            downstream_round_trip(primary.clone(), vec![tag.clone()], id).expect("valid record");
        assert_eq!(rec, cloned);
        assert_eq!(bytes, 5);

        assert_eq!(
            downstream_round_trip(primary.clone(), vec![], id),
            Err(RecordError::EmptyTags)
        );
        assert_eq!(
            downstream_round_trip(primary, vec![tag], Opaque(CopyThirdParty { hi: 0, lo: 0 })),
            Err(RecordError::NilExternalId)
        );
    }

    #[test]
    fn l3_production_refinement_macro_works_downstream() {
        let slug = l3_production::ProdSlug::try_from("  abc123 \t").expect("valid slug");
        assert_eq!(slug.as_inner(), "abc123");
        assert_eq!(slug.to_string(), "abc123");
        assert_eq!(
            l3_production::witness_prod_slug_rejects_blank(String::from("  \t ")),
            l3_production::ProdSlugError::Empty
        );
        assert_eq!(
            l3_production::ProdSlug::try_from("ab-1"),
            Err(l3_production::ProdSlugError::BadChar { offset: 2 })
        );

        let code = l3_production::ProdFlightCode::try_from("BA2490").expect("valid flight code");
        assert_eq!(code.as_inner(), "BA2490");
        assert_eq!(
            l3_production::ProdFlightCode::try_from("AB"),
            Err(l3_production::ProdFlightCodeError::Length { actual: 2 })
        );

        let active = l3_production::active_ports::ActivePort::try_new(443).expect("valid port");
        let wide = l3_production::witness_cross_module_port_weaken(active);
        assert_eq!(*wide.as_inner(), 443);

        let pos = l3_production::ProdPositive::try_new(7).expect("positive");
        assert_eq!(l3_production::witness_prod_positive(pos), 7);

        // Downstream `vs::record!` pure + split forms.
        assert_eq!(l3_production::witness_prod_bounds(2, 9), Ok((2, 9)));
        assert_eq!(
            l3_production::witness_prod_bounds(9, 2),
            Err(l3_production::ProdBoundsError::Inverted),
        );
        let batch = l3_production::witness_prod_batch(vec![4, 6], 10).expect("sum 10 <= 10");
        assert_eq!(batch.clone(), batch);
        assert_eq!(
            l3_production::witness_prod_batch(vec![6, 6], 10),
            Err(l3_production::ProdBatchError::OverCap { total: 12, cap: 10 }),
        );

        // Downstream `vs::closed_set!` parse, format, schema, and TotalMap.
        let (parsed, schema, code) =
            l3_production::witness_prod_state_end_to_end(l3_production::ProdState::Beta);
        assert_eq!(parsed, Ok(l3_production::ProdState::Beta));
        assert_eq!(
            schema,
            vs::Schema::try_enumerated_strs(&["state_a", "state_b", "state_c"]).expect("non-empty"),
        );
        assert_eq!(code, 2);

        // Downstream `vs::record!` composing `refinement!` + `closed_set!`.
        let low_port = l3_production::active_ports::ActivePort::try_new(443).expect("valid port");
        let high_port = l3_production::active_ports::ActivePort::try_new(8080).expect("valid port");
        assert!(
            l3_production::witness_prod_endpoint(low_port, l3_production::ProdState::Alpha).is_ok()
        );
        let ep = l3_production::witness_prod_endpoint(high_port, l3_production::ProdState::Gamma)
            .expect("unprivileged gamma endpoint");
        assert_eq!(*ep.port().as_inner(), 8080);
        assert_eq!(*ep.state(), l3_production::ProdState::Gamma);
        assert_eq!(
            l3_production::witness_prod_endpoint(low_port, l3_production::ProdState::Gamma),
            Err(l3_production::ProdEndpointError::PrivilegedPortInGamma { port: 443 }),
        );

        // Downstream Layer 4 float boundary + weaken + `float_range!`.
        let weakened = l3_production::witness_prod_float_weaken(0.5).expect("0.5 in [0, 1]");
        assert_eq!(weakened.into_inner().to_bits(), 0.5_f64.to_bits());
        assert!(l3_production::witness_prod_float_weaken(2.0).is_err());

        // Downstream `vs::admitted_set!` (schema + opaque fallback) & custom `ProdMultipleOf<5>`.
        let (schema_desc, opaque_desc) = l3_production::witness_prod_admitted_set();
        assert_eq!(schema_desc, "int in 1..=60000");
        assert_eq!(opaque_desc, "opaque (hand-written refine)");
        assert_eq!(
            *l3_production::witness_prod_multiple_of_five(25)
                .expect("25 divisible by 5")
                .as_inner(),
            25,
        );
        assert_eq!(
            l3_production::witness_prod_multiple_of_five(26),
            Err(l3_production::ProdNotMultiple),
        );

        #[cfg(feature = "downstream_all")]
        {
            let ranged =
                l3_production::witness_prod_float_range_macro(0.25).expect("0.25 in [0, 1]");
            assert_eq!(ranged.into_inner().to_bits(), 0.25_f64.to_bits());
            assert!(l3_production::witness_prod_float_range_macro(-0.1).is_err());

            let dur = l3_production::witness_prod_duration_macro(core::time::Duration::from_secs(2))
                .expect("2s in 250ms..=30s");
            assert_eq!(dur.as_inner().as_secs(), 2);
            assert!(
                l3_production::witness_prod_duration_macro(core::time::Duration::from_millis(10))
                    .is_err()
            );

            let hex = l3_production::witness_prod_hex_fixed(String::from("dead"))
                .expect("valid 4-char lowercase hex");
            assert_eq!(hex.as_inner(), "dead");
            assert!(l3_production::witness_prod_hex_fixed(String::from("DEAD")).is_err());

            let uni = l3_production::witness_prod_unicode_printable(String::from("Café 🦀"))
                .expect("valid unicode printable");
            assert_eq!(uni.as_inner(), "Café 🦀");
            assert!(
                l3_production::witness_prod_unicode_printable(String::from("a\u{200E}b")).is_err()
            );

            let pat = l3_production::witness_prod_pattern(String::from("BA2490"))
                .expect("valid regex pattern");
            assert_eq!(pat.as_inner(), "BA2490");
            assert!(l3_production::witness_prod_pattern(String::from("ba2490")).is_err());

            // Downstream `vs::date!` end-to-end (Verus witness + serde decode/reject).
            let ok_date: vs::Refined<_, vs::date!(2020 - 01 - 01..=2030 - 12 - 31)> =
                serde_json::from_str(r#""2024-05-28""#).expect("valid date in window");
            assert!(l3_production::witness_prod_date_macro(ok_date.into_inner()).is_ok());
            let late_date: vs::Refined<_, vs::date!(2031 - 01 - 01..=2031 - 12 - 31)> =
                serde_json::from_str(r#""2031-01-01""#).expect("valid 2031 date");
            assert!(l3_production::witness_prod_date_macro(late_date.into_inner()).is_err());
            assert!(
                serde_json::from_str::<vs::Refined<_, vs::date!(2020 - 01 - 01..=2030 - 12 - 31)>>(
                    r#""2031-01-01""#,
                )
                .is_err()
            );

            // Downstream `vs::decimal!` end-to-end (Verus witness + serde decode/reject).
            let ok_dec: vs::Refined<_, vs::decimal!(0.01..=999.99)> =
                serde_json::from_str(r#""19.99""#).expect("valid decimal in range");
            assert!(l3_production::witness_prod_decimal_macro(ok_dec.into_inner()).is_ok());
            let hi_dec: vs::Refined<_, vs::decimal!(1000.00..=2000.00)> =
                serde_json::from_str(r#""1000.00""#).expect("valid 1000.00 decimal");
            assert!(l3_production::witness_prod_decimal_macro(hi_dec.into_inner()).is_err());
            assert!(
                serde_json::from_str::<vs::Refined<_, vs::decimal!(0.01..=999.99)>>(r#""0.00""#)
                    .is_err()
            );
        }
    }

    #[cfg(feature = "downstream_codecs")]
    #[test]
    fn downstream_serde_dispatches_without_mirrored_feature() {
        use l3_production::active_ports::ActivePort;
        use l3_production::wide_ports::WidePort;
        use l3_production::{
            ProdBatch, ProdBounds, ProdEndpoint, ProdFlightCode, ProdPositive, ProdSlug, ProdState,
        };

        // `refinement!` error-block canonicalising form (`no_proptest;`).
        let slug: ProdSlug = serde_json::from_str(r#""  abc123 \t""#).expect("trimmed slug");
        assert_eq!(slug.as_inner(), "abc123");
        let slug_json = serde_json::to_string(&slug).expect("serialize slug");
        assert_eq!(slug_json, r#""abc123""#);
        let slug_round: ProdSlug = serde_json::from_str(&slug_json).expect("round-trip slug");
        assert_eq!(slug_round, slug);
        let empty_slug_err =
            serde_json::from_str::<ProdSlug>(r#""   ""#).expect_err("reject blank slug");
        assert!(
            empty_slug_err
                .to_string()
                .contains("slug must not be empty")
        );
        let bad_slug_err =
            serde_json::from_str::<ProdSlug>(r#""ab-1""#).expect_err("reject bad slug char");
        assert!(
            bad_slug_err
                .to_string()
                .contains("invalid slug character at byte offset 2")
        );

        // `refinement!` error-block pure conjunction form.
        let flight = ProdFlightCode::try_from("BA2490").expect("valid flight code");
        let flight_json = serde_json::to_string(&flight).expect("serialize flight code");
        assert_eq!(flight_json, r#""BA2490""#);
        let flight_round: ProdFlightCode =
            serde_json::from_str(&flight_json).expect("deserialize flight code");
        assert_eq!(flight_round, flight);
        let short_flight_err =
            serde_json::from_str::<ProdFlightCode>(r#""AB""#).expect_err("reject short code");
        assert!(
            short_flight_err
                .to_string()
                .contains("flight code length 2 not in 3..=8")
        );
        let bad_flight_err =
            serde_json::from_str::<ProdFlightCode>(r#""BA-490""#).expect_err("reject bad char");
        assert!(
            bad_flight_err
                .to_string()
                .contains("not ASCII alphanumeric")
        );

        // `refinement!` simple Tier-2 alias and `const try_new` forms.
        let pos: ProdPositive = serde_json::from_str("42").expect("positive");
        assert_eq!(serde_json::to_string(&pos).expect("ser positive"), "42");
        assert!(serde_json::from_str::<ProdPositive>("0").is_err());
        assert!(serde_json::from_str::<ProdPositive>("-5").is_err());

        let wide: WidePort = serde_json::from_str("0").expect("wide port 0");
        assert_eq!(serde_json::to_string(&wide).expect("ser wide"), "0");
        assert!(serde_json::from_str::<WidePort>("60001").is_err());

        let active: ActivePort = serde_json::from_str("443").expect("active port 443");
        assert_eq!(serde_json::to_string(&active).expect("ser active"), "443");
        assert!(serde_json::from_str::<ActivePort>("0").is_err());
        assert!(serde_json::from_str::<ActivePort>("60001").is_err());

        // `record!` pure single-source form: object + seq round-trip & rejections.
        let bounds = ProdBounds::try_new(2, 9).expect("valid bounds");
        let bounds_json = serde_json::to_string(&bounds).expect("serialize bounds");
        assert_eq!(bounds_json, r#"{"lo":2,"hi":9}"#);
        assert_eq!(
            serde_json::from_str::<ProdBounds>(&bounds_json).expect("deser bounds"),
            bounds
        );
        assert_eq!(
            serde_json::from_str::<ProdBounds>("[2,9]").expect("deser bounds seq"),
            bounds
        );
        for (wire, needle) in [
            (r#"{"lo":9,"hi":2}"#, "lo must be <= hi"),
            (r#"{"lo":2,"hi":9,"extra":1}"#, "unknown field `extra`"),
            (r#"{"lo":2,"lo":3,"hi":9}"#, "duplicate field `lo`"),
            (r#"{"lo":2}"#, "missing field `hi`"),
        ] {
            let err =
                serde_json::from_str::<ProdBounds>(wire).expect_err("reject invalid ProdBounds");
            assert!(
                err.to_string().contains(needle),
                "wire {wire}: expected {needle:?} in {err}"
            );
        }

        // `record!` split `exec_rule`/`spec_rule`/`proof_equiv` form.
        let batch = ProdBatch::try_new(vec![4, 6], 10).expect("valid batch");
        let batch_json = serde_json::to_string(&batch).expect("serialize batch");
        assert_eq!(batch_json, r#"{"weights":[4,6],"cap":10}"#);
        assert_eq!(
            serde_json::from_str::<ProdBatch>(&batch_json).expect("deser batch"),
            batch
        );
        let over_cap = serde_json::from_str::<ProdBatch>(r#"{"weights":[6,6],"cap":10}"#)
            .expect_err("reject over-cap batch");
        assert!(
            over_cap
                .to_string()
                .contains("batch total 12 exceeds cap 10")
        );

        // `record!` composing `refinement!` + `closed_set!` fields.
        let ep: ProdEndpoint =
            serde_json::from_str(r#"{"port":8080,"state":"state_c"}"#).expect("valid endpoint");
        assert_eq!(
            serde_json::to_string(&ep).expect("ser endpoint"),
            r#"{"port":8080,"state":"state_c"}"#
        );
        assert_eq!(
            serde_json::from_str::<ProdEndpoint>(r#"{"port":443,"state":"state_a"}"#)
                .expect("valid alpha endpoint")
                .port()
                .as_inner(),
            &443
        );
        assert!(serde_json::from_str::<ProdEndpoint>(r#"{"port":0,"state":"state_a"}"#).is_err());
        let bad_ep_state = serde_json::from_str::<ProdEndpoint>(r#"{"port":8080,"state":"bogus"}"#)
            .expect_err("reject invalid closed-set field");
        assert!(
            bad_ep_state
                .to_string()
                .contains(r#"invalid value "bogus""#)
        );
        let bad_ep_cross =
            serde_json::from_str::<ProdEndpoint>(r#"{"port":443,"state":"state_c"}"#)
                .expect_err("reject cross-field gamma + privileged port");
        assert!(
            bad_ep_cross
                .to_string()
                .contains("gamma endpoint cannot use privileged port 443")
        );

        // `closed_set!` round-trip + rejection.
        for (variant, expected_json) in [
            (ProdState::Alpha, r#""state_a""#),
            (ProdState::Beta, r#""state_b""#),
            (ProdState::Gamma, r#""state_c""#),
        ] {
            let wire = serde_json::to_string(&variant).expect("serialize ProdState");
            assert_eq!(wire, expected_json);
            let round: ProdState = serde_json::from_str(&wire).expect("deserialize ProdState");
            assert_eq!(round, variant);
        }
        let bad_state =
            serde_json::from_str::<ProdState>(r#""state_d""#).expect_err("reject unknown state");
        assert!(bad_state.to_string().contains(r#"invalid value "state_d""#));

        // `vs::serialize_flat!` without mirrored `serde` feature.
        let flat = l3_production::ProdFlatRecord::new(7, 42);
        assert_eq!(
            serde_json::to_string(&flat).expect("serialize flat record"),
            r#"{"id":7,"weight":42}"#,
        );

        // `vs::deserialize_rule!` without mirrored `serde` feature.
        let mult: vs::Refined<u64, l3_production::ProdMultipleOf<5>> =
            serde_json::from_str("25").expect("25 is a multiple of 5");
        assert_eq!(*mult.as_inner(), 25);
        let not_mult = serde_json::from_str::<vs::Refined<u64, l3_production::ProdMultipleOf<5>>>(
            "26",
        )
        .expect_err("26 is not a multiple of 5");
        assert!(not_mult.to_string().contains("value is not a multiple of N"));

        // `refinement!` over `NormalRelativePath` with `impl AsRef<str>` and `weaken =>` (`DOG-06`).
        for valid in ["src/lib.rs", ".hidden", ".git/HEAD", "..foo/bar.txt"] {
            let wire = serde_json::to_string(valid).expect("serialize raw path");
            let norm: l3_production::ProdNormalPath =
                serde_json::from_str(&wire).expect("deserialize ProdNormalPath");
            let borrowed_str: &str = norm.as_ref();
            assert_eq!(borrowed_str, valid);
            assert_eq!(
                serde_json::to_string(&norm).expect("serialize ProdNormalPath"),
                wire
            );
            let rel: l3_production::ProdRelPath = norm.into_rel_path();
            assert_eq!(rel.as_ref(), valid);
            assert_eq!(
                serde_json::to_string(&rel).expect("serialize ProdRelPath"),
                wire
            );
        }
        for (wire, needle) in [
            (r#"".""#, "current directory"),
            (r#""a/./b""#, "current directory"),
            (r#""..""#, "parent"),
            (r#""/abs/path""#, "absolute"),
            (r#""""#, "empty"),
            (r#""a\u0000b""#, "control"),
        ] {
            let err = serde_json::from_str::<l3_production::ProdNormalPath>(wire)
                .expect_err("reject invalid ProdNormalPath");
            assert!(
                err.to_string().contains(needle),
                "wire {wire}: expected {needle:?} in {err}"
            );
        }
    }

    #[cfg(feature = "downstream_props")]
    #[test]
    fn downstream_proptest_dispatches_without_mirrored_feature() {
        use l3_production::active_ports::ActivePort;
        use l3_production::wide_ports::WidePort;
        use l3_production::{
            ProdBatch, ProdBounds, ProdEndpoint, ProdFlightCode, ProdPositive, ProdState,
        };
        use proptest::arbitrary::any;
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;
        use vs::ClosedSet;

        let mut runner = TestRunner::default();
        for _ in 0..16 {
            let code = any::<ProdFlightCode>()
                .new_tree(&mut runner)
                .expect("ProdFlightCode arbitrary")
                .current();
            let s = code.as_inner();
            assert!((3..=8).contains(&s.chars().count()));
            assert!(s.chars().all(|c| c.is_ascii_alphanumeric()));

            let pos = any::<ProdPositive>()
                .new_tree(&mut runner)
                .expect("ProdPositive arbitrary")
                .current();
            assert!(*pos.as_inner() > 0);

            let wide = any::<WidePort>()
                .new_tree(&mut runner)
                .expect("WidePort arbitrary")
                .current();
            assert!((0..=60_000).contains(wide.as_inner()));

            let active = any::<ActivePort>()
                .new_tree(&mut runner)
                .expect("ActivePort arbitrary")
                .current();
            assert!((1..=60_000).contains(active.as_inner()));

            let bounds = any::<ProdBounds>()
                .new_tree(&mut runner)
                .expect("ProdBounds arbitrary")
                .current();
            assert!(*bounds.lo() <= *bounds.hi());

            let batch = any::<ProdBatch>()
                .new_tree(&mut runner)
                .expect("ProdBatch arbitrary")
                .current();
            assert!(batch.weights().len() <= 512);
            let sum: u64 = batch.weights().iter().map(|&w| u64::from(w)).sum();
            assert!(sum <= *batch.cap());

            let ep = any::<ProdEndpoint>()
                .new_tree(&mut runner)
                .expect("ProdEndpoint arbitrary")
                .current();
            assert!((1..=60_000).contains(ep.port().as_inner()));
            assert!(!(matches!(*ep.state(), ProdState::Gamma) && *ep.port().as_inner() < 1024));

            let state = any::<ProdState>()
                .new_tree(&mut runner)
                .expect("ProdState arbitrary")
                .current();
            assert_eq!(ProdState::parse(state.as_str()), Ok(state));
            assert!(
                <ProdState as ClosedSet>::members()
                    .iter()
                    .any(|&(_, m)| m == state)
            );
        }
    }

    #[cfg(all(feature = "downstream_codecs", feature = "downstream_props"))]
    #[test]
    fn downstream_proptest_and_serde_round_trip_without_mirrored_features() {
        use l3_production::active_ports::ActivePort;
        use l3_production::wide_ports::WidePort;
        use l3_production::{
            ProdBatch, ProdBounds, ProdEndpoint, ProdFlightCode, ProdPositive, ProdState,
        };
        use proptest::arbitrary::any;
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        macro_rules! check_json_round_trip {
            ($runner:expr, $($ty:ty),+ $(,)?) => {
                $(
                    for _ in 0..8 {
                        let value = any::<$ty>()
                            .new_tree(&mut $runner)
                            .expect("generate arbitrary downstream value")
                            .current();
                        let wire =
                            serde_json::to_string(&value).expect("serialize generated value");
                        let decoded: $ty =
                            serde_json::from_str(&wire).expect("deserialize generated value");
                        assert_eq!(decoded, value);
                    }
                )+
            };
        }

        let mut runner = TestRunner::default();
        check_json_round_trip!(
            runner,
            ProdFlightCode,
            ProdPositive,
            WidePort,
            ActivePort,
            ProdBounds,
            ProdBatch,
            ProdEndpoint,
            ProdState,
        );
    }

    #[test]
    fn explicit_as_ref_str_resolves_unambiguously_without_e0283() {
        use l3_production::ProdFlightCode;

        fn takes_as_ref(x: impl AsRef<str>) -> usize {
            x.as_ref().len()
        }

        let code = ProdFlightCode::try_from("BA2490").expect("valid flight code");
        let s: &str = code.as_ref();
        assert_eq!(s, "BA2490");
        assert_eq!(code.as_ref(), "BA2490");
        assert_eq!(code.as_ref().len(), 6);
        assert_eq!(takes_as_ref(&code), 6);
        assert_eq!(takes_as_ref(code), 6);
    }

    #[test]
    fn normal_relative_path_rejects_dot_segments_and_weakens_downstream() {
        let normal =
            vs::Refined::<String, vs::NormalRelativePath>::try_new(String::from("src/lib.rs"))
                .expect("canonical normal path");
        assert_eq!(normal.as_inner(), "src/lib.rs");

        let rel: vs::Refined<String, vs::RelativePath> =
            l3_production::witness_normal_relative_path_weaken(normal);
        assert_eq!(rel.as_inner(), "src/lib.rs");

        // Dot-prefixed normal filenames are admitted.
        for ok in ["a", ".gitignore", "a/.hidden", "a/..foo", "a/b..c"] {
            let parsed = vs::Refined::<&str, vs::NormalRelativePath>::try_new(ok)
                .expect("normal filename");
            let widened: vs::Refined<&str, vs::RelativePath> = parsed.weaken();
            assert_eq!(*widened.as_inner(), ok);
        }

        // Exact `.` segments are rejected with exact 0-based segment indices.
        assert_eq!(
            vs::Refined::<&str, vs::NormalRelativePath>::try_new("."),
            Err(vs::PathError::CurrentDir { index: 0 }),
        );
        assert_eq!(
            vs::Refined::<&str, vs::NormalRelativePath>::try_new("./src/lib.rs"),
            Err(vs::PathError::CurrentDir { index: 0 }),
        );
        assert_eq!(
            vs::Refined::<&str, vs::NormalRelativePath>::try_new("src/./lib.rs"),
            Err(vs::PathError::CurrentDir { index: 1 }),
        );
        assert_eq!(
            vs::Refined::<&str, vs::NormalRelativePath>::try_new("src/."),
            Err(vs::PathError::CurrentDir { index: 1 }),
        );
    }
}

/// Regression fixture verifying `vs::closed_set!` compiles and Verus-verifies
/// cleanly when `vstd::prelude::*` is NOT imported in the invoking module, and
/// exposes an inherent `const fn as_str` without importing `vs::ClosedSet`.
pub mod closed_set_without_vstd_prelude {
    vs::closed_set! {
        /// Target kind without `use vstd::prelude::*;` in scope.
        pub enum NoPreludeTargetKind {
            /// Function target.
            Function = "function",
            /// Diff target.
            Diff = "diff",
        }
    }

    /// Compile-time `const` use of inherent `as_str` without `use vs::ClosedSet`.
    pub const FUNCTION_WIRE: &str = NoPreludeTargetKind::Function.as_str();

    /// Runtime call to inherent `as_str` without `use vs::ClosedSet`.
    #[must_use]
    pub const fn target_kind_wire(kind: NoPreludeTargetKind) -> &'static str {
        kind.as_str()
    }
}

/// Regression fixture verifying `CharLiteral<CODE>` and `vs::char_literal!`
/// inside consumer `vs::refinement!` expansions (both Tier 2 aliased rules and
/// Tier 1 inline rules, without `vstd::prelude::*`).
pub mod char_literal_in_refinement {
    use alloc::string::String;
    use vs::{And, AsciiAlphanumeric, CharEither, CharLiteral, EachChar, NonEmpty};

    type ReproMutantIdChar = CharEither<AsciiAlphanumeric, vs::char_literal!('-')>;
    type ReproMutantIdRule = And<NonEmpty, EachChar<ReproMutantIdChar>>;

    vs::refinement! {
        /// Exact RTI Commit 54 pattern (`char_literal!('-')` via Tier 2 alias).
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub ReproMutantId: String, ReproMutantIdRule;
    }

    vs::refinement! {
        /// Direct Tier 1 `CharLiteral<0x2D>` inside `refinement!`.
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub DirectDashCode: String, EachChar<CharLiteral<0x2D>>;
    }

    vs::refinement! {
        /// Direct `vs::char_literal!('-')` inline inside `refinement!`.
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub DirectDashMacro: String, EachChar<vs::char_literal!('-')>;
    }
}

/// Regression fixture verifying `vs::record!` compiles and Verus-verifies
/// cleanly with NO `use vstd::prelude::*;`, NO `use vs::Model;`, and NO
/// `use vs::{VerifiedClone, VerifiedEq, VerifiedOrd};` under `#[deny(missing_docs)]`
/// (`DOG-12`).
#[deny(missing_docs)]
pub mod record_without_vstd_prelude {
    vs::record! {
        /// Half-open byte span (`start < end`) using pure `rule(...)` with `<`,
        /// `<=`, `+`, `-`, and `verified(Clone, Eq, Ord)`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct NoPreludeEditSpan {
            /// Inclusive start byte offset.
            start: usize,
            /// Exclusive end byte offset.
            end: usize,
        }

        rule(start, end) {
            if *start < *end && *end - *start >= 1 {
                Ok(())
            } else {
                Err(NoPreludeEditSpanError::InvalidRange)
            }
        }

        verified(Clone, Eq, Ord)

        /// Error when `start >= end`.
        #[derive(Clone, Copy)]
        error NoPreludeEditSpanError {
            /// Start offset was not strictly less than end offset.
            InvalidRange => "span start must be strictly less than end",
        }
    }

    vs::record! {
        /// Split-form `record!` without `vstd::prelude::*` or `vs::Model`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub struct NoPreludeSplitSpan {
            /// Lower bound.
            lo: u32,
            /// Upper bound.
            hi: u32,
        }

        exec_rule(lo, hi) {
            if *lo <= *hi && *hi - *lo <= 100 {
                Ok(())
            } else {
                Err(NoPreludeSplitSpanError::OutOfBounds { lo: *lo, hi: *hi })
            }
        }

        spec_rule(lo, hi) {
            if lo <= hi && hi - lo <= 100 {
                Ok(())
            } else {
                Err(NoPreludeSplitSpanError::OutOfBounds {
                    lo: lo as u32,
                    hi: hi as u32,
                })
            }
        }

        proof_equiv(lo, hi) {}

        verified(Clone, Eq)

        /// Error when `lo > hi` or span exceeds 100.
        #[derive(Clone, Copy)]
        error NoPreludeSplitSpanError {
            /// Bounds were invalid.
            OutOfBounds {
                /// Lower bound.
                lo: u32,
                /// Upper bound.
                hi: u32,
            } => "invalid bounds {lo}..={hi}",
        }
    }
}

/// Regression fixture verifying `vs::refinement!` (Tier 1 + Tier 2 + error
/// block + `verified(Clone, Eq, Ord)`) compiles and Verus-verifies cleanly with
/// NO `use vstd::prelude::*;`, NO `use vs::Model;`, and NO
/// `use vs::{VerifiedClone, VerifiedEq, VerifiedOrd};` under `#[deny(missing_docs)]`.
#[deny(missing_docs)]
pub mod refinement_without_vstd_prelude {
    use alloc::string::String;
    use vs::{And, AsciiAlphanumeric, CharEither, EachChar, NonEmpty, NumericError, Trim, Within};

    vs::refinement! {
        /// Bounded positive port with Tier-1 flat specs, error block, and
        /// `verified(Clone, Eq, Ord)` without prelude imports.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub NoPreludePort: u16, Within<1, 65535>;
        impl Display;
        verified(Clone, Eq, Ord);

        /// Port out of range.
        #[derive(Clone, Copy)]
        error NumericError => pub NoPreludePortError {
            /// Out of `1..=65535`.
            NumericError::OutOfRange { value } => OutOfRange {
                /// Offending port.
                value: i128,
            }: "port {value} out of range",
        }
    }

    vs::refinement! {
        /// Trimmed alphanumeric-or-hyphen slug with Tier-1 flat specs and
        /// `verified(Clone, Eq, Ord)` without prelude imports.
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub NoPreludeSlug: String, And<Trim<NonEmpty>, EachChar<CharEither<AsciiAlphanumeric, vs::char_literal!('-')>>>;
        impl Display;
        no_proptest;
        verified(Clone, Eq, Ord);
    }
}

/// Regression fixture verifying all public `vs` macros compile and Verus-verify
/// cleanly under strict `#[deny(missing_docs)]` with NO `verus_only` allow
/// (`DOG-09`).
#[deny(missing_docs)]
pub mod strict_missing_docs_macros {
    use alloc::string::String;
    use vs::{
        And, AsciiAlphanumeric, CharEither, EachChar, NonEmpty, NumericError, StringError, Within,
    };

    type StrictMutantIdChar = CharEither<AsciiAlphanumeric, vs::char_literal!('-')>;
    type StrictMutantIdRule = And<NonEmpty, EachChar<StrictMutantIdChar>>;

    vs::refinement! {
        /// Non-empty ASCII alphanumeric-or-hyphen mutation identifier.
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub StrictMutantId: String, StrictMutantIdRule;
        impl Display;

        /// Rejection when a mutation identifier is empty or contains an unsupported character.
        #[derive(Clone, Copy)]
        error StringError => pub StrictMutantIdError {
            /// Identifier is empty.
            StringError::Empty => Empty: "mutation ID must not be empty",
            /// Identifier contains a character outside `[A-Za-z0-9-]`.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of the offending character.
                offset: usize,
            }: "mutation ID contains unsupported character at byte offset {offset}",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::CharCountOutOfRange { .. }
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    vs::refinement! {
        /// Bounded port number with total error mapping and payload variant.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub StrictPort: u16, Within<1, 65535>;
        impl Display;

        /// Rejection when a port number is outside `1..=65535`.
        #[derive(Clone, Copy)]
        error NumericError => pub StrictPortError {
            /// Port value was out of range.
            NumericError::OutOfRange { value } => OutOfRange {
                /// Rejected port value.
                value: i128,
            }: "port {value} out of range",
        }
    }

    /// Nested `record!` fixture under strict `#[deny(missing_docs)]`.
    pub mod strict_record {
        vs::record! {
            /// Ordered range with `pub` error enum carrying payload fields.
            #[derive(Debug, Clone, Copy, PartialEq, Eq)]
            pub struct StrictRange {
                /// Lower bound.
                lo: u16,
                /// Upper bound.
                hi: u16,
            }
            exec_rule(lo, hi) {
                if *lo <= *hi {
                    Ok(())
                } else {
                    Err(StrictRangeError::Inverted { lo: *lo, hi: *hi })
                }
            }
            spec_rule(lo, hi) {
                if lo <= hi {
                    Ok(())
                } else {
                    Err(StrictRangeError::Inverted { lo: lo as u16, hi: hi as u16 })
                }
            }
            proof_equiv(lo, hi) {}
            /// Error when `lo > hi`.
            #[derive(Clone, Copy)]
            error StrictRangeError {
                /// Bounds are inverted.
                Inverted {
                    /// Lower bound.
                    lo: u16,
                    /// Upper bound.
                    hi: u16,
                } => "inverted range {lo}..={hi}",
            }
        }
    }

    vs::closed_set! {
        /// Closed target kind under strict `#[deny(missing_docs)]`.
        pub enum StrictTargetKind {
            /// Function target.
            Function = "function",
            /// Diff target.
            Diff = "diff",
        }
    }

    vstd::prelude::verus! {
        /// Proof witness confirming `#[verus_verify]`-emitted error enums remain
        /// transparent Verus algebraic datatypes supporting `match` and `is`.
        pub proof fn witness_strict_error_enums_transparent(
            m: StrictMutantIdError,
            p: StrictPortError,
            r: strict_record::StrictRangeError,
        )
            ensures
                (m is Empty) <==> match m {
                    StrictMutantIdError::Empty => true,
                    StrictMutantIdError::BadChar { .. } => false,
                },
                (m is BadChar) <==> match m {
                    StrictMutantIdError::Empty => false,
                    StrictMutantIdError::BadChar { .. } => true,
                },
                (p is OutOfRange) <==> match p {
                    StrictPortError::OutOfRange { .. } => true,
                },
                (r is Inverted) <==> match r {
                    strict_record::StrictRangeError::Inverted { .. } => true,
                },
        {}
    }
}
