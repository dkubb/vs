//! Implication edges between rules and the `weaken` upcast.
//!
//! IDEA.md §5.7: when rule `S` is logically stronger than rule `W`
//! (`adm(S) ⊆ adm(W)`), the implication is expressed through an
//! explicit [`Implies`] impl and [`Refined::weaken`] converts the
//! carrier without re-running either rule's narrowing morphism. No
//! implication is ever inferred from const expressions or generic
//! constraints — every edge is declared, either here (the documented
//! common cases: numeric range narrowing and length narrowing) or by
//! the user.
//!
//! # Library-supplied edges
//!
//! | Stronger | Weaker | Side condition |
//! |---|---|---|
//! | `Within<A, B>` | `Within<C, D>` | `C <= A && B <= D` |
//! | `Within<A, B>` | `AtLeast<C>` | `C <= A` |
//! | `Within<A, B>` | `AtMost<D>` | `B <= D` |
//! | `AtLeast<A>` | `AtLeast<C>` | `C <= A` |
//! | `AtMost<B>` | `AtMost<D>` | `B <= D` |
//! | `GreaterThan<A>` | `GreaterThan<C>` | `C <= A` |
//! | `LessThan<B>` | `LessThan<D>` | `B <= D` |
//! | `LenChars<A, B>` | `LenChars<C, D>` | `C <= A && B <= D` |
//! | `LenBytes<A, B>` | `LenBytes<C, D>` | `C <= A && B <= D` |
//! | `LenItems<A, B>` | `LenItems<C, D>` | `C <= A && B <= D` |
//! | `LenChars<A, B>` | `NonEmpty` | `A >= 1` |
//! | `LenBytes<A, B>` | `NonEmpty` | `A >= 1` |
//! | `And<A, B>` | `And<A2, B2>` | operand edges; all pure |
//! | `AllItems<R>` | `AllItems<W>` | `R: Implies<W>` |
//!
//! Each side condition is checked at compile time through the
//! impl's [`Implies::VALID`] const: a `weaken` call whose
//! instantiation violates the condition fails at monomorphisation
//! (the same `const { assert!(...) }` mechanism as `Within`'s
//! `MIN <= MAX` gate).
//!
//! # Contract discharge for the library edges
//!
//! IDEA §5.7 obliges every implication impl to establish three
//! properties. For the primitive edges above:
//!
//! 1. **Admissibility containment** — the side condition in the
//!    table is exactly interval containment of the stronger rule's
//!    admissible set in the weaker rule's, documented per impl.
//! 2. **Canonical-form compatibility** — every listed rule is a pure
//!    predicate: `refine` returns the input unchanged on admissible
//!    values (the numeric rules round-trip losslessly through `i128`,
//!    which is the identity for every `Numeric` carrier; the length
//!    rules return `raw` as-is). No rule canonicalises, so the
//!    property holds trivially.
//! 3. **No re-run dependence** — the listed rules' only observable
//!    behaviour is accept/reject at construction; nothing downstream
//!    depends on re-running the weaker rule's narrowing morphism.
//!
//! # Edges deliberately not supplied (v1)
//!
//! - **Cross-shape strict/inclusive edges** (`GreaterThan<A>` →
//!   `AtLeast<C>`, `LessThan<B>` → `AtMost<D>`, `AtLeast`/`AtMost` →
//!   `GreaterThan`/`LessThan`, `Within` → `GreaterThan`/`LessThan`).
//!   The order-theoretic side condition (e.g. `C <= A`) is sound but
//!   strictly tighter than the integer-exact one (`C <= A + 1`,
//!   since `GreaterThan<A>` ≡ `AtLeast<A + 1>` over the discrete
//!   `Numeric` carriers). Shipping the conservative condition would
//!   reject valid widenings and could only be loosened later (an
//!   observable contract change); shipping the exact condition
//!   couples the edge to carrier discreteness. Declare these
//!   per-site as user edges when needed.
//! - **`EqualTo` / `NotEqualTo` edges** (`EqualTo<N>` →
//!   `Within<C, D>` when `C <= N && N <= D`, ...). Clean but outside
//!   §5.7's documented common cases (range and length narrowing);
//!   deferred until dogfooding demands them.
//! - **Transformer edges** (`Trim<R>`, ...) and **`Or`/`All`/`Any`
//!   composition edges**. Out of scope; `And` congruence over pure
//!   operands is supplied (see below).
//! - **Identity components in `And` congruence**. The congruence
//!   edge weakens BOTH operands, so weakening only the length side
//!   of `And<LenChars<3, 8>, EachChar<P>>` needs an
//!   `EachChar<P>` → `EachChar<P>` edge, which §5.7's irreflexivity
//!   rule forbids declaring. Numeric conjunctions weaken today
//!   because every operand family has its own edge; predicate-fixed
//!   conjunctions wait for a design round on degenerate family
//!   edges (options: amend §5.7 to admit library-supplied identity
//!   family edges, or a reflexive-or-implies helper trait, which
//!   coherence currently blocks).
//!
//! # Irreflexivity
//!
//! §5.7 requires the trait to be irreflexive *at the user level*: no
//! implementer declares a self-edge such as
//! `impl Implies<MyRule> for MyRule`. The const-generic family impls
//! above necessarily include the degenerate instantiation where the
//! source and target parameters coincide (`Within<0, 100>` →
//! `Within<0, 100>`); that is not a declared self-edge — the
//! declared edge is the *family* `Within<A, B>` → `Within<C, D>`,
//! and the degenerate member is a trivially-valid containment under
//! which `weaken` is a no-op. Transitive edges are not derived
//! (OPTIONAL per §5.7): if `A: Implies<B>` and `B: Implies<C>` hold,
//! `A: Implies<C>` must be declared explicitly.

use crate::primitive::{
    AtLeast, AtMost, GreaterThan, LenBytes, LenChars, LenItems, LessThan, Within,
};
use crate::rule::{Refined, Rule};

/// Marker trait: `Self` is logically stronger than `W`
/// (`adm(Self) ⊆ adm(W)`).
///
/// Declaring `S: Implies<W>` unlocks [`Refined::weaken`], the
/// proof-preserving upcast from `Refined<T, S>` to `Refined<T, W>`
/// that does **not** re-run either rule's narrowing morphism.
///
/// # Contract (IDEA §5.7)
///
/// Implementers MUST establish, and MUST document, all three:
///
/// 1. `adm(S) ⊆ adm(W)` — every value the stronger rule admits also
///    satisfies the weaker rule;
/// 2. when `W` canonicalises, every value in the range of
///    `S::refine` is already in the range of `W::refine` — the
///    stronger rule's canonical form is canonical-enough for the
///    weaker rule;
/// 3. the weaker rule has no observable behaviour that depends on
///    re-running its narrowing morphism on the upcast value.
///
/// Users MUST NOT add impls that violate the contract, and MUST NOT
/// declare a self-edge (`impl Implies<MyRule> for MyRule`); see the
/// module docs for how this irreflexivity reads against the
/// const-generic family impls.
///
/// # Examples
///
/// A user-declared edge between two custom rules:
///
/// ```
/// use whittle_core::{Implies, Refined, Rule};
///
/// /// Admits multiples of four.
/// enum MultipleOfFour {}
///
/// /// Admits even values.
/// enum Even {}
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct NotAdmitted;
///
/// impl Rule<i32> for MultipleOfFour {
///     type Error = NotAdmitted;
///     fn refine(raw: i32) -> Result<i32, Self::Error> {
///         if raw % 4 == 0 { Ok(raw) } else { Err(NotAdmitted) }
///     }
/// }
///
/// impl Rule<i32> for Even {
///     type Error = NotAdmitted;
///     fn refine(raw: i32) -> Result<i32, Self::Error> {
///         if raw % 2 == 0 { Ok(raw) } else { Err(NotAdmitted) }
///     }
/// }
///
/// // Contract discharge:
/// // 1. every multiple of four is even;
/// // 2. neither rule canonicalises (pure predicates);
/// // 3. `Even` has no behaviour beyond accept/reject at
/// //    construction.
/// impl Implies<Even> for MultipleOfFour {}
///
/// let strong: Refined<i32, MultipleOfFour> = Refined::try_new(8).unwrap();
/// let weak: Refined<i32, Even> = strong.weaken();
/// assert_eq!(*weak.as_inner(), 8);
/// ```
pub trait Implies<W>: Sized {
    /// Compile-time witness that the implication's side conditions
    /// hold for this monomorphisation.
    ///
    /// Defaults to `()` for unconditional (user-declared) edges.
    /// Const-generic family impls override it with an
    /// `assert!(...)`-carrying body, so a `weaken` call on an
    /// instantiation whose side condition fails is a compile error
    /// at monomorphisation rather than an unsound upcast — the same
    /// house pattern as `Within`'s `MIN <= MAX` gate.
    const VALID: () = ();
}

impl<T, S> Refined<T, S>
where
    S: Rule<T>,
{
    /// Upcast to the weaker rule `W` without re-running either
    /// rule's narrowing morphism.
    ///
    /// This is the explicit upcast IDEA §5.7 requires whenever
    /// `S: Implies<W>` holds (a blanket `From` impl would overlap
    /// with `core`'s reflexive `From<X> for X` and is rejected by
    /// coherence). The inner value is moved, not cloned, and not
    /// re-validated: the implication contract is the proof that the
    /// value is admissible under `W` in `W`'s canonical form.
    ///
    /// # Examples
    ///
    /// ```
    /// use whittle_core::Refined;
    /// use whittle_core::primitive::Within;
    ///
    /// let tight: Refined<i32, Within<10, 20>> = Refined::try_new(15).unwrap();
    ///
    /// // Widen: `[10, 20] ⊆ [0, 100]`. The value is moved as-is —
    /// // no `refine` runs, no proof-erasing round-trip through
    /// // `into_inner` → `try_new`.
    /// let wide: Refined<i32, Within<0, 100>> = tight.weaken();
    /// assert_eq!(*wide.as_inner(), 15);
    /// ```
    ///
    /// An instantiation whose side condition fails is a compile
    /// error at monomorphisation — `[0, 100]` is not contained in
    /// `[10, 50]`:
    ///
    /// ```compile_fail
    /// use whittle_core::Refined;
    /// use whittle_core::primitive::Within;
    ///
    /// let wide: Refined<i32, Within<0, 100>> = Refined::try_new(42).unwrap();
    /// // error[E0080]: Within widening requires the target range to
    /// // contain the source range
    /// let narrow: Refined<i32, Within<10, 50>> = wide.weaken();
    /// ```
    #[inline]
    #[must_use]
    pub fn weaken<W>(self) -> Refined<T, W>
    where
        S: Implies<W>,
        W: Rule<T>,
    {
        const { <S as Implies<W>>::VALID };
        // SOUNDNESS (`from_inner` call-site obligation): existence
        // of `self` proves `S::refine` accepted the inner value at
        // construction. `S: Implies<W>` contract property 1 gives
        // `adm(S) ⊆ adm(W)`, so the value is admissible under `W`;
        // property 2 gives canonical-form compatibility, so it is
        // already in `W::refine`'s range; property 3 rules out any
        // observable dependence on re-running `W::refine`. The
        // family impls' side conditions are enforced by the
        // `const { VALID }` gate above.
        Refined::from_inner(self.into_inner())
    }
}

// ─── Numeric range narrowing (IDEA §5.7 documented common case). ──
//
// All five numeric rules are pure predicates over the lossless
// `i128` widening of the carrier, so contract properties 2 and 3
// are discharged module-wide (see the module docs); each impl
// documents property 1 — the interval containment its `VALID`
// condition encodes.

/// Property 1: `[A, B] ⊆ [C, D]` iff `C <= A && B <= D`.
impl<const A: i128, const B: i128, const C: i128, const D: i128> Implies<Within<C, D>>
    for Within<A, B>
{
    /// Containment of the closed source range in the closed target
    /// range.
    const VALID: () = assert!(
        C <= A && B <= D,
        "Within widening requires the target range to contain the source range",
    );
}

/// Property 1: `[A, B] ⊆ [C, +∞)` iff `C <= A`.
impl<const A: i128, const B: i128, const C: i128> Implies<AtLeast<C>> for Within<A, B> {
    /// The target lower bound sits at or below the source lower
    /// bound.
    const VALID: () = assert!(
        C <= A,
        "Within -> AtLeast widening requires the target lower bound \
         to be at most the source lower bound",
    );
}

/// Property 1: `[A, B] ⊆ (-∞, D]` iff `B <= D`.
impl<const A: i128, const B: i128, const D: i128> Implies<AtMost<D>> for Within<A, B> {
    /// The target upper bound sits at or above the source upper
    /// bound.
    const VALID: () = assert!(
        B <= D,
        "Within -> AtMost widening requires the target upper bound \
         to be at least the source upper bound",
    );
}

/// Property 1: `[A, +∞) ⊆ [C, +∞)` iff `C <= A`.
impl<const A: i128, const C: i128> Implies<AtLeast<C>> for AtLeast<A> {
    /// The target lower bound sits at or below the source lower
    /// bound.
    const VALID: () = assert!(
        C <= A,
        "AtLeast widening requires the target lower bound to be at \
         most the source lower bound",
    );
}

/// Property 1: `(-∞, B] ⊆ (-∞, D]` iff `B <= D`.
impl<const B: i128, const D: i128> Implies<AtMost<D>> for AtMost<B> {
    /// The target upper bound sits at or above the source upper
    /// bound.
    const VALID: () = assert!(
        B <= D,
        "AtMost widening requires the target upper bound to be at \
         least the source upper bound",
    );
}

/// Property 1: `(A, +∞) ⊆ (C, +∞)` iff `C <= A` (exact under both
/// dense and discrete order semantics).
impl<const A: i128, const C: i128> Implies<GreaterThan<C>> for GreaterThan<A> {
    /// The target open lower bound sits at or below the source open
    /// lower bound.
    const VALID: () = assert!(
        C <= A,
        "GreaterThan widening requires the target bound to be at \
         most the source bound",
    );
}

/// Property 1: `(-∞, B) ⊆ (-∞, D)` iff `B <= D` (exact under both
/// dense and discrete order semantics).
impl<const B: i128, const D: i128> Implies<LessThan<D>> for LessThan<B> {
    /// The target open upper bound sits at or above the source open
    /// upper bound.
    const VALID: () = assert!(
        B <= D,
        "LessThan widening requires the target bound to be at least \
         the source bound",
    );
}

// ─── Length narrowing (IDEA §5.7 documented common case). ─────────
//
// The three length rules admit on length alone and return the input
// unchanged, so contract properties 2 and 3 are discharged
// module-wide (see the module docs); each impl documents property 1.

/// Property 1: a char count in `[A, B]` lies in `[C, D]` iff
/// `C <= A && B <= D`.
impl<const A: usize, const B: usize, const C: usize, const D: usize> Implies<LenChars<C, D>>
    for LenChars<A, B>
{
    /// Containment of the source char-count range in the target
    /// char-count range.
    const VALID: () = assert!(
        C <= A && B <= D,
        "LenChars widening requires the target range to contain the source range",
    );
}

/// Property 1: a byte length in `[A, B]` lies in `[C, D]` iff
/// `C <= A && B <= D`.
impl<const A: usize, const B: usize, const C: usize, const D: usize> Implies<LenBytes<C, D>>
    for LenBytes<A, B>
{
    /// Containment of the source byte-length range in the target
    /// byte-length range.
    const VALID: () = assert!(
        C <= A && B <= D,
        "LenBytes widening requires the target range to contain the source range",
    );
}

/// Property 1: an item count in `[A, B]` lies in `[C, D]` iff
/// `C <= A && B <= D`.
impl<const A: usize, const B: usize, const C: usize, const D: usize> Implies<LenItems<C, D>>
    for LenItems<A, B>
{
    /// Containment of the source item-count range in the target
    /// item-count range.
    const VALID: () = assert!(
        C <= A && B <= D,
        "LenItems widening requires the target range to contain the source range",
    );
}

// ─── Cross-family edges. ──────────────────────────────────────────

/// A char floor of at least one implies non-emptiness. Both rules
/// are pure predicates over the same carriers, so properties 2 and 3
/// hold trivially; property 1 is `chars >= A >= 1 ⇒ not empty`.
impl<const A: usize, const B: usize> Implies<crate::primitive::NonEmpty> for LenChars<A, B> {
    const VALID: () = assert!(A >= 1, "NonEmpty requires the char floor to be at least 1");
}

/// A byte floor of at least one implies non-emptiness. Same
/// discharge as the `LenChars` edge: `bytes >= A >= 1 ⇒ not empty`.
impl<const A: usize, const B: usize> Implies<crate::primitive::NonEmpty> for LenBytes<A, B> {
    const VALID: () = assert!(A >= 1, "NonEmpty requires the byte floor to be at least 1");
}

// ─── Composition congruence. ──────────────────────────────────────

/// Componentwise congruence: `And<A, B>` implies `And<A2, B2>` when
/// each operand implies its counterpart — restricted to PURE
/// operands on both sides.
///
/// # Contract discharge
///
/// For pure operands, `And`'s admitted set is the plain intersection
/// and `refine` is the identity on it, so:
///
/// 1. `adm(A) ∩ adm(B) ⊆ adm(A2) ∩ adm(B2)` follows componentwise
///    from the operand edges' property 1;
/// 2. ranges equal admitted sets (purity), so range containment is
///    property 1 again;
/// 3. no rule involved canonicalises or has re-run-observable
///    behaviour.
///
/// The purity bounds are load-bearing, not conservative: with a
/// canonicalising operand, `And<A, B>::refine = B ∘ A` and the
/// weaker composition re-canonicalises with `A2`, whose output can
/// differ from `A`'s — `B2` then judges a value the source proof
/// never covered. The same gate protects the composition schemas
/// and derived strategies.
///
/// The nested `VALID` references force each operand edge's own side
/// condition at monomorphisation, so an invalid componentwise
/// widening stays a compile error:
///
/// ```compile_fail
/// use whittle_core::{And, Refined};
/// use whittle_core::primitive::{AtLeast, Within};
///
/// let r: Refined<i32, And<Within<10, 20>, AtLeast<15>>> =
///     Refined::try_new(18).unwrap();
/// // error[E0080]: Within widening requires the target range to
/// // contain the source range (60 > 20 is fine, but 12 > 10 is a
/// // floor RAISE on the left operand).
/// let _bad: Refined<i32, And<Within<12, 60>, AtLeast<10>>> = r.weaken();
/// ```
impl<A, B, A2, B2> Implies<crate::And<A2, B2>> for crate::And<A, B>
where
    A: Implies<A2> + crate::PureFilter,
    B: Implies<B2> + crate::PureFilter,
    A2: crate::PureFilter,
    B2: crate::PureFilter,
{
    // Tuple destructuring (rather than two statements) forces both
    // operand edges' side conditions without tripping the
    // path-statement lint.
    const VALID: () = {
        let ((), ()) = (<A as Implies<A2>>::VALID, <B as Implies<B2>>::VALID);
    };
}

/// Element-wise congruence: `AllItems<R>` implies `AllItems<W>` when
/// `R` implies `W` — no purity restriction.
///
/// # Contract discharge
///
/// 1. A vector is admitted by `AllItems<R>` when every element is
///    admitted by `R`; the operand edge's property 1 lifts pointwise.
/// 2. `AllItems<R>`'s carried vectors hold elements in
///    `range(R::refine)`, which the operand edge's property 2 places
///    inside `range(W::refine)`; a vector of `W`-range elements is
///    in `range(AllItems<W>::refine)`.
/// 3. `AllItems<W>`'s only observable behaviour is per-element
///    accept/reject plus the canonicalisation already covered by
///    property 2, inherited from the operand edge.
impl<R, W> Implies<crate::primitive::AllItems<W>> for crate::primitive::AllItems<R>
where
    R: Implies<W>,
{
    const VALID: () = <R as Implies<W>>::VALID;
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use crate::Refined;
    use crate::primitive::{
        AtLeast, AtMost, GreaterThan, LenBytes, LenChars, LenItems, LessThan, Within,
    };
    use crate::rule::Rule;
    use alloc::string::{String, ToString as _};
    use alloc::vec;

    // ─── Value preservation, one test per library edge. Each
    //      family impl is exercised under at least two distinct
    //      const instantiations (and, for the numeric edges, two
    //      carrier types) so every monomorphisation the suite
    //      relies on is compiled and run. ──────────────────────────

    #[test]
    fn weaken_within_to_containing_within_preserves_value() {
        let tight: Refined<i32, Within<10, 20>> = Refined::try_new(15).unwrap();
        let wide: Refined<i32, Within<0, 100>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 15);
    }

    #[test]
    fn weaken_within_to_within_second_instantiation() {
        // Distinct const arguments and a distinct carrier (`u8`).
        let tight: Refined<u8, Within<1, 5>> = Refined::try_new(5).unwrap();
        let wide: Refined<u8, Within<0, 10>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 5);
    }

    #[test]
    fn weaken_degenerate_family_edge_is_a_noop() {
        // The family impl's degenerate instantiation (source and
        // target parameters coincide) is trivially-valid
        // containment, not a declared self-edge; `weaken` is then
        // an identity conversion. Pins the irreflexivity reading in
        // the module docs.
        let r: Refined<i32, Within<10, 20>> = Refined::try_new(10).unwrap();
        let same: Refined<i32, Within<10, 20>> = r.weaken();
        assert_eq!(*same.as_inner(), 10);
    }

    // ─── Cross-family and congruence edges. ──────────────────────

    #[test]
    fn weaken_len_chars_floor_to_non_empty() {
        use crate::primitive::NonEmpty;
        let sized: Refined<String, LenChars<3, 8>> = Refined::try_new("abcd".to_string()).unwrap();
        let non_empty: Refined<String, NonEmpty> = sized.weaken();
        assert_eq!(non_empty.as_inner(), "abcd");
        // Extensional check: the weaker rule accepts the carried
        // value on a fresh run.
        assert!(<NonEmpty as Rule<String>>::accepts(
            non_empty.as_inner().clone()
        ));
    }

    #[test]
    fn weaken_len_bytes_floor_to_non_empty() {
        use crate::primitive::NonEmpty;
        let sized: Refined<String, LenBytes<1, 16>> = Refined::try_new("é".to_string()).unwrap();
        let non_empty: Refined<String, NonEmpty> = sized.weaken();
        assert_eq!(non_empty.as_inner(), "é");
    }

    #[test]
    fn weaken_and_congruence_componentwise() {
        use crate::And;
        // Both operands weaken along their own family edges; the
        // congruence impl forces both side conditions.
        let tight: Refined<i32, And<Within<10, 20>, AtLeast<15>>> = Refined::try_new(18).unwrap();
        let wide: Refined<i32, And<Within<0, 100>, AtLeast<10>>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 18);
        // Extensional check on the weaker composition.
        assert!(<And<Within<0, 100>, AtLeast<10>> as crate::Rule<i32>>::accepts(18));
    }

    #[test]
    fn weaken_and_congruence_string_operands() {
        use crate::And;
        // String-family conjunction: both operands are pure and
        // carry their own edges (LenChars family + cross-family
        // NonEmpty), so the conjunction weakens componentwise.
        let tight: Refined<String, And<LenChars<3, 8>, LenBytes<3, 32>>> =
            Refined::try_new("abcd".to_string()).unwrap();
        let wide: Refined<String, And<LenChars<1, 10>, LenBytes<1, 64>>> = tight.weaken();
        assert_eq!(wide.as_inner(), "abcd");
    }

    #[test]
    fn weaken_all_items_congruence_elementwise() {
        use crate::primitive::AllItems;
        let tight: Refined<alloc::vec::Vec<i32>, AllItems<Within<10, 20>>> =
            Refined::try_new(vec![10, 15, 20]).unwrap();
        let wide: Refined<alloc::vec::Vec<i32>, AllItems<Within<0, 100>>> = tight.weaken();
        assert_eq!(wide.as_inner(), &[10, 15, 20]);
    }

    #[test]
    fn weaken_within_to_at_least_projection() {
        // Boundary instantiation: target lower bound equals the
        // source lower bound (`C == A`).
        let tight: Refined<i32, Within<10, 20>> = Refined::try_new(10).unwrap();
        let lower: Refined<i32, AtLeast<10>> = tight.weaken();
        assert_eq!(*lower.as_inner(), 10);
    }

    #[test]
    fn weaken_within_to_at_least_second_instantiation() {
        let tight: Refined<u16, Within<50, 60>> = Refined::try_new(60).unwrap();
        let lower: Refined<u16, AtLeast<0>> = tight.weaken();
        assert_eq!(*lower.as_inner(), 60);
    }

    #[test]
    fn weaken_within_to_at_most_projection() {
        // Boundary instantiation: target upper bound equals the
        // source upper bound (`D == B`).
        let tight: Refined<i32, Within<10, 20>> = Refined::try_new(20).unwrap();
        let upper: Refined<i32, AtMost<20>> = tight.weaken();
        assert_eq!(*upper.as_inner(), 20);
    }

    #[test]
    fn weaken_within_to_at_most_second_instantiation() {
        let tight: Refined<i64, Within<-5, 5>> = Refined::try_new(-5).unwrap();
        let upper: Refined<i64, AtMost<100>> = tight.weaken();
        assert_eq!(*upper.as_inner(), -5);
    }

    #[test]
    fn weaken_at_least_to_lower_at_least_preserves_value() {
        let tight: Refined<i32, AtLeast<10>> = Refined::try_new(10).unwrap();
        let wide: Refined<i32, AtLeast<5>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 10);
    }

    #[test]
    fn weaken_at_least_to_at_least_second_instantiation() {
        let tight: Refined<i8, AtLeast<0>> = Refined::try_new(7).unwrap();
        let wide: Refined<i8, AtLeast<-3>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 7);
    }

    #[test]
    fn weaken_at_most_to_higher_at_most_preserves_value() {
        let tight: Refined<i32, AtMost<10>> = Refined::try_new(10).unwrap();
        let wide: Refined<i32, AtMost<20>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 10);
    }

    #[test]
    fn weaken_at_most_to_at_most_second_instantiation() {
        let tight: Refined<u32, AtMost<0>> = Refined::try_new(0).unwrap();
        let wide: Refined<u32, AtMost<5>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 0);
    }

    #[test]
    fn weaken_greater_than_to_lower_greater_than_preserves_value() {
        let tight: Refined<i32, GreaterThan<10>> = Refined::try_new(11).unwrap();
        let wide: Refined<i32, GreaterThan<5>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 11);
    }

    #[test]
    fn weaken_greater_than_to_greater_than_second_instantiation() {
        let tight: Refined<i64, GreaterThan<0>> = Refined::try_new(1).unwrap();
        let wide: Refined<i64, GreaterThan<-1>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 1);
    }

    #[test]
    fn weaken_less_than_to_higher_less_than_preserves_value() {
        let tight: Refined<i32, LessThan<10>> = Refined::try_new(9).unwrap();
        let wide: Refined<i32, LessThan<20>> = tight.weaken();
        assert_eq!(*wide.as_inner(), 9);
    }

    #[test]
    fn weaken_less_than_to_less_than_second_instantiation() {
        let tight: Refined<i16, LessThan<0>> = Refined::try_new(-1).unwrap();
        let wide: Refined<i16, LessThan<1>> = tight.weaken();
        assert_eq!(*wide.as_inner(), -1);
    }

    #[test]
    fn weaken_len_chars_to_containing_len_chars_preserves_value() {
        let tight: Refined<String, LenChars<1, 5>> = Refined::try_new("héllo".to_string()).unwrap();
        let wide: Refined<String, LenChars<0, 10>> = tight.weaken();
        assert_eq!(wide.as_inner(), "héllo");
    }

    #[test]
    fn weaken_len_chars_to_len_chars_second_instantiation() {
        let tight: Refined<String, LenChars<2, 2>> = Refined::try_new("ab".to_string()).unwrap();
        let wide: Refined<String, LenChars<1, 3>> = tight.weaken();
        assert_eq!(wide.as_inner(), "ab");
    }

    #[test]
    fn weaken_len_bytes_to_containing_len_bytes_preserves_value() {
        let tight: Refined<String, LenBytes<1, 5>> = Refined::try_new("hello".to_string()).unwrap();
        let wide: Refined<String, LenBytes<0, 10>> = tight.weaken();
        assert_eq!(wide.as_inner(), "hello");
    }

    #[test]
    fn weaken_len_bytes_to_len_bytes_second_instantiation() {
        let tight: Refined<String, LenBytes<3, 4>> = Refined::try_new("abcd".to_string()).unwrap();
        let wide: Refined<String, LenBytes<3, 8>> = tight.weaken();
        assert_eq!(wide.as_inner(), "abcd");
    }

    #[test]
    fn weaken_len_items_to_containing_len_items_preserves_value() {
        let tight: Refined<alloc::vec::Vec<i32>, LenItems<1, 3>> =
            Refined::try_new(vec![10, 20]).unwrap();
        let wide: Refined<alloc::vec::Vec<i32>, LenItems<0, 10>> = tight.weaken();
        assert_eq!(wide.as_inner(), &[10, 20]);
    }

    #[test]
    fn weaken_len_items_to_len_items_second_instantiation() {
        let tight: Refined<alloc::vec::Vec<u8>, LenItems<2, 2>> =
            Refined::try_new(vec![1, 2]).unwrap();
        let wide: Refined<alloc::vec::Vec<u8>, LenItems<0, 4>> = tight.weaken();
        assert_eq!(wide.as_inner(), &[1, 2]);
    }

    // ─── IDEA §5.14: "implication edges, where declared, preserve
    //      admissibility." For each library edge, generate through
    //      the STRONGER rule's `ArbitraryRule` strategy, weaken,
    //      and assert the WEAKER rule's `refine` accepts every
    //      sample (contract property 1, checked extensionally). ────

    #[cfg(feature = "proptest")]
    mod implication_preserves_admissibility {
        use crate::primitive::{
            AtLeast, AtMost, GreaterThan, LenBytes, LenChars, LenItems, LessThan, Within,
        };
        use crate::{Refined, Rule};
        use alloc::string::String;
        use alloc::vec::Vec;
        use proptest::arbitrary::any;

        proptest::proptest! {
            #[test]
            fn within_to_within(
                strong in any::<Refined<i32, Within<10, 20>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, Within<0, 100>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    Within::<0, 100>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn within_to_at_least(
                strong in any::<Refined<i32, Within<10, 20>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, AtLeast<10>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    AtLeast::<10>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn within_to_at_most(
                strong in any::<Refined<i32, Within<10, 20>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, AtMost<20>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    AtMost::<20>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn at_least_to_at_least(
                strong in any::<Refined<i32, AtLeast<10>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, AtLeast<5>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    AtLeast::<5>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn at_most_to_at_most(
                strong in any::<Refined<i32, AtMost<10>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, AtMost<20>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    AtMost::<20>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn greater_than_to_greater_than(
                strong in any::<Refined<i32, GreaterThan<10>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, GreaterThan<5>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    GreaterThan::<5>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn less_than_to_less_than(
                strong in any::<Refined<i32, LessThan<10>>>()
            ) {
                let value = *strong.as_inner();
                let weak: Refined<i32, LessThan<20>> = strong.weaken();
                proptest::prop_assert_eq!(*weak.as_inner(), value);
                proptest::prop_assert!(
                    LessThan::<20>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn len_chars_to_len_chars(
                strong in any::<Refined<String, LenChars<1, 5>>>()
            ) {
                let value = strong.as_inner().clone();
                let weak: Refined<String, LenChars<0, 10>> = strong.weaken();
                proptest::prop_assert_eq!(weak.as_inner(), &value);
                proptest::prop_assert!(
                    LenChars::<0, 10>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn len_bytes_to_len_bytes(
                strong in any::<Refined<String, LenBytes<1, 5>>>()
            ) {
                let value = strong.as_inner().clone();
                let weak: Refined<String, LenBytes<0, 10>> = strong.weaken();
                proptest::prop_assert_eq!(weak.as_inner(), &value);
                proptest::prop_assert!(
                    LenBytes::<0, 10>::accepts(weak.into_inner())
                );
            }

            #[test]
            fn len_items_to_len_items(
                strong in any::<Refined<Vec<u8>, LenItems<1, 3>>>()
            ) {
                let value = strong.as_inner().clone();
                let weak: Refined<Vec<u8>, LenItems<0, 10>> = strong.weaken();
                proptest::prop_assert_eq!(weak.as_inner(), &value);
                proptest::prop_assert!(
                    LenItems::<0, 10>::accepts(weak.into_inner())
                );
            }
        }
    }
}
