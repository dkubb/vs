//! String transformer rules.
//!
//! These adapters normalize the input *before* delegating to an inner
//! rule. The principle: a `Refined<String, Transformer<R>>` stores the
//! canonical form, not the input the user passed. `try_new("ABC")` and
//! `try_new("abc")` produce equal `Refined` values when wrapped in
//! `AsciiLowercase<R>`, because the carrier is normalized first.
//!
//! Tradeoff: silently rewriting input is a different semantic from
//! validation-only. Use these adapters only when canonical form is
//! actually part of the contract (e.g., hex hashes, hostnames, IANA
//! tokens). For invariants where the input form should be preserved
//! verbatim, use the validation-only rules directly.

use alloc::string::{String, ToString};
use core::marker::PhantomData;

#[cfg(feature = "proptest")]
use crate::rule::ArbitraryRule;
use crate::rule::{PureFilter, Rule};
use crate::schema::{Morphism, Schema, SchemaRule};

/// Marker: rules that admit a value `v` also admit `v.trim()`.
///
/// Required for `Trim<R>: ArbitraryRule<String>` — the strategy
/// generates an `R`-admissible value and applies `.trim()`; if `R` is
/// not stable under trimming, the trimmed value may not satisfy `R`
/// and the blanket `Arbitrary` impl's `expect` would panic. Custom
/// rule authors implement this only when the rule's admissible region
/// is invariant under `str::trim`.
///
/// # Adding a `StableUnder*` marker
///
/// New transformer kernels (`StableUnderNfcNormalize`,
/// `StableUnderPercentEncode`, ...) follow the same recipe. Audit
/// each candidate impl with these four steps:
///
/// 1. State the morphism `f: T -> T` that the transformer applies
///    inside its `Rule::refine` body (e.g., `str::trim`,
///    `str::to_ascii_lowercase`, `str::nfc`).
/// 2. For every value `v` admitted by `R::refine`, prove that
///    `R::refine(f(v))` is also `Ok`. Cite the proof in the impl
///    site (comment or doctest) so reviewers can replay it.
/// 3. Implement the marker only when the proof obligation holds for
///    EVERY admissible `v`, not only for strategy-emitted `v`. The
///    transformer's `try_new` runs on arbitrary user input, not
///    only on strategy output — a marker that holds "in practice"
///    but not "in general" is unsound.
/// 4. For composed rules (`And<A, B>`, `Or<A, B>`), the marker
///    propagates: `And<A, B>: StableUnder*` iff both operands are.
///    The kernel provides the blanket impls, so authors of new
///    primitive rules only need to discharge step 2 per-rule.
///
/// Soundness failure is detected at proptest time: the blanket
/// `Arbitrary for Refined<T, R>` impl panics with a `type_name`
/// diagnostic when a strategy emits an inadmissible value, so a
/// missed audit step surfaces as a localised panic rather than a
/// silently dropped sample.
pub trait StableUnderTrim {}

/// Marker: rules that admit a value `v` also admit
/// `v.to_ascii_lowercase()`.
///
/// Required for `AsciiLowercase<R>: ArbitraryRule<String>`. Custom
/// rule authors implement this only when the rule's admissible
/// region is invariant under ASCII case-lowering — i.e. the rule's
/// alphabet is closed under `char::to_ascii_lowercase`. See
/// `StableUnderTrim` for the marker-trait audit recipe.
pub trait StableUnderAsciiLowercase {}

/// Marker: rules that admit a value `v` also admit
/// `v.to_ascii_uppercase()`.
///
/// Required for `AsciiUppercase<R>: ArbitraryRule<String>`. Custom
/// rule authors implement this only when the rule's admissible
/// region is invariant under ASCII case-raising — i.e. the rule's
/// alphabet is closed under `char::to_ascii_uppercase`. See
/// `StableUnderTrim` for the marker-trait audit recipe.
pub trait StableUnderAsciiUppercase {}

/// Lowercase ASCII letters in `raw` and delegate to `R`.
///
/// The stored carrier is the lowercased form. Two inputs that differ
/// only in ASCII case produce equal `Refined` values when wrapped in
/// `AsciiLowercase<R>`. Non-ASCII characters pass through unchanged
/// (this is `String::to_ascii_lowercase`'s contract; full Unicode
/// case folding is out of scope).
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "hex")] {
/// use whittle_core::Refined;
/// use whittle_core::primitive::HexFixedAny;
/// use whittle_core::transform::AsciiLowercase;
///
/// // Admit any case, store lowercase.
/// let mixed = Refined::<String, AsciiLowercase<HexFixedAny<4>>>::try_new(
///     "ABcd".to_string(),
/// ).unwrap();
/// assert_eq!(mixed.as_inner(), "abcd");
///
/// // Same canonical form regardless of input case.
/// let lower = Refined::<String, AsciiLowercase<HexFixedAny<4>>>::try_new(
///     "abcd".to_string(),
/// ).unwrap();
/// assert_eq!(mixed.as_inner(), lower.as_inner());
///
/// // The inner rule still rejects: lowercasing `"GHIJ"` yields
/// // `"ghij"`, which is not hex.
/// let err = Refined::<String, AsciiLowercase<HexFixedAny<4>>>::try_new(
///     "GHIJ".to_string(),
/// );
/// err.unwrap_err();
/// # }
/// ```
pub struct AsciiLowercase<R>(PhantomData<fn() -> R>);

/// Uppercase ASCII letters in `raw` and delegate to `R`.
///
/// Symmetric counterpart to `AsciiLowercase`. Use when the canonical
/// form is uppercase (e.g., uppercase hex hashes in some APIs, IANA
/// language subtags rendered in uppercase).
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "hex")] {
/// use whittle_core::Refined;
/// use whittle_core::primitive::HexFixedAny;
/// use whittle_core::transform::AsciiUppercase;
///
/// // Admit any case, store uppercase.
/// let mixed = Refined::<String, AsciiUppercase<HexFixedAny<4>>>::try_new(
///     "ABcd".to_string(),
/// ).unwrap();
/// assert_eq!(mixed.as_inner(), "ABCD");
///
/// // Inner rule still rejects non-hex input post-transform.
/// let err = Refined::<String, AsciiUppercase<HexFixedAny<4>>>::try_new(
///     "ghij".to_string(),
/// );
/// err.unwrap_err();
/// # }
/// ```
pub struct AsciiUppercase<R>(PhantomData<fn() -> R>);

/// Trim leading and trailing whitespace from `raw` and delegate to `R`.
///
/// "Whitespace" is `char::is_whitespace` — the Unicode whitespace
/// definition `str::trim` uses. Composes with other transformers
/// (`Trim<AsciiLowercase<...>>`) and with validation rules (e.g.,
/// `Trim<NonEmpty>` to reject inputs that are empty *after* trimming).
///
/// # Examples
///
/// ```
/// use whittle_core::Refined;
/// use whittle_core::primitive::NonEmpty;
/// use whittle_core::transform::Trim;
///
/// // Admit padded input, store the trimmed form.
/// let padded = Refined::<String, Trim<NonEmpty>>::try_new(
///     "  hello  ".to_string(),
/// ).unwrap();
/// assert_eq!(padded.as_inner(), "hello");
///
/// // Reject input that is empty after trimming.
/// let blank = Refined::<String, Trim<NonEmpty>>::try_new(
///     "   ".to_string(),
/// );
/// blank.unwrap_err();
/// ```
pub struct Trim<R>(PhantomData<fn() -> R>);

impl<R> Rule<String> for AsciiLowercase<R>
where
    R: Rule<String>,
{
    type Error = R::Error;

    #[inline]
    fn refine(raw: String) -> Result<String, Self::Error> {
        // `String::to_ascii_lowercase` allocates a fresh String; for
        // input that is already lowercase the carrier still goes
        // through one allocation. If profile-driven evidence shows
        // this matters, switch to `make_ascii_lowercase` (in-place).
        R::refine(raw.to_ascii_lowercase())
    }
}

impl<R> Rule<String> for AsciiUppercase<R>
where
    R: Rule<String>,
{
    type Error = R::Error;

    #[inline]
    fn refine(raw: String) -> Result<String, Self::Error> {
        R::refine(raw.to_ascii_uppercase())
    }
}

impl<R> Rule<String> for Trim<R>
where
    R: Rule<String>,
{
    type Error = R::Error;

    #[inline]
    fn refine(raw: String) -> Result<String, Self::Error> {
        // `str::trim` returns a borrow; allocate a fresh String so
        // the carrier is owned. Avoiding allocation here would
        // require either reusing `raw`'s buffer (drains/copies) or
        // a non-`String` carrier — out of scope for the transformer.
        R::refine(raw.trim().to_string())
    }
}

// ─── `SchemaRule` impls. ──────────────────────────────────────────
//
// Each transformer's schema is a `Canonicalized` node over the inner
// rule's schema. SOUNDNESS (⟦schema()⟧ = range(refine), where the
// node denotes the morphism's fixed points within the inner set):
//
// With `R: PureFilter` (refine is the identity on admissible input),
// `Transformer<R>::refine = R::refine ∘ m` has
// `range = { m(x) | m(x) ∈ C(R) } = Fix(m) ∩ C(R)`: every output is
// a morphism image (hence a fixed point — m is idempotent) the inner
// rule admitted unchanged, and every admissible fixed point is its
// own preimage. That is EXACTLY the `Canonicalized` denotation, so
// the schema is sound with no approximation. Without the purity
// bound the inner rule could move values after the morphism and the
// fixed-point algebra would stop describing the carried set — such
// compositions have no schema (absence-of-impl over a wrong impl).
//
// The matching `StableUnder*` marker is also required: it proves the
// morphism maps the inner rule's admitted set INTO the carried set
// (`m(C(R)) ⊆ Fix(m) ∩ C(R)`), so a non-empty inner set cannot pair
// with an EMPTY carried set — empty admitted sets stay
// unrepresentable, the invariant every schema constructor upholds —
// and it keeps the schema's vocabulary aligned with the
// `ArbitraryRule` impls, which carry the same bound.

impl<R> SchemaRule<String> for AsciiLowercase<R>
where
    R: SchemaRule<String> + PureFilter + StableUnderAsciiLowercase,
{
    #[inline]
    fn schema() -> Schema {
        Schema::canonicalized(Morphism::AsciiLowercase, R::schema())
    }
}

impl<R> SchemaRule<String> for AsciiUppercase<R>
where
    R: SchemaRule<String> + PureFilter + StableUnderAsciiUppercase,
{
    #[inline]
    fn schema() -> Schema {
        Schema::canonicalized(Morphism::AsciiUppercase, R::schema())
    }
}

impl<R> SchemaRule<String> for Trim<R>
where
    R: SchemaRule<String> + PureFilter + StableUnderTrim,
{
    #[inline]
    fn schema() -> Schema {
        Schema::canonicalized(Morphism::Trim, R::schema())
    }
}

// ─── Serde `DeserializeRule` impls: default parse-then-refine.
//      Transformers carry `String`, which serde delivers whole, so
//      there is nothing to stream — the canonicalising `refine`
//      needs the complete value anyway. ────────────────────────────

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[R] DeserializeRule<String> for AsciiLowercase<R>
    where [R: Rule<String>]
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[R] DeserializeRule<String> for AsciiUppercase<R>
    where [R: Rule<String>]
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[R] DeserializeRule<String> for Trim<R>
    where [R: Rule<String>]
}

// ─── `ArbitraryRule` impls. ───────────────────────────────────────
//
// Each transformer is implemented as `R::arbitrary_strategy()`
// composed with the transformer's normalisation step. The stored
// carrier is always the post-transform canonical form — the same
// guarantee `Rule::refine` makes.

#[cfg(feature = "proptest")]
#[expect(
    clippy::needless_pass_by_value,
    reason = "matches `prop_map`'s `Fn(Self::Value) -> Out` signature"
)]
fn ascii_lowercase_string(raw: String) -> String {
    raw.to_ascii_lowercase()
}

#[cfg(feature = "proptest")]
#[expect(
    clippy::needless_pass_by_value,
    reason = "matches `prop_map`'s `Fn(Self::Value) -> Out` signature"
)]
fn ascii_uppercase_string(raw: String) -> String {
    raw.to_ascii_uppercase()
}

#[cfg(feature = "proptest")]
#[expect(
    clippy::needless_pass_by_value,
    reason = "matches `prop_map`'s `Fn(Self::Value) -> Out` signature"
)]
fn trim_to_owned(raw: String) -> String {
    raw.trim().to_string()
}

#[cfg(feature = "proptest")]
impl<R> ArbitraryRule<String> for AsciiLowercase<R>
where
    R: ArbitraryRule<String> + StableUnderAsciiLowercase,
{
    type Strategy = proptest::strategy::BoxedStrategy<String>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        R::arbitrary_strategy()
            .prop_map(ascii_lowercase_string)
            .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<R> ArbitraryRule<String> for AsciiUppercase<R>
where
    R: ArbitraryRule<String> + StableUnderAsciiUppercase,
{
    type Strategy = proptest::strategy::BoxedStrategy<String>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        R::arbitrary_strategy()
            .prop_map(ascii_uppercase_string)
            .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<R> ArbitraryRule<String> for Trim<R>
where
    R: ArbitraryRule<String> + StableUnderTrim,
{
    // Contract: `R`'s strategy must yield strings whose trimmed
    // form is still admissible under `R::refine` (the inner rule
    // sees the trimmed string). The `StableUnderTrim` bound encodes
    // this requirement — rules implement it only when their
    // admissible region is invariant under `str::trim`.
    type Strategy = proptest::strategy::BoxedStrategy<String>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        R::arbitrary_strategy().prop_map(trim_to_owned).boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::{String, ToString};

    use super::Trim;
    use crate::primitive::NonEmpty;
    use crate::rule::Refined;

    #[cfg(feature = "hex")]
    use super::{AsciiLowercase, AsciiUppercase};
    #[cfg(feature = "hex")]
    use crate::primitive::{HexFixedAny, HexFixedLower, StringError};

    // ─── AsciiLowercase normalize + admit (hex feature). ─────────

    #[cfg(feature = "hex")]
    #[test]
    fn ascii_lowercase_normalizes_and_admits() {
        // Wrap a case-insensitive rule. The stored carrier must be
        // the lowercased form, not the input the user passed.
        let r: Refined<String, AsciiLowercase<HexFixedAny<4>>> =
            Refined::try_new("ABcd".to_string()).unwrap();
        assert_eq!(r.as_inner(), "abcd");
    }

    #[cfg(feature = "hex")]
    #[test]
    fn ascii_lowercase_idempotent() {
        // Already lowercase under a strict-lowercase inner rule:
        // admit unchanged.
        let r: Refined<String, AsciiLowercase<HexFixedLower<4>>> =
            Refined::try_new("abcd".to_string()).unwrap();
        assert_eq!(r.as_inner(), "abcd");
    }

    #[cfg(feature = "hex")]
    #[test]
    fn ascii_lowercase_rejects_after_normalize() {
        // Lowercase first, then validate against a strict-lowercase
        // hex rule. `"GHIJ"` lowercases to `"ghij"`, still not hex,
        // so the inner rule's `BadChar` surfaces.
        let bad: Result<Refined<String, AsciiLowercase<HexFixedLower<4>>>, _> =
            Refined::try_new("GHIJ".to_string());
        assert_eq!(bad.unwrap_err(), StringError::BadChar { offset: 0 });
    }

    // ─── AsciiUppercase normalize + admit. ───────────────────────

    #[cfg(feature = "hex")]
    #[test]
    fn ascii_uppercase_normalizes_and_admits() {
        let r: Refined<String, AsciiUppercase<HexFixedAny<4>>> =
            Refined::try_new("ABcd".to_string()).unwrap();
        assert_eq!(r.as_inner(), "ABCD");
    }

    #[cfg(feature = "hex")]
    #[test]
    fn ascii_uppercase_rejects_after_normalize() {
        // Uppercasing `"ghij"` produces `"GHIJ"`, still not hex.
        let bad: Result<Refined<String, AsciiUppercase<HexFixedAny<4>>>, _> =
            Refined::try_new("ghij".to_string());
        assert_eq!(bad.unwrap_err(), StringError::BadChar { offset: 0 });
    }

    // ─── Trim normalize + admit / reject. ────────────────────────

    #[test]
    fn trim_removes_whitespace() {
        let r: Refined<String, Trim<NonEmpty>> = Refined::try_new("  hello  ".to_string()).unwrap();
        assert_eq!(r.as_inner(), "hello");
    }

    #[test]
    fn trim_then_validate_rejects_empty_after_trim() {
        // Only whitespace: empty after trimming, so `NonEmpty`
        // rejects the canonical form.
        let bad: Result<Refined<String, Trim<NonEmpty>>, _> = Refined::try_new("   ".to_string());
        bad.unwrap_err();
    }

    #[test]
    fn trim_admits_already_trimmed() {
        // Per-monomorphization Ok path for `Trim<NonEmpty>` that
        // does not involve any leading/trailing whitespace.
        let r: Refined<String, Trim<NonEmpty>> = Refined::try_new("hello".to_string()).unwrap();
        assert_eq!(r.as_inner(), "hello");
    }

    // ─── Transformers compose. ───────────────────────────────────

    #[cfg(feature = "hex")]
    #[test]
    fn transformers_compose() {
        // Outer transformer runs first: `Trim` strips whitespace,
        // then `AsciiLowercase` lowercases, then `HexFixedAny<4>`
        // validates.
        let r: Refined<String, Trim<AsciiLowercase<HexFixedAny<4>>>> =
            Refined::try_new("  ABCD  ".to_string()).unwrap();
        assert_eq!(r.as_inner(), "abcd");
    }

    // ─── `SchemaRule`: Canonicalized over the inner schema. ──────

    /// Each transformer records its morphism over the inner rule's
    /// schema — the carried set is the morphism's fixed points
    /// within it, which the membership asserts below sample on both
    /// sides of the fixed-point gate.
    #[test]
    fn transformer_schemas_are_canonicalized_nodes() {
        use super::{AsciiLowercase, AsciiUppercase};
        use crate::primitive::{AsciiAlphanumeric, EachChar};
        use crate::schema::{Morphism, Schema, SchemaRule};

        type Alnum = EachChar<AsciiAlphanumeric>;
        let trimmed = <Trim<Alnum> as SchemaRule<String>>::schema();
        assert_eq!(
            trimmed,
            Schema::canonicalized(Morphism::Trim, <Alnum as SchemaRule<String>>::schema()),
        );
        assert_eq!(trimmed.string_membership("abc"), Some(true));
        assert_eq!(trimmed.string_membership(" abc"), Some(false));

        let lowered = <AsciiLowercase<Alnum> as SchemaRule<String>>::schema();
        assert_eq!(
            lowered,
            Schema::canonicalized(
                Morphism::AsciiLowercase,
                <Alnum as SchemaRule<String>>::schema(),
            ),
        );
        assert_eq!(lowered.string_membership("abc"), Some(true));
        assert_eq!(lowered.string_membership("aBc"), Some(false));

        let raised = <AsciiUppercase<Alnum> as SchemaRule<String>>::schema();
        assert_eq!(
            raised,
            Schema::canonicalized(
                Morphism::AsciiUppercase,
                <Alnum as SchemaRule<String>>::schema(),
            ),
        );
        assert_eq!(raised.string_membership("ABC"), Some(true));
        assert_eq!(raised.string_membership("AbC"), Some(false));
    }

    /// The carried-set oracle over canonicalising rules: every
    /// derived boundary verdict matches refine's carried output, and
    /// every strategy sample is a fixed-point member.
    #[cfg(feature = "proptest")]
    #[test]
    fn transformer_schema_cross_checks() {
        use super::{AsciiLowercase, AsciiUppercase};
        use crate::primitive::{AsciiAlphanumeric, EachChar};
        use crate::testing::prop_string_schema_cross_check;

        prop_string_schema_cross_check::<Trim<EachChar<AsciiAlphanumeric>>>();
        prop_string_schema_cross_check::<AsciiLowercase<EachChar<AsciiAlphanumeric>>>();
        prop_string_schema_cross_check::<AsciiUppercase<EachChar<AsciiAlphanumeric>>>();
    }

    #[cfg(all(feature = "proptest", feature = "hex"))]
    #[test]
    fn transformer_schema_cross_checks_hex() {
        use crate::testing::prop_string_schema_cross_check;

        prop_string_schema_cross_check::<AsciiLowercase<HexFixedLower<4>>>();
        prop_string_schema_cross_check::<AsciiUppercase<HexFixedAny<4>>>();
    }

    // ─── Proptest: stored carrier must be canonical. ─────────────

    #[cfg(all(feature = "proptest", feature = "hex"))]
    proptest::proptest! {
        /// The post-transform invariant: every value stored in
        /// `Refined<String, AsciiLowercase<HexFixedAny<2>>>` must
        /// already be in its canonical form — equal to its own
        /// ASCII-lowercase. The strategy emits values directly
        /// through the transformer's `ArbitraryRule` impl, so the
        /// stored carrier is canonical by construction.
        #[test]
        fn ascii_lowercase_arbitrary_is_canonical(
            value in proptest::arbitrary::any::<
                Refined<String, AsciiLowercase<HexFixedAny<2>>>,
            >()
        ) {
            proptest::prop_assert_eq!(
                value.as_inner(),
                &value.as_inner().to_ascii_lowercase(),
            );
        }

        #[test]
        fn ascii_uppercase_arbitrary_is_canonical(
            value in proptest::arbitrary::any::<
                Refined<String, AsciiUppercase<HexFixedAny<2>>>,
            >()
        ) {
            proptest::prop_assert_eq!(
                value.as_inner(),
                &value.as_inner().to_ascii_uppercase(),
            );
        }
    }

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        /// `Trim<EachChar<AsciiAlphanumeric>>`'s `ArbitraryRule`
        /// impl trims the inner strategy's output. The inner
        /// strategy emits ASCII-alphanumeric content, which has no
        /// whitespace, so trimming is a no-op and the trimmed
        /// string is still admissible under the inner rule. Every
        /// emitted value must be trim-equal to itself.
        ///
        /// `Trim<NonEmpty>` has no strategy to test: `NonEmpty` does
        /// not implement `StableUnderTrim` (its strategy could emit
        /// whitespace-only strings, which trim to empty and fail the
        /// inner rule), so `Trim<NonEmpty>: ArbitraryRule` is a
        /// compile error — the type system forbids the hazardous
        /// configuration rather than leaving it untested.
        #[test]
        fn trim_arbitrary_is_canonical(
            value in proptest::arbitrary::any::<
                Refined<
                    String,
                    Trim<crate::primitive::EachChar<crate::primitive::AsciiAlphanumeric>>,
                >,
            >()
        ) {
            proptest::prop_assert_eq!(value.as_inner(), value.as_inner().trim());
        }
    }
}
