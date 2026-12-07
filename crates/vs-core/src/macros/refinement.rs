//! Layer 3 dual-target declarative `refinement!` macro (`ARC-L3-01`,
//! `VS-ID-03`, `VS-CORE-02`, `VS-CORE-05`, `VS-VERUS-03`, `VS-VERUS-04`,
//! `VS-VERUS-05`, `VS-API-02`, `VS-API-03`).
//!
//! Generates a sealed `#[repr(transparent)]` domain newtype wrapping
//! [`crate::kernel::Refined<Inner, Rule>`] with:
//!
//! - **Two-tier Verus specifications (`VS-VERUS-03`)**:
//!   - **Tier 1 (flat declarative TT-matched specs)**: unfolds explicit
//!     built-in rule syntax (`Within`, `AtLeast`, `AtMost`, `GreaterThan`,
//!     `LessThan`, `EqualTo`, `Not`, `Xor`, `IndexBelow`, `LenChars`,
//!     `LenBytes`, `NonEmpty`, `EachChar`, `FirstChar`, `Trim`,
//!     `AsciiLowercase`, `AsciiUppercase`, `LenItems`, `And`, `Or`, `All`,
//!     `Any`, `AndLift`, `AllLift`, handling nested `>>` / `>>>` generic closes)
//!     into flat `spec_admits`, `spec_canon`, and `spec_carried` functions
//!     proved equivalent to `<Rule as SpecRule<Inner>>`, plus a pure spec-level
//!     `broadcast proof fn lemma_carried_derived` for all-ASCII string rules.
//!   - **Tier 2 (trait-projected fallback)**: handles opaque aliases (such as
//!     `Positive`, `NonZero`, `BoundedLine<80>`) and custom user rules (such as
//!     `Filter<CustomCheck>`) by projecting `<Rule as SpecRule<Inner>>` with
//!     explicit `lemma_wf` and `lemma_reveal_spec` helpers.
//! - **Exact biconditional `try_new` and proof-carrying error mapping
//!   (`VS-VERUS-05`)**: optional `error Source => EVis DomainError { ... }`
//!   block generates the domain error enum, `Display`, `core::error::Error`,
//!   `Model`, `StableModel`, and [`crate::kernel::VerifiedErrorMapper`] routing
//!   residual `unreachable` arms through Layer 0's audited
//!   [`crate::kernel::unwrap_proved_some`] so Verus proves every declared
//!   residual variant genuinely dead while rejecting `_` catch-alls at compile
//!   time.
//! - **Cross-module `weaken` and `try_weaken` bridges (`VS-API-02`)**:
//!   zero-check weakening through `Target::from_refined(self.0.weaken())` for
//!   sealed [`crate::kernel::Implies`] edges and re-validating `try_weaken`
//!   through `Target::try_new(self.into_inner())` for custom rules, without
//!   naming or accessing the target's private field or rule.
//! - **Hygienic `vstd` expansion and feature dispatch (`ARC-STRAT-01`)**:
//!   references Verus items through `$crate::__vstd` and forwards optional
//!   `serde` / `proptest` impls through `$crate::__vs_emit_serde!` and
//!   `$crate::__vs_emit_proptest!`.

/// Define a sealed, dual-target refined domain newtype wrapping
/// [`crate::kernel::Refined<Inner, Rule>`] (`ARC-L3-01`, `VS-API-03`).
///
/// # Simple form
///
/// ```
/// use vs_core::primitive::{NonEmpty, Within};
/// use vs_core::refinement;
///
/// refinement! {
///     /// Non-empty display name.
///     #[derive(Debug, Clone, PartialEq, Eq, Hash)]
///     pub UserName: String, NonEmpty;
///     impl Display;
///     impl TryFrom<&str>;
///     verified(Clone, Eq, Ord);
/// }
///
/// let name = UserName::try_from("Ada").unwrap();
/// assert_eq!(name.as_inner(), "Ada");
/// assert_eq!(name.to_string(), "Ada");
/// assert!(UserName::try_new(String::new()).is_err());
///
/// refinement! {
///     /// TCP port in `1..=65535` with `const fn try_new`.
///     #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
///     pub Port: u16, Within<1, 65535>;
///     const try_new;
///     verified(Clone, Eq, Ord);
/// }
///
/// const HTTP: Port = match Port::try_new(80) {
///     Ok(p) => p,
///     Err(_) => panic!("valid port"),
/// };
/// assert_eq!(*HTTP.as_inner(), 80);
/// assert!(Port::try_new(0).is_err());
/// ```
///
/// # Error-block form
///
/// ```
/// use vs_core::primitive::{AsciiAlphanumeric, EachChar, LenChars, StringError};
/// use vs_core::{And, refinement};
///
/// refinement! {
///     /// 3..=8 ASCII alphanumeric flight code.
///     #[derive(Debug, Clone, PartialEq, Eq, Hash)]
///     pub FlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;
///     impl Display;
///
///     /// Domain error returned by [`FlightCode::try_new`].
///     #[derive(Clone, Copy)]
///     error StringError => pub FlightCodeError {
///         /// Length outside `3..=8`.
///         StringError::CharCountOutOfRange { actual } => Length {
///             /// Observed character count.
///             actual: usize,
///         }: "flight code length {actual} not in 3..=8",
///         /// Non-alphanumeric character.
///         StringError::BadChar { offset } => BadChar {
///             /// Offending UTF-8 byte offset.
///             offset: usize,
///         }: "flight code character at byte offset {offset} is not ASCII alphanumeric",
///         unreachable StringError::ByteLenOutOfRange { .. }
///             | StringError::Empty
///             | StringError::BadFirstChar
///             | StringError::BadHexLength { .. },
///     }
/// }
///
/// let code = FlightCode::try_new("BA2490".to_string()).unwrap();
/// assert_eq!(code.as_inner(), "BA2490");
/// assert_eq!(
///     FlightCode::try_new("AB".to_string()).unwrap_err(),
///     FlightCodeError::Length { actual: 2 },
/// );
/// assert_eq!(
///     FlightCode::try_new("BA 490".to_string()).unwrap_err(),
///     FlightCodeError::BadChar { offset: 2 },
/// );
/// ```
///
/// # Cross-module `weaken`
///
/// ```
/// mod wide {
///     use vs_core::primitive::NonEmpty;
///     use vs_core::refinement;
///
///     refinement! {
///         /// Any non-empty text.
///         #[derive(Debug, Clone, PartialEq, Eq)]
///         pub NonEmptyText: String, NonEmpty;
///     }
/// }
///
/// mod narrow {
///     use vs_core::primitive::LenChars;
///     use vs_core::refinement;
///
///     refinement! {
///         /// Short non-empty label (`1..=16` chars).
///         #[derive(Debug, Clone, PartialEq, Eq)]
///         pub ShortLabel: String, LenChars<1, 16>;
///         weaken => super::wide::NonEmptyText;
///     }
/// }
///
/// fn main() {
///     let label = narrow::ShortLabel::try_new("ok".to_string()).unwrap();
///     let text: wide::NonEmptyText = label.weaken();
///     assert_eq!(text.as_inner(), "ok");
/// }
/// ```
///
/// # Compile-time safety gates
///
/// The inner `Refined` field is private outside the declaring module:
///
/// ```compile_fail
/// mod domain {
///     vs_core::refinement! {
///         /// Non-empty name.
///         #[derive(Debug)]
///         pub Name: String, vs_core::primitive::NonEmpty;
///     }
/// }
///
/// let _bypass = domain::Name(todo!());
/// ```
///
/// A bare `_` catch-all in `unreachable` is rejected at expansion time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected wildcard residual.
///     #[derive(Debug)]
///     pub Wild: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable _,
///     }
/// }
/// ```
///
/// A `_` catch-all hidden inside an `|`-separated residual list is also
/// rejected at expansion time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected nested wildcard residual.
///     #[derive(Debug)]
///     pub WildOr: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildOrError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable StringError::BadFirstChar | _,
///     }
/// }
/// ```
///
/// A parenthesized `_` catch-all in `unreachable` is rejected at expansion
/// time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected parenthesized wildcard residual.
///     #[derive(Debug)]
///     pub WildParen: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildParenError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable (_),
///     }
/// }
/// ```
///
/// A `_` catch-all inside a parenthesized or-pattern is rejected at expansion
/// time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected parenthesized or-pattern wildcard residual.
///     #[derive(Debug)]
///     pub WildParenOr: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildParenOrError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable (StringError::BadChar { .. } | _),
///     }
/// }
/// ```
///
/// A `_` catch-all inside multiply nested parentheses is rejected at expansion
/// time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected deeply nested wildcard residual (`_ | ...`).
///     #[derive(Debug)]
///     pub WildDeepParenLeft: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildDeepParenLeftError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable ((_ | StringError::BadChar { .. })),
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected deeply nested wildcard residual (`... | _`).
///     #[derive(Debug)]
///     pub WildDeepParenRight: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildDeepParenRightError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable ((StringError::BadChar { .. } | _)),
///     }
/// }
/// ```
///
/// A leading-`|` wildcard inside parentheses is rejected at expansion time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected leading-pipe parenthesized wildcard residual.
///     #[derive(Debug)]
///     pub WildLeadingPipeParen: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildLeadingPipeParenError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable (| _),
///     }
/// }
/// ```
///
/// A wildcard in a later parenthesized alternative is rejected at expansion
/// time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected trailing parenthesized wildcard residual.
///     #[derive(Debug)]
///     pub WildLaterParen: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildLaterParenError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable (StringError::BadFirstChar) | (_),
///     }
/// }
/// ```
///
/// An `@`-bound `_` catch-all is rejected at expansion time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected at-bound wildcard residual.
///     #[derive(Debug)]
///     pub WildAt: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildAtError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable err @ _,
///     }
/// }
/// ```
///
/// An `@`-bound parenthesized or-pattern containing `_` is rejected at
/// expansion time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected at-bound parenthesized wildcard residual.
///     #[derive(Debug)]
///     pub WildAtParenOr: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildAtParenOrError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable err @ (StringError::BadChar { .. } | _),
///     }
/// }
/// ```
///
/// `ref` and `mut` `@`-bound wildcards (and bare `ref`/`mut` catch-all
/// bindings) are rejected at expansion time:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected `ref` at-bound wildcard residual.
///     #[derive(Debug)]
///     pub WildRefAt: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildRefAtError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable ref err @ (StringError::BadChar { .. } | _),
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected `mut` at-bound wildcard residual.
///     #[derive(Debug)]
///     pub WildMutAt: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildMutAtError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable mut err @ (StringError::BadChar { .. } | _),
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected bare `ref` catch-all residual.
///     #[derive(Debug)]
///     pub WildRefBind: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildRefBindError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable ref _err,
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected bare `mut` catch-all residual.
///     #[derive(Debug)]
///     pub WildMutBind: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildMutBindError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable mut _err,
///     }
/// }
/// ```
///
/// Bare identifier catch-all bindings (including parenthesized or `@`-bound
/// forms) are rejected at expansion time; residual variants must be qualified:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected bare identifier catch-all residual.
///     #[derive(Debug)]
///     pub WildIdent: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildIdentError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable _err,
///     }
/// }
/// ```
///
/// Array and slice catch-alls (such as `[..]` and `[_, _]` on `Or`/`Any`
/// disjunction errors) are rejected at expansion time:
///
/// ```compile_fail
/// use vs_core::composition::Or;
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected `[..]` array catch-all residual.
///     #[derive(Debug)]
///     pub WildArrayRest: String, Or<NonEmpty, NonEmpty>;
///
///     /// Error enum.
///     error [StringError; 2] => pub WildArrayRestError {
///         /// Both branches reported empty.
///         [StringError::Empty, StringError::Empty] => BothEmpty: "empty",
///         unreachable [..],
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::composition::Or;
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Rejected `[_, _]` array catch-all residual.
///     #[derive(Debug)]
///     pub WildArrayElems: String, Or<NonEmpty, NonEmpty>;
///
///     /// Error enum.
///     error [StringError; 2] => pub WildArrayElemsError {
///         /// Both branches reported empty.
///         [StringError::Empty, StringError::Empty] => BothEmpty: "empty",
///         unreachable [_, _],
///     }
/// }
/// ```
///
/// Tuple catch-alls (such as `(_, _)` and `(..)`) are rejected at expansion
/// time:
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter};
/// use vs_core::primitive::StringError;
///
/// struct PairCheck;
/// impl Check<String> for PairCheck {
///     type Error = (StringError, StringError);
///     fn check(v: &String) -> Result<(), (StringError, StringError)> {
///         if v.is_empty() {
///             Err((StringError::Empty, StringError::Empty))
///         } else {
///             Ok(())
///         }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `(_, _)` tuple catch-all residual.
///     #[derive(Debug)]
///     pub WildTuple: String, Filter<PairCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error (StringError, StringError) => pub WildTupleError {
///         /// Both sides empty.
///         (StringError::Empty, StringError::Empty) => BothEmpty: "empty",
///         unreachable (_, _),
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter};
/// use vs_core::primitive::StringError;
///
/// struct PairRestCheck;
/// impl Check<String> for PairRestCheck {
///     type Error = (StringError, StringError);
///     fn check(v: &String) -> Result<(), (StringError, StringError)> {
///         if v.is_empty() {
///             Err((StringError::Empty, StringError::Empty))
///         } else {
///             Ok(())
///         }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `(..)` tuple catch-all residual.
///     #[derive(Debug)]
///     pub WildTupleRest: String, Filter<PairRestCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error (StringError, StringError) => pub WildTupleRestError {
///         /// Both sides empty.
///         (StringError::Empty, StringError::Empty) => BothEmpty: "empty",
///         unreachable (..),
///     }
/// }
/// ```
///
/// Reference-pattern catch-alls (`& _`, `&mut _`, `&& _`) are rejected at
/// expansion time:
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter};
///
/// struct StrErrCheck;
/// impl Check<u32> for StrErrCheck {
///     type Error = &'static str;
///     fn check(v: &u32) -> Result<(), &'static str> {
///         if *v == 0 { Err("zero") } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `& _` reference catch-all residual.
///     #[derive(Debug)]
///     pub WildRef: u32, Filter<StrErrCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error &'static str => pub WildRefError {
///         /// Zero input.
///         "zero" => Zero: "zero",
///         unreachable & _,
///     }
/// }
/// ```
///
/// Macro invocations inside `unreachable` residual patterns are rejected at
/// expansion time because declarative macros expand outside-in:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// macro_rules! wild {
///     () => {
///         _
///     };
/// }
///
/// vs_core::refinement! {
///     /// Rejected macro-expanded wildcard residual.
///     #[derive(Debug)]
///     pub WildMacro: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub WildMacroError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable wild!(),
///     }
/// }
/// ```
///
/// Single-segment struct and tuple-struct catch-alls (`Body { .. }`,
/// `Body(..)`, `Body(_)`) and module-root single-type paths
/// (`crate::Body { .. }`, `self::Body(..)`, `super::Body { .. }`,
/// `super::super::Body { .. }`, `::Body { .. }`) are rejected at expansion time
/// by the fail-closed qualified-variant allowlist grammar:
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// struct Body {
///     code: u8,
/// }
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
/// struct BodyCheck;
/// impl Check<u32> for BodyCheck {
///     type Error = Body;
///     fn check(v: &u32) -> Result<(), Body> {
///         if *v == 0 { Err(Body { code: 1 }) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected single-segment struct catch-all residual (`Body { .. }`).
///     #[derive(Debug)]
///     pub WildStructBraces: u32, Filter<BodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error Body => pub WildStructBracesError {
///         /// Code 1.
///         Body { code: 1 } => CodeOne: "code 1",
///         unreachable Body { .. },
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// struct Body(u8);
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.0)
///     }
/// }
/// struct BodyCheck;
/// impl Check<u32> for BodyCheck {
///     type Error = Body;
///     fn check(v: &u32) -> Result<(), Body> {
///         if *v == 0 { Err(Body(1)) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected single-segment tuple-struct catch-all residual (`Body(..)`).
///     #[derive(Debug)]
///     pub WildTupleStructRest: u32, Filter<BodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error Body => pub WildTupleStructRestError {
///         /// Code 1.
///         Body(1) => CodeOne: "code 1",
///         unreachable Body(..),
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// struct Body(u8);
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.0)
///     }
/// }
/// struct BodyCheck;
/// impl Check<u32> for BodyCheck {
///     type Error = Body;
///     fn check(v: &u32) -> Result<(), Body> {
///         if *v == 0 { Err(Body(1)) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected single-segment tuple-struct catch-all residual (`Body(_)`).
///     #[derive(Debug)]
///     pub WildTupleStructWild: u32, Filter<BodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error Body => pub WildTupleStructWildError {
///         /// Code 1.
///         Body(1) => CodeOne: "code 1",
///         unreachable Body(_),
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// pub struct Body {
///     pub code: u8,
/// }
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
/// pub struct BodyCheck;
/// impl Check<u32> for BodyCheck {
///     type Error = Body;
///     fn check(v: &u32) -> Result<(), Body> {
///         if *v == 0 { Err(Body { code: 1 }) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `crate::Body { .. }` module-root struct catch-all residual.
///     #[derive(Debug)]
///     pub WildCrateStruct: u32, Filter<BodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error crate::Body => pub WildCrateStructError {
///         /// Code 1.
///         crate::Body { code: 1 } => CodeOne: "code 1",
///         unreachable crate::Body { .. },
///     }
/// }
///
/// fn main() {}
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// pub struct Body(pub u8);
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.0)
///     }
/// }
/// pub struct BodyCheck;
/// impl Check<u32> for BodyCheck {
///     type Error = Body;
///     fn check(v: &u32) -> Result<(), Body> {
///         if *v == 0 { Err(Body(1)) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `self::Body(..)` module-root tuple-struct catch-all residual.
///     #[derive(Debug)]
///     pub WildSelfStruct: u32, Filter<BodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error self::Body => pub WildSelfStructError {
///         /// Code 1.
///         self::Body(1) => CodeOne: "code 1",
///         unreachable self::Body(..),
///     }
/// }
///
/// fn main() {}
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// pub struct Body {
///     pub code: u8,
/// }
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
///
/// mod inner {
///     use vs_core::kernel::{Check, Filter};
///
///     pub struct BodyCheck;
///     impl Check<u32> for BodyCheck {
///         type Error = super::Body;
///         fn check(v: &u32) -> Result<(), super::Body> {
///             if *v == 0 {
///                 Err(super::Body { code: 1 })
///             } else {
///                 Ok(())
///             }
///         }
///     }
///
///     vs_core::refinement! {
///         /// Rejected `super::Body { .. }` module-root struct catch-all residual.
///         #[derive(Debug)]
///         pub WildSuperStruct: u32, Filter<BodyCheck>;
///         no_proptest;
///
///         /// Error enum.
///         error super::Body => pub WildSuperStructError {
///             /// Code 1.
///             super::Body { code: 1 } => CodeOne: "code 1",
///             unreachable super::Body { .. },
///         }
///     }
/// }
///
/// fn main() {}
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// pub struct Body {
///     pub code: u8,
/// }
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
///
/// mod outer {
///     pub mod inner {
///         use vs_core::kernel::{Check, Filter};
///
///         pub struct BodyCheck;
///         impl Check<u32> for BodyCheck {
///             type Error = super::super::Body;
///             fn check(v: &u32) -> Result<(), super::super::Body> {
///                 if *v == 0 {
///                     Err(super::super::Body { code: 1 })
///                 } else {
///                     Ok(())
///                 }
///             }
///         }
///
///         vs_core::refinement! {
///             /// Rejected `super::super::Body { .. }` multi-root struct catch-all residual.
///             #[derive(Debug)]
///             pub WildSuperSuperStruct: u32, Filter<BodyCheck>;
///             no_proptest;
///
///             /// Error enum.
///             error super::super::Body => pub WildSuperSuperStructError {
///                 /// Code 1.
///                 super::super::Body { code: 1 } => CodeOne: "code 1",
///                 unreachable super::super::Body { .. },
///             }
///         }
///     }
/// }
///
/// fn main() {}
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// struct Body {
///     code: u8,
/// }
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
/// struct BodyCheck;
/// impl Check<u32> for BodyCheck {
///     type Error = Body;
///     fn check(v: &u32) -> Result<(), Body> {
///         if *v == 0 { Err(Body { code: 1 }) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `::Body { .. }` single-segment global-root residual.
///     #[derive(Debug)]
///     pub WildGlobalRootStruct: u32, Filter<BodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error Body => pub WildGlobalRootStructError {
///         /// Code 1.
///         Body { code: 1 } => CodeOne: "code 1",
///         unreachable ::Body { .. },
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter};
///
/// struct SepCheck;
/// impl Check<u32> for SepCheck {
///     type Error = ::vs_core::NotStrictlySeparatedError;
///     fn check(v: &u32) -> Result<(), ::vs_core::NotStrictlySeparatedError> {
///         if *v == 0 {
///             Err(::vs_core::NotStrictlySeparatedError { index: 1 })
///         } else {
///             Ok(())
///         }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `::vs_core::NotStrictlySeparatedError { .. }` external-crate root struct residual.
///     #[derive(Debug)]
///     pub WildExternCrateStruct: u32, Filter<SepCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error ::vs_core::NotStrictlySeparatedError => pub WildExternCrateStructError {
///         /// Index 1.
///         ::vs_core::NotStrictlySeparatedError { index: 1 } => IndexOne: "index 1",
///         unreachable ::vs_core::NotStrictlySeparatedError { .. },
///     }
/// }
/// ```
///
/// Generic single-segment structs (`Body::<u8> { .. }`), module-root struct
/// catch-alls nested in arrays (`[crate::Body { .. }, _]`), range patterns
/// (`0..=255`), and empty unit/array patterns (`()`) also fail closed:
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// struct Body<T> {
///     code: T,
/// }
/// impl<T: Copy> Model for Body<T> {
///     type M = Self;
/// }
/// impl<T: Copy> StableModel for Body<T> {}
/// impl<T: core::fmt::Display> core::fmt::Display for Body<T> {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
/// struct GenericBodyCheck;
/// impl Check<u32> for GenericBodyCheck {
///     type Error = Body<u8>;
///     fn check(v: &u32) -> Result<(), Body<u8>> {
///         if *v == 0 { Err(Body { code: 1 }) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected generic single-segment struct residual (`Body::<u8> { .. }`).
///     #[derive(Debug)]
///     pub WildGenericStruct: u32, Filter<GenericBodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error Body<u8> => pub WildGenericStructError {
///         /// Code 1.
///         Body { code: 1 } => CodeOne: "code 1",
///         unreachable Body::<u8> { .. },
///     }
/// }
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// pub struct Body {
///     pub code: u8,
/// }
/// impl Model for Body {
///     type M = Self;
/// }
/// impl StableModel for Body {}
/// impl core::fmt::Display for Body {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "body {}", self.code)
///     }
/// }
/// pub struct PairBodyCheck;
/// impl Check<u32> for PairBodyCheck {
///     type Error = [Body; 2];
///     fn check(v: &u32) -> Result<(), [Body; 2]> {
///         if *v == 0 {
///             Err([Body { code: 1 }, Body { code: 1 }])
///         } else {
///             Ok(())
///         }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected `[crate::Body { .. }, _]` array-nested module-root catch-all.
///     #[derive(Debug)]
///     pub WildArrayCrateStruct: u32, Filter<PairBodyCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error [crate::Body; 2] => pub WildArrayCrateStructError {
///         /// Both code 1.
///         [crate::Body { code: 1 }, crate::Body { code: 1 }] => BothOne: "both 1",
///         unreachable [crate::Body { .. }, _],
///     }
/// }
///
/// fn main() {}
/// ```
///
/// ```compile_fail
/// use vs_core::kernel::{Check, Filter};
///
/// struct ByteErrCheck;
/// impl Check<u32> for ByteErrCheck {
///     type Error = u8;
///     fn check(v: &u32) -> Result<(), u8> {
///         if *v == 0 { Err(1) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Rejected range-pattern catch-all (`0..=255`).
///     #[derive(Debug)]
///     pub WildRange: u32, Filter<ByteErrCheck>;
///     no_proptest;
///
///     /// Error enum.
///     error u8 => pub WildRangeError {
///         /// Code 1.
///         1 => One: "one",
///         unreachable 0..=255,
///     }
/// }
/// ```
///
/// Explicit residual variants with payload wildcards (such as `{ offset: _ }`
/// or tuple payload `(_, _)`), module-qualified paths (such as
/// `crate::primitive::StringError::BadChar { .. }` and
/// `self::LocalErr::Variant { .. }`), generic turbofish paths, parenthesized
/// explicit residual lists, and refutable array patterns (`[StringError::Empty, _]`)
/// remain accepted:
///
/// ```
/// use vs_core::composition::Or;
/// use vs_core::kernel::{Check, Filter, Model, StableModel};
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// mod primitive {
///     pub use vs_core::primitive::StringError;
/// }
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// pub enum LocalErr {
///     Active,
///     Variant { code: u8 },
///     Pair(u8, u8),
/// }
/// impl Model for LocalErr {
///     type M = Self;
/// }
/// impl StableModel for LocalErr {}
/// impl core::fmt::Display for LocalErr {
///     fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
///         write!(f, "{self:?}")
///     }
/// }
/// struct LocalCheck;
/// impl Check<u32> for LocalCheck {
///     type Error = LocalErr;
///     fn check(v: &u32) -> Result<(), LocalErr> {
///         if *v == 0 { Err(LocalErr::Active) } else { Ok(()) }
///     }
/// }
///
/// vs_core::refinement! {
///     /// Non-empty string with qualified `crate::...`, `::vs_core::...`, and payload wildcards.
///     #[derive(Debug, Clone, PartialEq, Eq)]
///     pub NonEmptyLabel: String, NonEmpty;
///
///     /// Domain error.
///     #[derive(Clone, Copy)]
///     error StringError => pub NonEmptyLabelError {
///         /// Empty input.
///         StringError::Empty => Empty: "label must not be empty",
///         unreachable (StringError::CharCountOutOfRange { .. }
///             | StringError::ByteLenOutOfRange { .. })
///             | crate::primitive::StringError::BadChar { offset: _ }
///             | ::vs_core::StringError::BadFirstChar
///             | StringError::BadHexLength { actual: _ },
///     }
/// }
///
/// vs_core::refinement! {
///     /// Positive control for `self::LocalErr::Variant { .. }` and `LocalErr::Pair(_, _)`.
///     #[derive(Debug, Clone, Copy, PartialEq, Eq)]
///     pub LocalNonZero: u32, Filter<LocalCheck>;
///     no_proptest;
///
///     /// Domain error.
///     #[derive(Clone, Copy)]
///     error LocalErr => pub LocalNonZeroError {
///         /// Zero input.
///         LocalErr::Active => Zero: "must be non-zero",
///         unreachable self::LocalErr::Variant { .. } | LocalErr::Pair(_, _),
///     }
/// }
///
/// vs_core::refinement! {
///     /// Positive control for refutable array residual `[StringError::Empty, _]`.
///     #[derive(Debug, Clone, PartialEq, Eq)]
///     pub OrNonEmpty: String, Or<NonEmpty, NonEmpty>;
///
///     /// Domain error.
///     #[derive(Clone, Copy)]
///     error [StringError; 2] => pub OrNonEmptyError {
///         /// Non-empty residuals.
///         [
///             StringError::CharCountOutOfRange { .. }
///             | StringError::ByteLenOutOfRange { .. }
///             | StringError::BadChar { .. }
///             | StringError::BadFirstChar
///             | StringError::BadHexLength { .. },
///             StringError::CharCountOutOfRange { .. }
///             | StringError::ByteLenOutOfRange { .. }
///             | StringError::BadChar { .. }
///             | StringError::BadFirstChar
///             | StringError::BadHexLength { .. },
///         ] => Other: "other",
///         unreachable [StringError::Empty, _] | [_, StringError::Empty],
///     }
/// }
///
/// vs_core::refinement! {
///     /// Positive control for turbofish qualified enum variant paths.
///     #[derive(Debug, Clone, PartialEq, Eq)]
///     pub NonEmptyIds: Vec<u8>, vs_core::primitive::LenItems<1, 4>;
///     no_proptest;
///
///     /// Domain error.
///     #[derive(Clone, Copy)]
///     error vs_core::primitive::CollectionError<core::convert::Infallible> => pub NonEmptyIdsError {
///         /// Length out of range.
///         vs_core::primitive::CollectionError::LenOutOfRange { actual } => OutOfRange {
///             /// Observed length.
///             actual: usize,
///         }: "length {actual} out of range",
///         unreachable vs_core::primitive::CollectionError::<core::convert::Infallible>::BadItem { .. }
///             | vs_core::primitive::CollectionError::DuplicateKey { .. }
///             | vs_core::primitive::CollectionError::Unsorted { .. }
///             | vs_core::primitive::CollectionError::ForbiddenItem { .. }
///             | vs_core::primitive::CollectionError::NoneMatched,
///     }
/// }
///
/// fn main() {
///     assert_eq!(
///         NonEmptyLabel::try_new(String::new()).unwrap_err(),
///         NonEmptyLabelError::Empty,
///     );
///     assert_eq!(
///         NonEmptyLabel::try_new("ok".to_string()).unwrap().as_inner(),
///         "ok",
///     );
///     assert_eq!(LocalNonZero::try_new(0).unwrap_err(), LocalNonZeroError::Zero);
///     assert_eq!(*LocalNonZero::try_new(1).unwrap().as_inner(), 1);
///     assert_eq!(OrNonEmpty::try_new("ok".to_string()).unwrap().as_inner(), "ok");
///     assert_eq!(NonEmptyIds::try_new(vec![1]).unwrap().as_inner(), &[1]);
/// }
/// ```
///
/// Repeating a mapped variant in `unreachable` trips `unreachable_patterns`:
///
/// ```compile_fail
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Duplicate variant in residual list.
///     #[derive(Debug)]
///     pub Dup: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub DupError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///         unreachable StringError::Empty
///             | StringError::CharCountOutOfRange { .. }
///             | StringError::ByteLenOutOfRange { .. }
///             | StringError::BadChar { .. }
///             | StringError::BadFirstChar
///             | StringError::BadHexLength { .. },
///     }
/// }
/// ```
///
/// Omitting a source variant fails exhaustiveness checking (`E0004`):
///
/// ```compile_fail,E0004
/// use vs_core::primitive::{NonEmpty, StringError};
///
/// vs_core::refinement! {
///     /// Missing residual variants.
///     #[derive(Debug)]
///     pub Gap: String, NonEmpty;
///
///     /// Error enum.
///     error StringError => pub GapError {
///         /// Empty input.
///         StringError::Empty => Empty: "empty",
///     }
/// }
/// ```
///
/// `verified(...)` accepts only `Clone`, `Eq`, and `Ord`:
///
/// ```compile_fail
/// use vs_core::primitive::NonEmpty;
///
/// vs_core::refinement! {
///     /// Unsupported verified trait.
///     #[derive(Debug)]
///     pub BadVerified: String, NonEmpty;
///     verified(Hash);
/// }
/// ```
///
/// Invalid `weaken` bounds are rejected at compile time (`E0080`):
///
/// ```compile_fail,E0080
/// use vs_core::primitive::Within;
///
/// vs_core::refinement! {
///     /// Narrow range `10..=20`.
///     #[derive(Debug)]
///     pub Narrow: i32, Within<10, 20>;
/// }
///
/// vs_core::refinement! {
///     /// Wide range `0..=100` cannot weaken to `10..=20`.
///     #[derive(Debug)]
///     pub Wide: i32, Within<0, 100>;
///     weaken => Narrow;
/// }
///
/// let w = Wide::try_new(50).unwrap();
/// let _bad: Narrow = w.weaken();
/// ```
#[macro_export]
macro_rules! refinement {
    // ═══════════════════════════════════════════════════════════════════════════
    // Entry points: normalize struct visibility + capture optional single-ident
    // inner type for ergonomic `const try_new;` dispatch.
    // ═══════════════════════════════════════════════════════════════════════════

    // Private, single-ident inner type.
    (
        $(#[$attr:meta])*
        $name:ident : $inner:ident , $($rest:tt)+
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = [$(#[$attr])*],
            vis = [],
            spec_vis = [],
            name = [$name],
            inner = [$inner],
            inner_ident = [$inner],
            raw = [],
            norm = [],
            rest = [$($rest)+],
        }
    };

    // Private, arbitrary inner type.
    (
        $(#[$attr:meta])*
        $name:ident : $inner:ty , $($rest:tt)+
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = [$(#[$attr])*],
            vis = [],
            spec_vis = [],
            name = [$name],
            inner = [$inner],
            inner_ident = [],
            raw = [],
            norm = [],
            rest = [$($rest)+],
        }
    };

    // Restricted pub(...), single-ident inner type.
    (
        $(#[$attr:meta])*
        pub($($vpath:tt)*) $name:ident : $inner:ident , $($rest:tt)+
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = [$(#[$attr])*],
            vis = [pub($($vpath)*)],
            spec_vis = [pub($($vpath)*) open],
            name = [$name],
            inner = [$inner],
            inner_ident = [$inner],
            raw = [],
            norm = [],
            rest = [$($rest)+],
        }
    };

    // Restricted pub(...), arbitrary inner type.
    (
        $(#[$attr:meta])*
        pub($($vpath:tt)*) $name:ident : $inner:ty , $($rest:tt)+
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = [$(#[$attr])*],
            vis = [pub($($vpath)*)],
            spec_vis = [pub($($vpath)*) open],
            name = [$name],
            inner = [$inner],
            inner_ident = [],
            raw = [],
            norm = [],
            rest = [$($rest)+],
        }
    };

    // Public `pub`, single-ident inner type.
    (
        $(#[$attr:meta])*
        pub $name:ident : $inner:ident , $($rest:tt)+
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = [$(#[$attr])*],
            vis = [pub],
            spec_vis = [pub open],
            name = [$name],
            inner = [$inner],
            inner_ident = [$inner],
            raw = [],
            norm = [],
            rest = [$($rest)+],
        }
    };

    // Public `pub`, arbitrary inner type.
    (
        $(#[$attr:meta])*
        pub $name:ident : $inner:ty , $($rest:tt)+
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = [$(#[$attr])*],
            vis = [pub],
            spec_vis = [pub open],
            name = [$name],
            inner = [$inner],
            inner_ident = [],
            raw = [],
            norm = [],
            rest = [$($rest)+],
        }
    };

    // ═══════════════════════════════════════════════════════════════════════════
    // Phase 1: Split rule tokens up to `;` (or EOF) and recursively split every
    // `>>` right-shift token into `> >` (including inside `(...)` tuple groups).
    // ═══════════════════════════════════════════════════════════════════════════

    // Hit `;`: rule ends, remainder is clauses.
    (
        @split_rule
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = [$($raw:tt)+],
        norm = [$($norm:tt)+],
        rest = [; $($clauses:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = [$($raw)+],
            norm = [$($norm)+],
            display = [false],
            try_from_str = [false],
            as_ref_targets = [],
            proptest = [true],
            verified = [],
            const_ctor = [none],
            weakens = [],
            try_weakens = [],
            error_spec = [none],
            clauses = [$($clauses)*],
        }
    };

    // Hit EOF without trailing `;`: simple form with no clauses.
    (
        @split_rule
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = [$($raw:tt)+],
        norm = [$($norm:tt)+],
        rest = [],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = [$($raw)+],
            norm = [$($norm)+],
            display = [false],
            try_from_str = [false],
            as_ref_targets = [],
            proptest = [true],
            verified = [],
            const_ctor = [none],
            weakens = [],
            try_weakens = [],
            error_spec = [none],
            clauses = [],
        }
    };

    // Split `>>` into `> >` in normalized stream.
    (
        @split_rule
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = [$($raw:tt)*],
        norm = [$($norm:tt)*],
        rest = [>> $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = [$($raw)* >>],
            norm = [$($norm)* > >],
            rest = [$($rest)*],
        }
    };

    // Recurse into parenthesized tuple groups `( ... )` to split nested `>>`.
    (
        @split_rule
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = [$($raw:tt)*],
        norm = [$($norm:tt)*],
        rest = [($($group:tt)*) $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @norm_group
            input = [$($group)*],
            acc = [],
            stack = [(top $attrs $vis $spec_vis $name $inner $inner_ident [$($raw)* ($($group)*)] [$($norm)*] [$($rest)*])],
        }
    };

    // Regular token.
    (
        @split_rule
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = [$($raw:tt)*],
        norm = [$($norm:tt)*],
        rest = [$head:tt $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = [$($raw)* $head],
            norm = [$($norm)* $head],
            rest = [$($rest)*],
        }
    };

    // Group normalization helper (handles nested `((...), ...)` for `AllLift`).
    (
        @norm_group
        input = [>> $($rest:tt)*],
        acc = [$($acc:tt)*],
        stack = $stack:tt,
    ) => {
        $crate::refinement! {
            @norm_group
            input = [$($rest)*],
            acc = [$($acc)* > >],
            stack = $stack,
        }
    };
    (
        @norm_group
        input = [($($inner_g:tt)*) $($rest:tt)*],
        acc = [$($acc:tt)*],
        stack = [$($stack:tt)*],
    ) => {
        $crate::refinement! {
            @norm_group
            input = [$($inner_g)*],
            acc = [],
            stack = [(nested [$($acc)*] [$($rest)*]) $($stack)*],
        }
    };
    (
        @norm_group
        input = [$head:tt $($rest:tt)*],
        acc = [$($acc:tt)*],
        stack = $stack:tt,
    ) => {
        $crate::refinement! {
            @norm_group
            input = [$($rest)*],
            acc = [$($acc)* $head],
            stack = $stack,
        }
    };
    (
        @norm_group
        input = [],
        acc = [$($done:tt)*],
        stack = [(nested [$($prev_acc:tt)*] [$($prev_rest:tt)*]) $($stack:tt)*],
    ) => {
        $crate::refinement! {
            @norm_group
            input = [$($prev_rest)*],
            acc = [$($prev_acc)* ($($done)*)],
            stack = [$($stack)*],
        }
    };
    (
        @norm_group
        input = [],
        acc = [$($done:tt)*],
        stack = [(top $attrs:tt $vis:tt $spec_vis:tt $name:tt $inner:tt $inner_ident:tt $raw:tt [$($norm:tt)*] $rest:tt)],
    ) => {
        $crate::refinement! {
            @split_rule
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = [$($norm)* ($($done)*)],
            rest = $rest,
        }
    };

    // ═══════════════════════════════════════════════════════════════════════════
    // Phase 2: Flexible clause muncher (clauses may appear in any order prior
    // to an optional trailing `error ... { ... }` block).
    // ═══════════════════════════════════════════════════════════════════════════

    // `impl Display;`
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [impl Display ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = [true],
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `impl TryFrom<&str>;`
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [impl TryFrom<&str> ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = [true],
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `impl AsRef<Target>;` (suppresses the default `impl AsRef<$inner>` so
    // unannotated `.as_ref()` resolves unambiguously, `DOG-04`).
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = [$($as_ref:ty),*],
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [impl AsRef<$target:ty> ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = [$($as_ref,)* $target],
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `no_proptest;` (suppress emitted `Arbitrary` impl for non-`ArbitraryRule`
    // rules or to permit a manual `impl Arbitrary`, `VS-SCH-02`).
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [no_proptest ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = [false],
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `verified(Clone, Eq, Ord);`
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = [$($prev_v:ident),*],
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [verified($($vtrait:ident),+ $(,)?) ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = [$($prev_v,)* $($vtrait),+],
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `const try_new;` (auto-resolved for `Within` and `IndexBelow`).
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [const try_new ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = [auto],
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `const try_new = path::to::const_fn;`
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [const try_new = $cpath:path ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = [path($cpath)],
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `weaken => TargetType;` (generates `fn weaken(self) -> TargetType`).
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = [$($weakens:tt)*],
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [weaken => $target:ty ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = [$($weakens)* (weaken, $target),],
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `weaken method_name => TargetType;`
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = [$($weakens:tt)*],
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [weaken $method:ident => $target:ty ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = [$($weakens)* ($method, $target),],
            try_weakens = $try_weakens,
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `try_weaken => TargetType;` (generates `fn try_weaken(self) -> Result<TargetType, _>`).
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = [$($try_weakens:tt)*],
        error_spec = $error_spec:tt,
        clauses = [try_weaken => $target:ty ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = [$($try_weakens)* (try_weaken, $target),],
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // `try_weaken method_name => TargetType;`
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = [$($try_weakens:tt)*],
        error_spec = $error_spec:tt,
        clauses = [try_weaken $method:ident => $target:ty ; $($rest:tt)*],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = [$($try_weakens)* ($method, $target),],
            error_spec = $error_spec,
            clauses = [$($rest)*],
        }
    };

    // Optional error block: private error enum.
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = [none],
        clauses = [
            $(#[$eattr:meta])*
            error $source:ty => $error:ident {
                $($ebody:tt)+
            }
        ],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = [some([$(#[$eattr])*], $source, [], [], $error, [$($ebody)+])],
            clauses = [],
        }
    };

    // Optional error block: restricted `pub(...)` error enum.
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = [none],
        clauses = [
            $(#[$eattr:meta])*
            error $source:ty => pub($($evpath:tt)*) $error:ident {
                $($ebody:tt)+
            }
        ],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = [some([$(#[$eattr])*], $source, [pub($($evpath)*)], [pub($($evpath)*) open], $error, [$($ebody)+])],
            clauses = [],
        }
    };

    // Optional error block: public `pub` error enum.
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = [none],
        clauses = [
            $(#[$eattr:meta])*
            error $source:ty => pub $error:ident {
                $($ebody:tt)+
            }
        ],
    ) => {
        $crate::refinement! {
            @parse_clauses
            attrs = $attrs,
            vis = $vis,
            spec_vis = $spec_vis,
            name = $name,
            inner = $inner,
            inner_ident = $inner_ident,
            raw = $raw,
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = [some([$(#[$eattr])*], $source, [pub], [pub open], $error, [$($ebody)+])],
            clauses = [],
        }
    };

    // Clauses complete -> enter Phase 3 (Tier-1 TT-matcher with Tier-2 fallback).
    (
        @parse_clauses
        attrs = $attrs:tt,
        vis = $vis:tt,
        spec_vis = $spec_vis:tt,
        name = $name:tt,
        inner = $inner:tt,
        inner_ident = $inner_ident:tt,
        raw = $raw:tt,
        norm = [$($norm:tt)+],
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = $verified:tt,
        const_ctor = $const_ctor:tt,
        weakens = $weakens:tt,
        try_weakens = $try_weakens:tt,
        error_spec = $error_spec:tt,
        clauses = [],
    ) => {
        $crate::refinement! {
            @parse_rule
            ctx = ($attrs $vis $spec_vis $name $inner $inner_ident $raw [$($norm)+] $display $try_from_str $as_ref_targets $proptest $verified $const_ctor $weakens $try_weakens $error_spec),
            toks = [$($norm)+],
            stack = [(done)],
        }
    };

    // ═══════════════════════════════════════════════════════════════════════════
    // Phase 3: CPS recursive-descent parser for the Tier-1 flat-spec grammar.
    // Any unrecognized rule, alias, path, or predicate cleanly falls back to
    // Tier 2 (`@emit_tier2`).
    // ═══════════════════════════════════════════════════════════════════════════

    // --- Numeric rules ---
    (@parse_rule ctx = $ctx:tt, toks = [Within < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(within_min) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [AtLeast < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(at_least) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [AtMost < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(at_most) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [GreaterThan < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(greater_than) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [LessThan < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(less_than) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [EqualTo < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(equal_to) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [Not < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(not) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [Xor < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(xor_lhs) $($stack)*], }
    };

    // --- Finite index rule ---
    (@parse_rule ctx = $ctx:tt, toks = [IndexBelow < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(index_below) $($stack)*], }
    };

    // --- String rules ---
    (@parse_rule ctx = $ctx:tt, toks = [LenChars < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(len_chars_min) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [LenBytes < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(len_bytes_min) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [NonEmpty $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (non_empty), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_rule ctx = $ctx:tt, toks = [EachChar < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_pred ctx = $ctx, toks = [$($rest)*], stack = [(each_char) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [FirstChar < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_pred ctx = $ctx, toks = [$($rest)*], stack = [(first_char) $($stack)*], }
    };

    // --- Transformers ---
    (@parse_rule ctx = $ctx:tt, toks = [Trim < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(trim) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [AsciiLowercase < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(ascii_lower_rule) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [AsciiUppercase < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(ascii_upper_rule) $($stack)*], }
    };

    // --- Collection cardinality ---
    (@parse_rule ctx = $ctx:tt, toks = [LenItems < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(len_items_min) $($stack)*], }
    };

    // --- Composition combinators ---
    (@parse_rule ctx = $ctx:tt, toks = [And < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(and_lhs) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [Or < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(or_lhs) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [All < ($($elems:tt)+) > $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($elems)+], stack = [(all_first [$($rest)*]) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [Any < ($($elems:tt)+) > $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($elems)+], stack = [(any_item [] [$($rest)*]) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [AndLift < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(and_lift_a) $($stack)*], }
    };
    (@parse_rule ctx = $ctx:tt, toks = [AllLift < ($($pairs:tt)+) , $($after:tt)+], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [], toks = [$($after)+], stack = [(all_lift_e [$($pairs)+]) $($stack)*], }
    };

    // Fallback: anything not in the Tier-1 structured grammar routes cleanly to Tier 2.
    (@parse_rule ctx = $ctx:tt, toks = [$($other:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // --- Const generic argument collector (handles `-10`, `0`, `CONST`, `{ 1 + 2 }`, `'-'`) ---
    (@parse_const ctx = $ctx:tt, toks = [, $($rest:tt)*], acc = [$($acc:tt)+], stack = $stack:tt,) => {
        $crate::refinement! { @cont_const ctx = $ctx, val = ($($acc)+), sep = [,], toks = [$($rest)*], stack = $stack, }
    };
    (@parse_const ctx = $ctx:tt, toks = [> $($rest:tt)*], acc = [$($acc:tt)+], stack = $stack:tt,) => {
        $crate::refinement! { @cont_const ctx = $ctx, val = ($($acc)+), sep = [>], toks = [$($rest)*], stack = $stack, }
    };
    (@parse_const ctx = $ctx:tt, toks = [$head:tt $($rest:tt)*], acc = [$($acc:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [$($acc)* $head], stack = $stack, }
    };
    (@parse_const ctx = $ctx:tt, toks = [], acc = $acc:tt, stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // --- Const continuations ---
    (@cont_const ctx = $ctx:tt, val = $min:tt, sep = [,], toks = $toks:tt, stack = [(within_min) $($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = $toks, acc = [], stack = [(within_max $min) $($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $max:tt, sep = [>], toks = $toks:tt, stack = [(within_max $min:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (within $min $max), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $min:tt, sep = [>], toks = $toks:tt, stack = [(at_least) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (at_least $min), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $max:tt, sep = [>], toks = $toks:tt, stack = [(at_most) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (at_most $max), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $min:tt, sep = [>], toks = $toks:tt, stack = [(greater_than) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (greater_than $min), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $max:tt, sep = [>], toks = $toks:tt, stack = [(less_than) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (less_than $max), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $n:tt, sep = [>], toks = $toks:tt, stack = [(equal_to) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (equal_to $n), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $n:tt, sep = [>], toks = $toks:tt, stack = [(index_below) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (index_below $n), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $min:tt, sep = [,], toks = $toks:tt, stack = [(len_chars_min) $($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = $toks, acc = [], stack = [(len_chars_max $min) $($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $max:tt, sep = [>], toks = $toks:tt, stack = [(len_chars_max $min:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (len_chars $min $max), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $min:tt, sep = [,], toks = $toks:tt, stack = [(len_bytes_min) $($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = $toks, acc = [], stack = [(len_bytes_max $min) $($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $max:tt, sep = [>], toks = $toks:tt, stack = [(len_bytes_max $min:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (len_bytes $min $max), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $min:tt, sep = [,], toks = $toks:tt, stack = [(len_items_min) $($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = $toks, acc = [], stack = [(len_items_max $min) $($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $max:tt, sep = [>], toks = $toks:tt, stack = [(len_items_max $min:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (len_items $min $max), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $ch:tt, sep = [>], toks = $toks:tt, stack = [(char_literal) $($stack:tt)*],) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (char_literal $ch), toks = $toks, stack = [$($stack)*], }
    };
    (@cont_const ctx = $ctx:tt, val = $v:tt, sep = $sep:tt, toks = $toks:tt, stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // --- Balanced type skipper for lift markers and error types in `AndLift` / `AllLift` ---
    (@skip_ty ctx = $ctx:tt, depth = [], toks = [, $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @after_skip_ty ctx = $ctx, sep = [,], toks = [$($rest)*], stack = $stack, }
    };
    (@skip_ty ctx = $ctx:tt, depth = [], toks = [> $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @after_skip_ty ctx = $ctx, sep = [>], toks = [$($rest)*], stack = $stack, }
    };
    (@skip_ty ctx = $ctx:tt, depth = [], toks = [], stack = $stack:tt,) => {
        $crate::refinement! { @after_skip_ty ctx = $ctx, sep = [eof], toks = [], stack = $stack, }
    };
    (@skip_ty ctx = $ctx:tt, depth = [$($d:tt)*], toks = [< $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [x $($d)*], toks = [$($rest)*], stack = $stack, }
    };
    (@skip_ty ctx = $ctx:tt, depth = [x $($d:tt)*], toks = [> $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [$($d)*], toks = [$($rest)*], stack = $stack, }
    };
    (@skip_ty ctx = $ctx:tt, depth = $d:tt, toks = [$head:tt $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = $d, toks = [$($rest)*], stack = $stack, }
    };
    (@skip_ty ctx = $ctx:tt, depth = [$($d:tt)+], toks = [], stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // Continuations after `@skip_ty`.
    (@after_skip_ty ctx = $ctx:tt, sep = [,], toks = $toks:tt, stack = [(and_lift_la $a:tt) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = $toks, stack = [(and_lift_b $a) $($stack)*], }
    };
    (@after_skip_ty ctx = $ctx:tt, sep = [,], toks = $toks:tt, stack = [(and_lift_lb $a:tt $b:tt) $($stack:tt)*],) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [], toks = $toks, stack = [(and_lift_e $a $b) $($stack)*], }
    };
    (@after_skip_ty ctx = $ctx:tt, sep = [>], toks = $toks:tt, stack = [(and_lift_e $a:tt $b:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (and $a $b), toks = $toks, stack = [$($stack)*], }
    };
    (@after_skip_ty ctx = $ctx:tt, sep = [>], toks = $after_gt:tt, stack = [(all_lift_e [$($pairs:tt)+]) $($stack:tt)*],) => {
        $crate::refinement! { @parse_all_lift_pairs ctx = $ctx, acc = [none], pairs = [$($pairs)+], after = $after_gt, stack = [$($stack)*], }
    };
    (@after_skip_ty ctx = $ctx:tt, sep = [eof], toks = [], stack = [(all_lift_pair_done $acc:tt $rem_pairs:tt $after:tt) $($stack:tt)*],) => {
        $crate::refinement! { @parse_all_lift_pairs ctx = $ctx, acc = $acc, pairs = $rem_pairs, after = $after, stack = [$($stack)*], }
    };
    (@after_skip_ty ctx = $ctx:tt, sep = $sep:tt, toks = $toks:tt, stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // Parse `(R, L)` pairs inside `AllLift<((R1, L1), (R2, L2), ...), E>`.
    (@parse_all_lift_pairs ctx = $ctx:tt, acc = $acc:tt, pairs = [($($pair:tt)+) , $($rem:tt)+], after = $after:tt, stack = $stack:tt,) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($pair)+], stack = [(all_lift_pair_rule $acc [$($rem)+] $after) $stack], }
    };
    (@parse_all_lift_pairs ctx = $ctx:tt, acc = $acc:tt, pairs = [($($pair:tt)+) $(,)?], after = $after:tt, stack = $stack:tt,) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($pair)+], stack = [(all_lift_pair_rule $acc [] $after) $stack], }
    };
    (@parse_all_lift_pairs ctx = $ctx:tt, acc = [some($ast:tt)], pairs = [], after = $after:tt, stack = $stack:tt,) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = $ast, toks = $after, stack = $stack, }
    };
    (@parse_all_lift_pairs ctx = $ctx:tt, acc = $acc:tt, pairs = $pairs:tt, after = $after:tt, stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // --- Rule continuations ---
    (@cont_rule ctx = $ctx:tt, ast = $r:tt, toks = [> $($rest:tt)*], stack = [(not) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (not $r), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $lhs:tt, toks = [, $($rest:tt)*], stack = [(xor_lhs) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(xor_rhs $lhs) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $rhs:tt, toks = [> $($rest:tt)*], stack = [(xor_rhs $lhs:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (xor $lhs $rhs), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $r:tt, toks = [> $($rest:tt)*], stack = [(trim) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (trim $r), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $r:tt, toks = [> $($rest:tt)*], stack = [(ascii_lower_rule) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (ascii_lower_rule $r), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $r:tt, toks = [> $($rest:tt)*], stack = [(ascii_upper_rule) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (ascii_upper_rule $r), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $lhs:tt, toks = [, $($rest:tt)*], stack = [(and_lhs) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(and_rhs $lhs) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $rhs:tt, toks = [> $($rest:tt)*], stack = [(and_rhs $lhs:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (and $lhs $rhs), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $lhs:tt, toks = [, $($rest:tt)*], stack = [(or_lhs) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($rest)*], stack = [(or_rhs $lhs) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $rhs:tt, toks = [> $($rest:tt)*], stack = [(or_rhs $lhs:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (or $lhs $rhs), toks = [$($rest)*], stack = [$($stack)*], }
    };
    // `All<(R1, R2, ...)>` folds left-associatively.
    (@cont_rule ctx = $ctx:tt, ast = $first:tt, toks = [, $($more:tt)+], stack = [(all_first $after:tt) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($more)+], stack = [(all_next $first $after) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $next:tt, toks = [, $($more:tt)+], stack = [(all_next $acc:tt $after:tt) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($more)+], stack = [(all_next (and $acc $next) $after) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $last:tt, toks = [$(,)?], stack = [(all_next $acc:tt $after:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (and $acc $last), toks = $after, stack = [$($stack)*], }
    };
    // `Any<(R1, R2, ...)>` collects items then folds right-associatively (`or(R1, or(R2, R3))`).
    (@cont_rule ctx = $ctx:tt, ast = $item:tt, toks = [, $($more:tt)+], stack = [(any_item [$($rev:tt)*] $after:tt) $($stack:tt)*],) => {
        $crate::refinement! { @parse_rule ctx = $ctx, toks = [$($more)+], stack = [(any_item [$item $($rev)*] $after) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $last:tt, toks = [$(,)?], stack = [(any_item [$prev:tt $($rev:tt)*] $after:tt) $($stack:tt)*],) => {
        $crate::refinement! { @fold_any ctx = $ctx, acc = (or $prev $last), rev = [$($rev)*], after = $after, stack = [$($stack)*], }
    };
    // `AndLift<A, LA, B, LB, E>`
    (@cont_rule ctx = $ctx:tt, ast = $a:tt, toks = [, $($rest:tt)*], stack = [(and_lift_a) $($stack:tt)*],) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [], toks = [$($rest)*], stack = [(and_lift_la $a) $($stack)*], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $b:tt, toks = [, $($rest:tt)*], stack = [(and_lift_b $a:tt) $($stack:tt)*],) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [], toks = [$($rest)*], stack = [(and_lift_lb $a $b) $($stack)*], }
    };
    // `AllLift` pair `(R, L)`
    (@cont_rule ctx = $ctx:tt, ast = $r:tt, toks = [, $($lift:tt)+], stack = [(all_lift_pair_rule [none] $rem:tt $after:tt) $outer_stack:tt],) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [], toks = [$($lift)+], stack = [(all_lift_pair_done [some($r)] $rem $after) $outer_stack], }
    };
    (@cont_rule ctx = $ctx:tt, ast = $r:tt, toks = [, $($lift:tt)+], stack = [(all_lift_pair_rule [some($acc:tt)] $rem:tt $after:tt) $outer_stack:tt],) => {
        $crate::refinement! { @skip_ty ctx = $ctx, depth = [], toks = [$($lift)+], stack = [(all_lift_pair_done [some((and $acc $r))] $rem $after) $outer_stack], }
    };
    // Parse complete -> enter Phase 4 (flat-spec CPS evaluation).
    (@cont_rule ctx = $ctx:tt, ast = $ast:tt, toks = [], stack = [(done)],) => {
        $crate::refinement! {
            @eval_canon
            ast = $ast,
            val = (raw),
            cont = [(after_canon $ctx $ast raw val)],
        }
    };
    // Any leftover tokens or unexpected stack shape falls back to Tier 2.
    (@cont_rule ctx = $ctx:tt, ast = $ast:tt, toks = $toks:tt, stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // Right-fold helper for `Any<(...)>`.
    (@fold_any ctx = $ctx:tt, acc = $acc:tt, rev = [$prev:tt $($rest:tt)*], after = $after:tt, stack = $stack:tt,) => {
        $crate::refinement! { @fold_any ctx = $ctx, acc = (or $prev $acc), rev = [$($rest)*], after = $after, stack = $stack, }
    };
    (@fold_any ctx = $ctx:tt, acc = $acc:tt, rev = [], after = $after:tt, stack = $stack:tt,) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = $acc, toks = $after, stack = $stack, }
    };

    // --- Character predicate parser ---
    (@parse_pred ctx = $ctx:tt, toks = [Ascii $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [AsciiGraphic $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii_graphic), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [AsciiAlphabetic $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii_alphabetic), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [AsciiAlphanumeric $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii_alphanumeric), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [AsciiUppercase $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii_upper), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [AsciiLowercase $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii_lower), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [AsciiDigit $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ascii_digit), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [IdentChar $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ident_char), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [IdentStart $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ident_start), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [IdentDashChar $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (ident_dash_char), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [NonControl $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (non_control), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [PrintableLine $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (printable_line), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [PrintableMultiline $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (printable_multiline), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [HexChar $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (hex_char), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [HexLowerChar $($rest:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (hex_lower_char), toks = [$($rest)*], stack = $stack, }
    };
    (@parse_pred ctx = $ctx:tt, toks = [CharLiteral < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_const ctx = $ctx, toks = [$($rest)*], acc = [], stack = [(char_literal) $($stack)*], }
    };
    (@parse_pred ctx = $ctx:tt, toks = [CharEither < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_pred ctx = $ctx, toks = [$($rest)*], stack = [(either_lhs) $($stack)*], }
    };
    (@parse_pred ctx = $ctx:tt, toks = [CharExcept < $($rest:tt)*], stack = [$($stack:tt)*],) => {
        $crate::refinement! { @parse_pred ctx = $ctx, toks = [$($rest)*], stack = [(except_lhs) $($stack)*], }
    };
    (@parse_pred ctx = $ctx:tt, toks = [$($other:tt)*], stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // --- Character predicate continuations ---
    (@cont_pred ctx = $ctx:tt, pred = $lhs:tt, toks = [, $($rest:tt)*], stack = [(either_lhs) $($stack:tt)*],) => {
        $crate::refinement! { @parse_pred ctx = $ctx, toks = [$($rest)*], stack = [(either_rhs $lhs) $($stack)*], }
    };
    (@cont_pred ctx = $ctx:tt, pred = $rhs:tt, toks = [> $($rest:tt)*], stack = [(either_rhs $lhs:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (char_either $lhs $rhs), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_pred ctx = $ctx:tt, pred = $lhs:tt, toks = [, $($rest:tt)*], stack = [(except_lhs) $($stack:tt)*],) => {
        $crate::refinement! { @parse_pred ctx = $ctx, toks = [$($rest)*], stack = [(except_rhs $lhs) $($stack)*], }
    };
    (@cont_pred ctx = $ctx:tt, pred = $rhs:tt, toks = [> $($rest:tt)*], stack = [(except_rhs $lhs:tt) $($stack:tt)*],) => {
        $crate::refinement! { @cont_pred ctx = $ctx, pred = (char_except $lhs $rhs), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_pred ctx = $ctx:tt, pred = $pred:tt, toks = [> $($rest:tt)*], stack = [(each_char) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (each_char $pred), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_pred ctx = $ctx:tt, pred = $pred:tt, toks = [> $($rest:tt)*], stack = [(first_char) $($stack:tt)*],) => {
        $crate::refinement! { @cont_rule ctx = $ctx, ast = (first_char $pred), toks = [$($rest)*], stack = [$($stack)*], }
    };
    (@cont_pred ctx = $ctx:tt, pred = $pred:tt, toks = $toks:tt, stack = $stack:tt,) => {
        $crate::refinement! { @emit_tier2 ctx = $ctx, }
    };

    // ═══════════════════════════════════════════════════════════════════════════
    // Phase 4: CPS evaluation of flat `spec_canon`, `spec_admits`, `spec_carried`
    // plus static all-ASCII analysis for `broadcast proof fn lemma_carried_derived`.
    // ═══════════════════════════════════════════════════════════════════════════

    // --- 4a: `spec_canon` ---
    (@eval_canon ast = (within $min:tt $max:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (at_least $min:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (at_most $max:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (greater_than $min:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (less_than $max:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (equal_to $n:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (not $r:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (xor $a:tt $b:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (index_below $n:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (len_chars $min:tt $max:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (len_bytes $min:tt $max:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (non_empty), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (each_char $pred:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (first_char $pred:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (len_items $min:tt $max:tt), val = $val:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = $val, cont = $cont, }
    };
    (@eval_canon ast = (trim $inner:tt), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @eval_canon ast = $inner, val = ($crate::transform::spec_trim($($val)*)), cont = $cont, }
    };
    (@eval_canon ast = (ascii_lower_rule $inner:tt), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @eval_canon ast = $inner, val = ($crate::transform::spec_ascii_lowercase($($val)*)), cont = $cont, }
    };
    (@eval_canon ast = (ascii_upper_rule $inner:tt), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @eval_canon ast = $inner, val = ($crate::transform::spec_ascii_uppercase($($val)*)), cont = $cont, }
    };
    (@eval_canon ast = (and $lhs:tt $rhs:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_canon ast = $lhs, val = $val, cont = [(canon_then $rhs) $($cont)*], }
    };
    (@eval_canon ast = (or $lhs:tt $rhs:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $lhs, val = $val, cont = [(canon_or_cond $lhs $rhs $val) $($cont)*], }
    };

    // --- 4b: character predicates over `$ch:ident` ---
    (@eval_pred pred = (ascii), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ($ch <= '\u{7F}'), cont = $cont, }
    };
    (@eval_pred pred = (ascii_graphic), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ('!' <= $ch && $ch <= '~'), cont = $cont, }
    };
    (@eval_pred pred = (ascii_alphabetic), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('A' <= $ch && $ch <= 'Z') || ('a' <= $ch && $ch <= 'z')), cont = $cont, }
    };
    (@eval_pred pred = (ascii_alphanumeric), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('0' <= $ch && $ch <= '9') || ('A' <= $ch && $ch <= 'Z') || ('a' <= $ch && $ch <= 'z')), cont = $cont, }
    };
    (@eval_pred pred = (ascii_upper), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ('A' <= $ch && $ch <= 'Z'), cont = $cont, }
    };
    (@eval_pred pred = (ascii_lower), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ('a' <= $ch && $ch <= 'z'), cont = $cont, }
    };
    (@eval_pred pred = (ascii_digit), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ('0' <= $ch && $ch <= '9'), cont = $cont, }
    };
    (@eval_pred pred = (ident_char), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('0' <= $ch && $ch <= '9') || ('A' <= $ch && $ch <= 'Z') || ('a' <= $ch && $ch <= 'z') || $ch == '_'), cont = $cont, }
    };
    (@eval_pred pred = (ident_start), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('A' <= $ch && $ch <= 'Z') || ('a' <= $ch && $ch <= 'z') || $ch == '_'), cont = $cont, }
    };
    (@eval_pred pred = (ident_dash_char), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('0' <= $ch && $ch <= '9') || ('A' <= $ch && $ch <= 'Z') || ('a' <= $ch && $ch <= 'z') || $ch == '_' || $ch == '-'), cont = $cont, }
    };
    (@eval_pred pred = (non_control), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (!$crate::primitive::string::spec_is_control($ch)), cont = $cont, }
    };
    (@eval_pred pred = (printable_line), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (!$crate::primitive::string::spec_is_control($ch) && $ch != '\u{00AD}' && $ch != '\u{200B}' && $ch != '\u{200C}' && $ch != '\u{200D}' && $ch != '\u{2060}' && $ch != '\u{FEFF}'), cont = $cont, }
    };
    (@eval_pred pred = (printable_multiline), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ($ch == '\n' || (!$crate::primitive::string::spec_is_control($ch) && $ch != '\u{00AD}' && $ch != '\u{200B}' && $ch != '\u{200C}' && $ch != '\u{200D}' && $ch != '\u{2060}' && $ch != '\u{FEFF}')), cont = $cont, }
    };
    (@eval_pred pred = (hex_char), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('0' <= $ch && $ch <= '9') || ('A' <= $ch && $ch <= 'F') || ('a' <= $ch && $ch <= 'f')), cont = $cont, }
    };
    (@eval_pred pred = (hex_lower_char), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (('0' <= $ch && $ch <= '9') || ('a' <= $ch && $ch <= 'f')), cont = $cont, }
    };
    (@eval_pred pred = (char_literal ($($lit:tt)+)), ch = $ch:ident, cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($ch as ::core::primitive::u32) == ($($lit)+)), cont = $cont, }
    };
    (@eval_pred pred = (char_either $lhs:tt $rhs:tt), ch = $ch:ident, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $lhs, ch = $ch, cont = [(pred_or_lhs $rhs $ch) $($cont)*], }
    };
    (@eval_pred pred = (char_except $lhs:tt $rhs:tt), ch = $ch:ident, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $lhs, ch = $ch, cont = [(pred_except_lhs $rhs $ch) $($cont)*], }
    };

    // --- 4c: `spec_admits` ---
    (@eval_admits ast = (within ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*) && ($($val)*) <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (at_least ($($min:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*)), cont = $cont, }
    };
    (@eval_admits ast = (at_most ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*) <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (greater_than ($($min:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) < ($($val)*)), cont = $cont, }
    };
    (@eval_admits ast = (less_than ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*) < (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (equal_to ($($n:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*) == (($($n)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (not $r:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $r, val = $val, cont = [(wrap_not) $($cont)*], }
    };
    (@eval_admits ast = (xor $a:tt $b:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $a, val = $val, cont = [(xor_admits_lhs $b $val) $($cont)*], }
    };
    (@eval_admits ast = (index_below ($($n:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (0 <= ($($val)*) && ($($val)*) < (($($n)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (len_chars ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*).len() && ($($val)*).len() <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (len_bytes ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= $crate::__vstd::utf8::encode_utf8($($val)*).len() && $crate::__vstd::utf8::encode_utf8($($val)*).len() <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (non_empty), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*).len() > 0), cont = $cont, }
    };
    (@eval_admits ast = (each_char $pred:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $pred, ch = c, cont = [(wrap_forall $val c) $($cont)*], }
    };
    (@eval_admits ast = (first_char $pred:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $pred, ch = c, cont = [(wrap_first_char $val c) $($cont)*], }
    };
    (@eval_admits ast = (len_items ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*).len() && ($($val)*).len() <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_admits ast = (trim $inner:tt), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @eval_admits ast = $inner, val = ($crate::transform::spec_trim($($val)*)), cont = $cont, }
    };
    (@eval_admits ast = (ascii_lower_rule $inner:tt), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @eval_admits ast = $inner, val = ($crate::transform::spec_ascii_lowercase($($val)*)), cont = $cont, }
    };
    (@eval_admits ast = (ascii_upper_rule $inner:tt), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @eval_admits ast = $inner, val = ($crate::transform::spec_ascii_uppercase($($val)*)), cont = $cont, }
    };
    (@eval_admits ast = (and $lhs:tt $rhs:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $lhs, val = $val, cont = [(admits_and_lhs $lhs $rhs $val) $($cont)*], }
    };
    (@eval_admits ast = (or $lhs:tt $rhs:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $lhs, val = $val, cont = [(admits_or_lhs $rhs $val) $($cont)*], }
    };

    // --- 4d: `spec_carried` ---
    (@eval_carried ast = (within ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*) && ($($val)*) <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (at_least ($($min:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*)), cont = $cont, }
    };
    (@eval_carried ast = (at_most ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*) <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (greater_than ($($min:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) < ($($val)*)), cont = $cont, }
    };
    (@eval_carried ast = (less_than ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*) < (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (equal_to ($($n:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*) == (($($n)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (not $r:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $r, val = $val, cont = [(wrap_not) $($cont)*], }
    };
    (@eval_carried ast = (xor $a:tt $b:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $a, val = $val, cont = [(xor_admits_lhs $b $val) $($cont)*], }
    };
    (@eval_carried ast = (index_below ($($n:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (0 <= ($($val)*) && ($($val)*) < (($($n)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (len_chars ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*).len() && ($($val)*).len() <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (len_bytes ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= $crate::__vstd::utf8::encode_utf8($($val)*).len() && $crate::__vstd::utf8::encode_utf8($($val)*).len() <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (non_empty), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = (($($val)*).len() > 0), cont = $cont, }
    };
    (@eval_carried ast = (each_char $pred:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $pred, ch = c, cont = [(wrap_forall $val c) $($cont)*], }
    };
    (@eval_carried ast = (first_char $pred:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $pred, ch = c, cont = [(wrap_first_char $val c) $($cont)*], }
    };
    (@eval_carried ast = (len_items ($($min:tt)+) ($($max:tt)+)), val = ($($val:tt)*), cont = $cont:tt,) => {
        $crate::refinement! { @apply_expr expr = ((($($min)+) as $crate::__vstd::prelude::int) <= ($($val)*).len() && ($($val)*).len() <= (($($max)+) as $crate::__vstd::prelude::int)), cont = $cont, }
    };
    (@eval_carried ast = (trim $inner:tt), val = ($($val:tt)*), cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $inner, val = ($($val)*), cont = [(wrap_trimmed ($($val)*)) $($cont)*], }
    };
    (@eval_carried ast = (ascii_lower_rule $inner:tt), val = ($($val:tt)*), cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $inner, val = ($($val)*), cont = [(wrap_ascii_lower ($($val)*)) $($cont)*], }
    };
    (@eval_carried ast = (ascii_upper_rule $inner:tt), val = ($($val:tt)*), cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $inner, val = ($($val)*), cont = [(wrap_ascii_upper ($($val)*)) $($cont)*], }
    };
    (@eval_carried ast = (and $lhs:tt $rhs:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $lhs, val = $val, cont = [(carried_and_lhs $rhs $val) $($cont)*], }
    };
    (@eval_carried ast = (or $lhs:tt $rhs:tt), val = $val:tt, cont = [$($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $lhs, val = $val, cont = [(carried_or_lhs $rhs $val) $($cont)*], }
    };

    // --- Shared expression continuations ---
    (@apply_expr expr = $expr:tt, cont = [(canon_then $rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_canon ast = $rhs, val = $expr, cont = [$($cont)*], }
    };
    (@apply_expr expr = $cond:tt, cont = [(canon_or_cond $lhs:tt $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_canon ast = $lhs, val = $val, cont = [(canon_or_lhs $cond $rhs $val) $($cont)*], }
    };
    (@apply_expr expr = $lhs_c:tt, cont = [(canon_or_lhs $cond:tt $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_canon ast = $rhs, val = $val, cont = [(canon_or_rhs $cond $lhs_c) $($cont)*], }
    };
    (@apply_expr expr = ($($rhs_c:tt)*), cont = [(canon_or_rhs ($($cond:tt)*) ($($lhs_c:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (if $($cond)* { $($lhs_c)* } else { $($rhs_c)* }), cont = [$($cont)*], }
    };
    (@apply_expr expr = $lhs_expr:tt, cont = [(pred_or_lhs $rhs:tt $ch:ident) $($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $rhs, ch = $ch, cont = [(pred_or_rhs $lhs_expr) $($cont)*], }
    };
    (@apply_expr expr = ($($rhs_expr:tt)*), cont = [(pred_or_rhs ($($lhs_expr:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (($($lhs_expr)*) || ($($rhs_expr)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = $lhs_expr:tt, cont = [(pred_except_lhs $rhs:tt $ch:ident) $($cont:tt)*],) => {
        $crate::refinement! { @eval_pred pred = $rhs, ch = $ch, cont = [(pred_except_rhs $lhs_expr) $($cont)*], }
    };
    (@apply_expr expr = ($($rhs_expr:tt)*), cont = [(pred_except_rhs ($($lhs_expr:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (($($lhs_expr)*) && !($($rhs_expr)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = ($($pred_expr:tt)*), cont = [(wrap_forall ($($val:tt)*) $ch:ident) $($cont:tt)*],) => {
        $crate::refinement! {
            @apply_expr
            expr = (forall|i: $crate::__vstd::prelude::int| 0 <= i < ($($val)*).len() ==> ({
                let $ch = #[trigger] ($($val)*)[i];
                $($pred_expr)*
            })),
            cont = [$($cont)*],
        }
    };
    (@apply_expr expr = ($($pred_expr:tt)*), cont = [(wrap_first_char ($($val:tt)*) $ch:ident) $($cont:tt)*],) => {
        $crate::refinement! {
            @apply_expr
            expr = (($($val)*).len() == 0 || ({
                let $ch = ($($val)*)[0];
                $($pred_expr)*
            })),
            cont = [$($cont)*],
        }
    };
    (@apply_expr expr = ($($inner:tt)*), cont = [(wrap_not) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (!($($inner)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = $lhs:tt, cont = [(xor_admits_lhs $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $rhs, val = $val, cont = [(join_xor $lhs) $($cont)*], }
    };
    (@apply_expr expr = ($($rhs:tt)*), cont = [(join_xor ($($lhs:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (($($lhs)*) != ($($rhs)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = $lhs_expr:tt, cont = [(admits_and_lhs $lhs:tt $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_canon ast = $lhs, val = $val, cont = [(admits_and_canon $lhs_expr $rhs) $($cont)*], }
    };
    (@apply_expr expr = $mid_val:tt, cont = [(admits_and_canon $lhs_expr:tt $rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $rhs, val = $mid_val, cont = [(join_and $lhs_expr) $($cont)*], }
    };
    (@apply_expr expr = $lhs_expr:tt, cont = [(admits_or_lhs $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_admits ast = $rhs, val = $val, cont = [(join_or $lhs_expr) $($cont)*], }
    };
    (@apply_expr expr = ($($inner_expr:tt)*), cont = [(wrap_trimmed ($($val:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = ($crate::transform::spec_is_trimmed($($val)*) && ($($inner_expr)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = ($($inner_expr:tt)*), cont = [(wrap_ascii_lower ($($val:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = ($crate::transform::spec_is_ascii_lowercase($($val)*) && ($($inner_expr)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = ($($inner_expr:tt)*), cont = [(wrap_ascii_upper ($($val:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = ($crate::transform::spec_is_ascii_uppercase($($val)*) && ($($inner_expr)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = $lhs_expr:tt, cont = [(carried_and_lhs $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $rhs, val = $val, cont = [(join_and $lhs_expr) $($cont)*], }
    };
    (@apply_expr expr = $lhs_expr:tt, cont = [(carried_or_lhs $rhs:tt $val:tt) $($cont:tt)*],) => {
        $crate::refinement! { @eval_carried ast = $rhs, val = $val, cont = [(join_or $lhs_expr) $($cont)*], }
    };
    (@apply_expr expr = ($($rhs_expr:tt)*), cont = [(join_and ($($lhs_expr:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (($($lhs_expr)*) && ($($rhs_expr)*)), cont = [$($cont)*], }
    };
    (@apply_expr expr = ($($rhs_expr:tt)*), cont = [(join_or ($($lhs_expr:tt)*)) $($cont:tt)*],) => {
        $crate::refinement! { @apply_expr expr = (($($lhs_expr)*) || ($($rhs_expr)*)), cont = [$($cont)*], }
    };

    // Pipeline transitions between `spec_canon` -> `spec_admits` -> `spec_carried` -> `is_ascii`.
    (@apply_expr expr = $canon_expr:tt, cont = [(after_canon $ctx:tt $ast:tt $raw_id:ident $val_id:ident)],) => {
        $crate::refinement! {
            @eval_admits
            ast = $ast,
            val = ($raw_id),
            cont = [(after_admits $ctx $ast $raw_id $val_id $canon_expr)],
        }
    };
    (@apply_expr expr = $admits_expr:tt, cont = [(after_admits $ctx:tt $ast:tt $raw_id:ident $val_id:ident $canon_expr:tt)],) => {
        $crate::refinement! {
            @eval_carried
            ast = $ast,
            val = ($val_id),
            cont = [(after_carried $ctx $ast $raw_id $val_id $canon_expr $admits_expr)],
        }
    };
    (@apply_expr expr = $carried_expr:tt, cont = [(after_carried $ctx:tt $ast:tt $raw_id:ident $val_id:ident $canon_expr:tt $admits_expr:tt)],) => {
        $crate::refinement! {
            @is_ascii_rule
            ast = $ast,
            cont = [(after_ascii $ctx $raw_id $val_id $canon_expr $admits_expr $carried_expr)],
        }
    };

    // --- 4e: Static all-ASCII rule analysis ---
    (@is_ascii_rule ast = (each_char $pred:tt), cont = $cont:tt,) => {
        $crate::refinement! { @is_ascii_pred pred = $pred, cont = $cont, }
    };
    (@is_ascii_rule ast = (trim $inner:tt), cont = $cont:tt,) => {
        $crate::refinement! { @is_ascii_rule ast = $inner, cont = $cont, }
    };
    (@is_ascii_rule ast = (ascii_lower_rule $inner:tt), cont = $cont:tt,) => {
        $crate::refinement! { @is_ascii_rule ast = $inner, cont = $cont, }
    };
    (@is_ascii_rule ast = (ascii_upper_rule $inner:tt), cont = $cont:tt,) => {
        $crate::refinement! { @is_ascii_rule ast = $inner, cont = $cont, }
    };
    (@is_ascii_rule ast = (and $lhs:tt $rhs:tt), cont = [$($cont:tt)*],) => {
        $crate::refinement! { @is_ascii_rule ast = $lhs, cont = [(bool_or $rhs) $($cont)*], }
    };
    (@is_ascii_rule ast = (or $lhs:tt $rhs:tt), cont = [$($cont:tt)*],) => {
        $crate::refinement! { @is_ascii_rule ast = $lhs, cont = [(bool_and $rhs) $($cont)*], }
    };
    (@is_ascii_rule ast = $other:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_bool val = false, cont = $cont, }
    };

    (@is_ascii_pred pred = (ascii), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ascii_graphic), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ascii_alphabetic), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ascii_alphanumeric), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ascii_upper), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ascii_lower), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ascii_digit), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ident_char), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ident_start), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (ident_dash_char), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (hex_char), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (hex_lower_char), cont = $cont:tt,) => { $crate::refinement! { @apply_bool val = true, cont = $cont, } };
    (@is_ascii_pred pred = (char_either $lhs:tt $rhs:tt), cont = [$($cont:tt)*],) => {
        $crate::refinement! { @is_ascii_pred pred = $lhs, cont = [(pred_bool_and $rhs) $($cont)*], }
    };
    (@is_ascii_pred pred = (char_except $lhs:tt $_rhs:tt), cont = $cont:tt,) => {
        $crate::refinement! { @is_ascii_pred pred = $lhs, cont = $cont, }
    };
    (@is_ascii_pred pred = $other:tt, cont = $cont:tt,) => {
        $crate::refinement! { @apply_bool val = false, cont = $cont, }
    };

    (@apply_bool val = true, cont = [(bool_or $_rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @apply_bool val = true, cont = [$($cont)*], }
    };
    (@apply_bool val = false, cont = [(bool_or $rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @is_ascii_rule ast = $rhs, cont = [$($cont)*], }
    };
    (@apply_bool val = true, cont = [(bool_and $rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @is_ascii_rule ast = $rhs, cont = [$($cont)*], }
    };
    (@apply_bool val = false, cont = [(bool_and $_rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @apply_bool val = false, cont = [$($cont)*], }
    };
    (@apply_bool val = true, cont = [(pred_bool_and $rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @is_ascii_pred pred = $rhs, cont = [$($cont)*], }
    };
    (@apply_bool val = false, cont = [(pred_bool_and $_rhs:tt) $($cont:tt)*],) => {
        $crate::refinement! { @apply_bool val = false, cont = [$($cont)*], }
    };
    (@apply_bool val = $is_ascii:ident, cont = [(after_ascii $ctx:tt $raw_id:ident $val_id:ident $canon_expr:tt $admits_expr:tt $carried_expr:tt)],) => {
        $crate::refinement! {
            @emit_tier1
            ctx = $ctx,
            raw_id = $raw_id,
            val_id = $val_id,
            canon_expr = $canon_expr,
            admits_expr = $admits_expr,
            carried_expr = $carried_expr,
            is_ascii = $is_ascii,
        }
    };

    // ═══════════════════════════════════════════════════════════════════════════
    // Phase 5: Code generation — Tier 1 (flat specs) and Tier 2 (trait-projected)
    // ═══════════════════════════════════════════════════════════════════════════

    (
        @emit_tier1
        ctx = (
            [$(#[$attr:meta])*]
            [$($vis:tt)*]
            [$($spec_vis:tt)*]
            [$name:ident]
            [$inner:ty]
            $inner_ident:tt
            [$($rule:tt)+]
            $norm:tt
            $display:tt
            $try_from_str:tt
            $as_ref_targets:tt
            $proptest:tt
            $verified:tt
            $const_ctor:tt
            $weakens:tt
            $try_weakens:tt
            $error_spec:tt
        ),
        raw_id = $raw_id:ident,
        val_id = $val_id:ident,
        canon_expr = ($($canon_expr:tt)+),
        admits_expr = ($($admits_expr:tt)+),
        carried_expr = ($($carried_expr:tt)+),
        is_ascii = $is_ascii:ident,
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Flat unfolded admissibility predicate (`ARC-L3-01`, `VS-VERUS-03`).
                $($spec_vis)* spec fn spec_admits(
                    $raw_id: <$inner as $crate::kernel::Model>::M,
                ) -> bool {
                    #[allow(unused_imports)]
                    use $crate::__vstd::prelude::SpecOrd as _;
                    $($admits_expr)+
                }

                /// Flat unfolded canonicalisation function (`ARC-L3-01`, `VS-VERUS-03`).
                $($spec_vis)* spec fn spec_canon(
                    $raw_id: <$inner as $crate::kernel::Model>::M,
                ) -> <$inner as $crate::kernel::Model>::M {
                    #[allow(unused_imports)]
                    use $crate::__vstd::prelude::SpecOrd as _;
                    $($canon_expr)+
                }

                /// Flat unfolded carried-set predicate (`ARC-L3-01`, `VS-VERUS-03`).
                $($spec_vis)* spec fn spec_carried(
                    $val_id: <$inner as $crate::kernel::Model>::M,
                ) -> bool {
                    #[allow(unused_imports)]
                    use $crate::__vstd::prelude::SpecOrd as _;
                    $($carried_expr)+
                }

                /// Proves flat `Self::spec_admits` equals `<Rule as SpecRule<Inner>>::spec_admits`.
                $($vis)* proof fn lemma_flat_admits_equiv(
                    raw: <$inner as $crate::kernel::Model>::M,
                )
                    ensures
                        Self::spec_admits(raw)
                            <==> <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_admits(raw),
                {
                }

                /// Proves flat `Self::spec_canon` equals `<Rule as SpecRule<Inner>>::spec_canon`.
                $($vis)* proof fn lemma_flat_canon_equiv(
                    raw: <$inner as $crate::kernel::Model>::M,
                )
                    ensures
                        Self::spec_canon(raw)
                            == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_canon(raw),
                {
                }

                /// Proves flat `Self::spec_carried` equals `<Rule as SpecRule<Inner>>::spec_carried`.
                $($vis)* proof fn lemma_flat_carried_equiv(
                    val: <$inner as $crate::kernel::Model>::M,
                )
                    ensures
                        Self::spec_carried(val)
                            <==> <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_carried(val),
                {
                }
            }
        }

        $crate::refinement! {
            @emit_ascii_derived
            vis = [$($vis)*],
            name = [$name],
            is_ascii = $is_ascii,
        }

        $crate::refinement! {
            @emit_common
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            inner_ident = $inner_ident,
            rule = [$($rule)+],
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
        }
    };

    (
        @emit_tier2
        ctx = (
            [$(#[$attr:meta])*]
            [$($vis:tt)*]
            [$($spec_vis:tt)*]
            [$name:ident]
            [$inner:ty]
            $inner_ident:tt
            [$($rule:tt)+]
            $norm:tt
            $display:tt
            $try_from_str:tt
            $as_ref_targets:tt
            $proptest:tt
            $verified:tt
            $const_ctor:tt
            $weakens:tt
            $try_weakens:tt
            $error_spec:tt
        ),
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Trait-projected admissibility predicate (`ARC-L3-01` Tier 2).
                $($spec_vis)* spec fn spec_admits(
                    raw: <$inner as $crate::kernel::Model>::M,
                ) -> bool {
                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_admits(raw)
                }

                /// Trait-projected canonicalisation function (`ARC-L3-01` Tier 2).
                $($spec_vis)* spec fn spec_canon(
                    raw: <$inner as $crate::kernel::Model>::M,
                ) -> <$inner as $crate::kernel::Model>::M {
                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_canon(raw)
                }

                /// Trait-projected carried-set predicate (`ARC-L3-01` Tier 2).
                $($spec_vis)* spec fn spec_carried(
                    val: <$inner as $crate::kernel::Model>::M,
                ) -> bool {
                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_carried(val)
                }

                /// Reveal helper relating `Self`'s projected specifications to
                /// `<Rule as SpecRule<Inner>>` (`ARC-L3-01` Tier 2).
                $($vis)* proof fn lemma_reveal_spec(
                    val: <$inner as $crate::kernel::Model>::M,
                )
                    ensures
                        Self::spec_admits(val)
                            <==> <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_admits(val),
                        Self::spec_canon(val)
                            == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_canon(val),
                        Self::spec_carried(val)
                            <==> <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_carried(val),
                {
                }
            }
        }

        $crate::refinement! {
            @emit_common
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            inner_ident = $inner_ident,
            rule = [$($rule)+],
            norm = $norm,
            display = $display,
            try_from_str = $try_from_str,
            as_ref_targets = $as_ref_targets,
            proptest = $proptest,
            verified = $verified,
            const_ctor = $const_ctor,
            weakens = $weakens,
            try_weakens = $try_weakens,
            error_spec = $error_spec,
        }
    };

    // Derived ASCII broadcast proof lemma (pure spec-level, zero runtime code).
    (@emit_ascii_derived vis = [$($vis:tt)*], name = [$name:ident], is_ascii = true,) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Pure spec-level broadcast proof lemma surfacing derived ASCII
                /// facts: every carried value consists solely of 7-bit ASCII
                /// scalars whose UTF-8 byte length equals its character length
                /// (`ARC-L3-01`, `VS-VERUS-03`).
                $($vis)* broadcast proof fn lemma_carried_derived(
                    val: $crate::__vstd::seq::Seq<char>,
                )
                    requires
                        #[trigger] Self::spec_carried(val),
                    ensures
                        $crate::__vstd::utf8::is_ascii_chars(val),
                        $crate::__vstd::utf8::encode_utf8(val).len() == val.len(),
                {
                    assert($crate::__vstd::utf8::is_ascii_chars(val));
                    $crate::__vstd::utf8::is_ascii_chars_encode_utf8(val);
                }
            }
        }
    };
    (@emit_ascii_derived vis = [$($vis:tt)*], name = [$name:ident], is_ascii = false,) => {};

    // ─── Shared carrier, methods, trait impls, clauses, and error block ──────
    (
        @emit_common
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = $inner_ident:tt,
        rule = [$($rule:tt)+],
        norm = $norm:tt,
        display = $display:tt,
        try_from_str = $try_from_str:tt,
        as_ref_targets = $as_ref_targets:tt,
        proptest = $proptest:tt,
        verified = [$($vtrait:ident),*],
        const_ctor = $const_ctor:tt,
        weakens = [$($weakens:tt)*],
        try_weakens = [$($try_weakens:tt)*],
        error_spec = $error_spec:tt,
    ) => {
        $crate::__vstd::prelude::verus! {
            $(#[$attr])*
            #[verifier::allow(autoderive_clone_without_spec)]
            #[repr(transparent)]
            $($vis)* struct $name($crate::kernel::Refined<$inner, $($rule)+>);

            impl $crate::kernel::Model for $name {
                type M = <$inner as $crate::kernel::Model>::M;

                closed spec fn model(&self) -> Self::M {
                    $crate::kernel::Model::model(&self.0)
                }
            }

            impl $crate::kernel::StableModel for $name {}

            impl $name {
                /// Expose the carried invariant in Verus proof mode (`ARC-L3-01`).
                $($vis)* proof fn lemma_wf(tracked &self)
                    ensures
                        <$($rule)+ as $crate::kernel::SpecRule<$inner>>::rule_wf(),
                        Self::spec_carried($crate::kernel::Model::model(self)),
                {
                    self.0.lemma_carried();
                }

                /// Wrap an already verified `Refined` carrier without re-running
                /// the rule (`ARC-L3-01`, `VS-API-02`).
                #[inline]
                #[must_use]
                $($vis)* const fn from_refined(
                    refined: $crate::kernel::Refined<$inner, $($rule)+>,
                ) -> (out: Self)
                    ensures
                        $crate::kernel::Model::model(&out)
                            == $crate::kernel::Model::model(&refined),
                        Self::spec_carried($crate::kernel::Model::model(&out)),
                {
                    proof {
                        refined.lemma_carried();
                    }
                    Self(refined)
                }

                /// Borrow the underlying `Refined` carrier.
                #[inline]
                #[must_use]
                $($vis)* const fn as_refined(&self) -> (ret: &$crate::kernel::Refined<$inner, $($rule)+>)
                    ensures
                        $crate::kernel::Model::model(ret)
                            == $crate::kernel::Model::model(self),
                        Self::spec_carried($crate::kernel::Model::model(ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    &self.0
                }

                /// Consume the domain newtype and return the underlying `Refined` carrier.
                #[inline]
                #[must_use]
                #[allow(
                    clippy::allow_attributes,
                    clippy::missing_const_for_fn,
                    reason = "macro-generated into_refined handles both Copy and Drop carriers"
                )]
                $($vis)* fn into_refined(self) -> (ret: $crate::kernel::Refined<$inner, $($rule)+>)
                    ensures
                        $crate::kernel::Model::model(&ret)
                            == $crate::kernel::Model::model(&self),
                        Self::spec_carried($crate::kernel::Model::model(&ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    self.0
                }

                /// Const-compatible shared borrow of the inner value.
                #[inline]
                #[must_use]
                $($vis)* const fn as_inner(&self) -> (ret: &$inner)
                    ensures
                        $crate::kernel::Model::model(ret)
                            == $crate::kernel::Model::model(self),
                        Self::spec_carried($crate::kernel::Model::model(ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    self.0.as_inner()
                }

                /// Consume the wrapper and return the inner value.
                ///
                /// In ordinary Rust this erases the type-level proof; in Verus
                /// the postcondition retains `Self::spec_carried(ret.model())`.
                #[inline]
                #[must_use]
                $($vis)* fn into_inner(self) -> (ret: $inner)
                    ensures
                        $crate::kernel::Model::model(&ret)
                            == $crate::kernel::Model::model(&self),
                        Self::spec_carried($crate::kernel::Model::model(&ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    self.0.into_inner()
                }
            }
        }

        $crate::refinement! {
            @emit_ctor_and_error
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            inner_ident = $inner_ident,
            rule = [$($rule)+],
            norm = $norm,
            const_ctor = $const_ctor,
            try_from_str = $try_from_str,
            error_spec = $error_spec,
        }

        $crate::refinement! {
            @emit_display
            name = [$name],
            flag = $display,
        }

        $crate::refinement! {
            @emit_as_ref
            name = [$name],
            inner = [$inner],
            targets = $as_ref_targets,
        }

        $crate::refinement! {
            @emit_verified_list
            traits = [$($vtrait),*],
            name = [$name],
            inner = [$inner],
        }

        $crate::refinement! {
            @emit_weakens
            vis = [$($vis)*],
            name = [$name],
            weakens = [$($weakens)*],
        }

        $crate::refinement! {
            @emit_try_weakens
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            try_weakens = [$($try_weakens)*],
        }

        $crate::refinement! {
            @emit_proptest
            name = [$name],
            inner = [$inner],
            rule = [$($rule)+],
            flag = $proptest,
        }
    };

    // ─── Constructors, `TryFrom`, error block, and `serde` dispatch ──────────

    // Simple form, standard (non-const) `try_new`.
    (
        @emit_ctor_and_error
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = $inner_ident:tt,
        rule = [$($rule:tt)+],
        norm = $norm:tt,
        const_ctor = [none],
        try_from_str = $try_from_str:tt,
        error_spec = [none],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Narrow `raw` according to the refinement rule and wrap the
                /// canonicalised result (`VS-VERUS-03`).
                ///
                /// # Errors
                ///
                /// Returns the rule's structured error when `raw` is not admissible.
                #[inline]
                $($vis)* fn try_new(
                    raw: $inner,
                ) -> (res: ::core::result::Result<
                    Self,
                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error,
                >)
                    ensures
                        res.is_ok() <==> Self::spec_admits($crate::kernel::Model::model(&raw)),
                        match res {
                            ::core::result::Result::Ok(v) => $crate::kernel::Model::model(&v)
                                == Self::spec_canon($crate::kernel::Model::model(&raw))
                                && Self::spec_carried($crate::kernel::Model::model(&v)),
                            ::core::result::Result::Err(e) => $crate::kernel::Model::model(&e)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    $crate::kernel::Model::model(&raw),
                                ),
                        },
                {
                    match $crate::kernel::Refined::<$inner, $($rule)+>::try_new(raw) {
                        ::core::result::Result::Ok(refined) => ::core::result::Result::Ok(
                            Self::from_refined(refined),
                        ),
                        ::core::result::Result::Err(err) => ::core::result::Result::Err(err),
                    }
                }
            }
        }

        impl ::core::convert::TryFrom<$inner> for $name {
            type Error = <$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error;

            #[inline]
            fn try_from(raw: $inner) -> ::core::result::Result<Self, Self::Error> {
                Self::try_new(raw)
            }
        }

        $crate::refinement! {
            @emit_try_from_str
            name = [$name],
            inner = [$inner],
            error_ty = [<$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error],
            flag = $try_from_str,
        }

        $crate::__vs_emit_serde!(refinement $name, $inner, $($rule)+);
    };

    // Simple form, explicit `const try_new = path;`
    (
        @emit_ctor_and_error
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = $inner_ident:tt,
        rule = [$($rule:tt)+],
        norm = $norm:tt,
        const_ctor = [path($cpath:path)],
        try_from_str = $try_from_str:tt,
        error_spec = [none],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Const-capable narrowing constructor forwarding to the rule's
                /// `const fn` constructor (`ARC-L3-01`, `VS-VERUS-03`).
                ///
                /// # Errors
                ///
                /// Returns the rule's structured error when `raw` is not admissible.
                #[inline]
                $($vis)* const fn try_new(
                    raw: $inner,
                ) -> (res: ::core::result::Result<
                    Self,
                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error,
                >)
                    ensures
                        res.is_ok() <==> Self::spec_admits($crate::kernel::Model::model(&raw)),
                        match res {
                            ::core::result::Result::Ok(v) => $crate::kernel::Model::model(&v)
                                == Self::spec_canon($crate::kernel::Model::model(&raw))
                                && Self::spec_carried($crate::kernel::Model::model(&v)),
                            ::core::result::Result::Err(e) => $crate::kernel::Model::model(&e)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    $crate::kernel::Model::model(&raw),
                                ),
                        },
                {
                    match $cpath(raw) {
                        ::core::result::Result::Ok(refined) => ::core::result::Result::Ok(
                            Self::from_refined(refined),
                        ),
                        ::core::result::Result::Err(err) => ::core::result::Result::Err(err),
                    }
                }
            }
        }

        impl ::core::convert::TryFrom<$inner> for $name {
            type Error = <$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error;

            #[inline]
            fn try_from(raw: $inner) -> ::core::result::Result<Self, Self::Error> {
                Self::try_new(raw)
            }
        }

        $crate::refinement! {
            @emit_try_from_str
            name = [$name],
            inner = [$inner],
            error_ty = [<$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error],
            flag = $try_from_str,
        }

        $crate::__vs_emit_serde!(refinement $name, $inner, $($rule)+);
    };

    // Simple form, auto-resolved `const try_new;` (`IndexBelow` / `Within`).
    (
        @emit_ctor_and_error
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = $inner_ident:tt,
        rule = [$($rule:tt)+],
        norm = $norm:tt,
        const_ctor = [auto],
        try_from_str = $try_from_str:tt,
        error_spec = [none],
    ) => {
        $crate::refinement! {
            @resolve_const_ctor
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            inner_ident = $inner_ident,
            rule = [$($rule)+],
            norm = $norm,
            try_from_str = $try_from_str,
        }
    };

    // Error-block form (standard `try_new` routed through `MapErr::try_new_refined`).
    (
        @emit_ctor_and_error
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = $inner_ident:tt,
        rule = [$($rule:tt)+],
        norm = $norm:tt,
        const_ctor = [none],
        try_from_str = $try_from_str:tt,
        error_spec = [some($eattrs:tt, $source:ty, $evis:tt, $espec_vis:tt, $error:ident, [$($ebody:tt)+])],
    ) => {
        $crate::refinement! {
            @error_block
            attrs = $eattrs,
            vis = $evis,
            spec_vis = $espec_vis,
            name = [$name],
            error = [$error],
            source = [$source],
            inner = [$inner],
            rule = [$($rule)+],
            formatter = [__vs_fmt],
            variants = [],
            displays = [],
            spec_arms = [],
            total_arms = [],
            wire_arms = [],
            body = [$($ebody)+],
        }

        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Narrow `raw` according to the refinement rule and map any
                /// rejection into the domain error via `MapErr` (`VS-VERUS-03`,
                /// `VS-VERUS-05`).
                ///
                /// # Errors
                ///
                /// Returns the domain error declared in this type's `error`
                /// block when `raw` is not admissible.
                #[inline]
                $($vis)* fn try_new(
                    raw: $inner,
                ) -> (res: ::core::result::Result<Self, $error>)
                    ensures
                        res.is_ok() <==> Self::spec_admits($crate::kernel::Model::model(&raw)),
                        match res {
                            ::core::result::Result::Ok(v) => $crate::kernel::Model::model(&v)
                                == Self::spec_canon($crate::kernel::Model::model(&raw))
                                && Self::spec_carried($crate::kernel::Model::model(&v)),
                            ::core::result::Result::Err(e) => e
                                == <$error as $crate::kernel::VerifiedErrorMapper<
                                    $inner,
                                    $($rule)+,
                                >>::spec_map_error(
                                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                        $crate::kernel::Model::model(&raw),
                                    ),
                                ) && exists|src_err: $source|
                                    $crate::kernel::Model::model(&src_err)
                                        == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                            $crate::kernel::Model::model(&raw),
                                        ),
                        },
                {
                    match $crate::composition::MapErr::<$($rule)+, $error>::try_new_refined(raw) {
                        ::core::result::Result::Ok(refined) => ::core::result::Result::Ok(
                            Self::from_refined(refined),
                        ),
                        ::core::result::Result::Err(err) => ::core::result::Result::Err(err),
                    }
                }
            }
        }

        impl ::core::convert::TryFrom<$inner> for $name {
            type Error = $error;

            #[inline]
            fn try_from(raw: $inner) -> ::core::result::Result<Self, Self::Error> {
                Self::try_new(raw)
            }
        }

        $crate::refinement! {
            @emit_try_from_str
            name = [$name],
            inner = [$inner],
            error_ty = [$error],
            flag = $try_from_str,
        }
    };

    // Error-block form + `const try_new` is rejected (use simple form for `const try_new`).
    (
        @emit_ctor_and_error
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = $inner_ident:tt,
        rule = [$($rule:tt)+],
        norm = $norm:tt,
        const_ctor = $other_const:tt,
        try_from_str = $try_from_str:tt,
        error_spec = [some($($es:tt)*)],
    ) => {
        ::core::compile_error!(
            "refinement!: `const try_new` is supported only on the simple form (without an `error` block)"
        );
    };

    // ─── Auto-resolution for `const try_new;` ────────────────────────────────
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [usize],
        rule = [$($rule:tt)+],
        norm = [IndexBelow < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! {
            @emit_const_simple
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            rule = [$($rule)+],
            call = [<$($rule)+>::try_new],
            try_from_str = $try_from_str,
        }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [i8],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_i8], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [i16],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_i16], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [i32],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_i32], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [i64],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_i64], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [i128],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_i128], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [isize],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_isize], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [u8],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_u8], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [u16],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_u16], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [u32],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_u32], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [u64],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_u64], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        inner_ident = [usize],
        rule = [$($rule:tt)+],
        norm = [Within < $($rest:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::refinement! { @emit_const_simple vis = [$($vis)*], name = [$name], inner = [$inner], rule = [$($rule)+], call = [<$($rule)+>::try_new_usize], try_from_str = $try_from_str, }
    };
    (
        @resolve_const_ctor
        $($rest:tt)*
    ) => {
        ::core::compile_error!(
            "refinement!: `const try_new;` auto-dispatch supports `Within<MIN, MAX>` (i8..=i128/isize/u8..=u64/usize) and `IndexBelow<N>` (usize); for other const rules use `const try_new = path::to::const_fn;`"
        );
    };

    (
        @emit_const_simple
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
        call = [$($call:tt)+],
        try_from_str = $try_from_str:tt,
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Const-capable narrowing constructor (`ARC-L3-01`, `VS-VERUS-03`).
                ///
                /// # Errors
                ///
                /// Returns the rule's structured error when `raw` is not admissible.
                #[inline]
                $($vis)* const fn try_new(
                    raw: $inner,
                ) -> (res: ::core::result::Result<
                    Self,
                    <$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error,
                >)
                    ensures
                        res.is_ok() <==> Self::spec_admits($crate::kernel::Model::model(&raw)),
                        match res {
                            ::core::result::Result::Ok(v) => $crate::kernel::Model::model(&v)
                                == Self::spec_canon($crate::kernel::Model::model(&raw))
                                && Self::spec_carried($crate::kernel::Model::model(&v)),
                            ::core::result::Result::Err(e) => $crate::kernel::Model::model(&e)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    $crate::kernel::Model::model(&raw),
                                ),
                        },
                {
                    match $($call)+(raw) {
                        ::core::result::Result::Ok(refined) => ::core::result::Result::Ok(
                            Self::from_refined(refined),
                        ),
                        ::core::result::Result::Err(err) => ::core::result::Result::Err(err),
                    }
                }
            }
        }

        impl ::core::convert::TryFrom<$inner> for $name {
            type Error = <$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error;

            #[inline]
            fn try_from(raw: $inner) -> ::core::result::Result<Self, Self::Error> {
                Self::try_new(raw)
            }
        }

        $crate::refinement! {
            @emit_try_from_str
            name = [$name],
            inner = [$inner],
            error_ty = [<$($rule)+ as $crate::kernel::SpecRule<$inner>>::Error],
            flag = $try_from_str,
        }

        $crate::__vs_emit_serde!(refinement $name, $inner, $($rule)+);
    };

    // ─── Optional bridges: Display, TryFrom<&str>, AsRef<str>, verified(...) ──

    (@emit_display name = [$name:ident], flag = [true],) => {
        impl ::core::fmt::Display for $name {
            #[inline]
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::fmt::Display::fmt(self.as_inner(), f)
            }
        }
    };
    (@emit_display name = [$name:ident], flag = [false],) => {};

    (@emit_try_from_str name = [$name:ident], inner = [$inner:ty], error_ty = [$err:ty], flag = [true],) => {
        impl ::core::convert::TryFrom<&str> for $name {
            type Error = $err;

            #[inline]
            fn try_from(raw: &str) -> ::core::result::Result<Self, Self::Error> {
                Self::try_new(<$inner as ::core::convert::From<&str>>::from(raw))
            }
        }
    };
    (@emit_try_from_str name = [$name:ident], inner = [$inner:ty], error_ty = [$err:ty], flag = [false],) => {};

    (@emit_as_ref name = [$name:ident], inner = [$inner:ty], targets = [],) => {
        $crate::__vstd::prelude::verus! {
            impl ::core::convert::AsRef<$inner> for $name {
                #[inline]
                fn as_ref(&self) -> &$inner {
                    self.as_inner()
                }
            }
        }
    };
    (@emit_as_ref name = [$name:ident], inner = [$inner:ty], targets = [$($target:ty),+],) => {
        $(
            impl ::core::convert::AsRef<$target> for $name {
                #[inline]
                fn as_ref(&self) -> &$target {
                    ::core::convert::AsRef::<$target>::as_ref(self.as_inner())
                }
            }
        )+
    };

    (@emit_proptest name = [$name:ident], inner = [$inner:ty], rule = [$($rule:tt)+], flag = [true],) => {
        $crate::__vs_emit_proptest!(refinement $name, $inner, $($rule)+);
    };
    (@emit_proptest name = [$name:ident], inner = [$inner:ty], rule = [$($rule:tt)+], flag = [false],) => {};

    // `verified(Clone, Eq, Ord)` impls.
    (@emit_verified_list traits = [], name = [$name:ident], inner = [$inner:ty],) => {};
    (@emit_verified_list traits = [$first:ident $(, $rest:ident)*], name = [$name:ident], inner = [$inner:ty],) => {
        $crate::refinement! { @emit_verified trait = [$first], name = [$name], inner = [$inner], }
        $crate::refinement! { @emit_verified_list traits = [$($rest),*], name = [$name], inner = [$inner], }
    };
    (@emit_verified trait = [Clone], name = [$name:ident], inner = [$inner:ty],) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedClone for $name {
                #[inline]
                fn verified_clone(&self) -> (out: Self) {
                    Self($crate::kernel::VerifiedClone::verified_clone(&self.0))
                }
            }
        }
    };
    (@emit_verified trait = [Eq], name = [$name:ident], inner = [$inner:ty],) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedEq for $name {
                #[inline]
                fn verified_eq(&self, other: &Self) -> (eq: bool) {
                    $crate::kernel::VerifiedEq::verified_eq(&self.0, &other.0)
                }
            }
        }
    };
    (@emit_verified trait = [Ord], name = [$name:ident], inner = [$inner:ty],) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedOrd for $name {
                open spec fn spec_lt(a: Self::M, b: Self::M) -> bool {
                    <$inner as $crate::kernel::VerifiedOrd>::spec_lt(a, b)
                }

                proof fn lemma_ord_irreflexive(a: Self::M) {
                    <$inner as $crate::kernel::VerifiedOrd>::lemma_ord_irreflexive(a);
                }

                proof fn lemma_ord_transitive(a: Self::M, b: Self::M, c: Self::M) {
                    <$inner as $crate::kernel::VerifiedOrd>::lemma_ord_transitive(a, b, c);
                }

                proof fn lemma_ord_total(a: Self::M, b: Self::M) {
                    <$inner as $crate::kernel::VerifiedOrd>::lemma_ord_total(a, b);
                }

                #[inline]
                fn verified_cmp(&self, other: &Self) -> (ord: ::core::cmp::Ordering) {
                    $crate::kernel::VerifiedOrd::verified_cmp(&self.0, &other.0)
                }
            }
        }
    };
    (@emit_verified trait = [$other:ident], name = [$name:ident], inner = [$inner:ty],) => {
        ::core::compile_error!(
            "refinement!: verified(...) supports only `Clone`, `Eq`, and `Ord`"
        );
    };

    // ─── Cross-module `weaken` and `try_weaken` bridges ──────────────────────
    (@emit_weakens vis = [$($vis:tt)*], name = [$name:ident], weakens = [],) => {};
    (
        @emit_weakens
        vis = [$($vis:tt)*],
        name = [$name:ident],
        weakens = [($method:ident, $target:ty), $($rest:tt)*],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Zero-check weakening along a sealed library `Implies` edge
                /// (`VS-API-02`, `ARC-L3-01`).
                #[inline]
                #[must_use]
                $($vis)* fn $method(self) -> (out: $target)
                    ensures
                        Self::spec_carried($crate::kernel::Model::model(&self)),
                        $crate::kernel::Model::model(&out)
                            == $crate::kernel::Model::model(&self),
                        <$target>::spec_carried($crate::kernel::Model::model(&out)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    let out = <$target>::from_refined(self.0.weaken());
                    proof {
                        out.lemma_wf();
                    }
                    out
                }
            }
        }

        $crate::refinement! {
            @emit_weakens
            vis = [$($vis)*],
            name = [$name],
            weakens = [$($rest)*],
        }
    };

    (@emit_try_weakens vis = [$($vis:tt)*], name = [$name:ident], inner = [$inner:ty], try_weakens = [],) => {};
    (
        @emit_try_weakens
        vis = [$($vis:tt)*],
        name = [$name:ident],
        inner = [$inner:ty],
        try_weakens = [($method:ident, $target:ty), $($rest:tt)*],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Checked weakening for custom user rules (`VS-API-02`, `ARC-L3-01`).
                ///
                /// Re-validates via the target domain type's `try_new` in
                /// ordinary Rust while Verus callers can prove `res.is_ok()`
                /// statically from a custom implication lemma.
                ///
                /// # Errors
                ///
                /// Returns the target domain type's error if the inner value
                /// is rejected by the target rule.
                #[inline]
                $($vis)* fn $method(
                    self,
                ) -> (res: ::core::result::Result<
                    $target,
                    <$target as ::core::convert::TryFrom<$inner>>::Error,
                >)
                    ensures
                        Self::spec_carried($crate::kernel::Model::model(&self)),
                        res.is_ok() <==> <$target>::spec_admits($crate::kernel::Model::model(&self)),
                        match res {
                            ::core::result::Result::Ok(v) => $crate::kernel::Model::model(&v)
                                == <$target>::spec_canon($crate::kernel::Model::model(&self))
                                && <$target>::spec_carried($crate::kernel::Model::model(&v)),
                            ::core::result::Result::Err(_) => true,
                        },
                {
                    <$target>::try_new(self.into_inner())
                }
            }
        }

        $crate::refinement! {
            @emit_try_weakens
            vis = [$($vis)*],
            name = [$name],
            inner = [$inner],
            try_weakens = [$($rest)*],
        }
    };

    // ─── Error-block parser, wildcard checker, and `VerifiedErrorMapper` ─────

    // Recursive-descent fail-closed allowlist checker across ALL `|`-separated
    // branches, parenthesized groups, tuples, array/slice patterns, reference
    // prefixes, and `@`-bindings of `unreachable`.
    //
    // Semantics (allowlist polarity — fails closed on any unrecognized shape):
    // - `P1 | P2 | ...` is rejected iff ANY branch is rejected (OR-fold).
    // - Non-empty `(...)` and `[...]` are rejected iff EVERY top-level
    //   comma-separated element is rejected (AND-fold; 1-element grouped
    //   pattern `(Q)` reduces to `Q`). Empty `()` and `[]` fail closed.
    // - Leading `&` / `&&` / `&mut` / `&&mut` and `[ref] [mut] ident @`
    //   prefixes are stripped iteratively.
    // - ONLY explicitly allowlisted refutable forms are accepted (`val = false`):
    //   - `true`, `false`, and scalar literals (`$lit:literal`, `- $lit:literal`);
    //   - qualified enum-variant paths with optional external-crate root
    //     `::krate::` and zero or more leading module-root segments (`crate::`,
    //     `self::`, `super::`) — none of which count toward the segment
    //     minimum — followed by AT LEAST TWO `::`-separated identifier segments
    //     (with optional turbofish `::<...>` on non-terminal segments),
    //     optionally followed by a single `{ ... }` or `( ... )` payload group
    //     and nothing else.
    // - Macro invocations (`path!(...)`, `path![...]`, `path!{...}`) at any
    //   evaluated segment position emit an immediate `compile_error!`.
    // - Every other token sequence (including `_`, `..`, bare bindings,
    //   single-segment structs `Body { .. }` / `Body(..)` / `Body(_)`,
    //   module-root or external-crate-root single-segment paths
    //   `crate::Body { .. }` / `self::Body(..)` / `super::Body { .. }` /
    //   `::Body { .. }` / `::krate::Body { .. }`, and range patterns) fails
    //   closed (`val = true`).
    (@check_residual_no_wildcard toks = [$($toks:tt)+],) => {
        $crate::refinement! {
            @res_top_or
            cur = [],
            rest = [$($toks)+],
        }
    };

    // Top-level `|` splitter: dispatches each top-level `|`-separated branch
    // as an independent item-position check and skips standard non-module-root
    // two-segment variants in one step so recursion depth stays minimal even
    // for large `unreachable` lists.
    (@res_top_or cur = [], rest = [| $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [], rest = [$($rest)*], }
    };
    // Never fast-path module-root prefixes (`crate::`, `self::`, `super::`).
    (@res_top_or cur = [], rest = [crate $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [crate], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [self $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [self], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [super $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [super], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [$ty:ident :: $var:ident { $($f:tt)* } | $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [$ty:ident :: $var:ident ( $($f:tt)* ) | $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [$ty:ident :: $var:ident | $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [$ty:ident :: $var:ident { $($f:tt)* } $(,)?],) => {};
    (@res_top_or cur = [], rest = [$ty:ident :: $var:ident ( $($f:tt)* ) $(,)?],) => {};
    (@res_top_or cur = [], rest = [$ty:ident :: $var:ident $(,)?],) => {};
    (@res_top_or cur = [$($cur:tt)+], rest = [| $($rest:tt)*],) => {
        $crate::refinement! { @res_branch toks = [$($cur)+], cont = [(done)], }
        $crate::refinement! { @res_top_or cur = [], rest = [$($rest)*], }
    };
    (@res_top_or cur = [], rest = [$(,)?],) => {
        ::core::compile_error!(
            "refinement!: `unreachable` requires an explicit list of qualified residual source variants; empty or trailing-`|` residual patterns are forbidden"
        );
    };
    (@res_top_or cur = [$($cur:tt)+], rest = [$(,)?],) => {
        $crate::refinement! { @res_branch toks = [$($cur)+], cont = [(done)], }
    };
    (@res_top_or cur = [$($cur:tt)*], rest = [$head:tt $($rest:tt)*],) => {
        $crate::refinement! { @res_top_or cur = [$($cur)* $head], rest = [$($rest)*], }
    };

    // Single-pass element/or-pattern scanner inside non-empty `(...)` and `[...]`:
    // OR-folds `|`-alternatives within each element (`or_hit`) and AND-folds
    // across `,`-separated elements, tracking `<...>` angle depth so generic
    // commas (e.g. `MyErr::<A, B>::Bad | _`) are never mistaken for tuple commas.
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [| $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    // Never fast-path module-root prefixes (`crate::`, `self::`, `super::`).
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [crate $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [crate], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [self $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [self], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [super $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [super], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    // Fast-path qualified two-segment variants inside `(...)` and `[...]`.
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [$ty:ident :: $var:ident { $($f:tt)* } | $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [$ty:ident :: $var:ident ( $($f:tt)* ) | $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [$ty:ident :: $var:ident | $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = $or_hit, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = false, cur = [], depth = [], rest = [$ty:ident :: $var:ident { $($f:tt)* } , $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_seq or_hit = false, cur = [], depth = [], rest = [$ty:ident :: $var:ident ( $($f:tt)* ) , $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_seq or_hit = false, cur = [], depth = [], rest = [$ty:ident :: $var:ident , $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_seq or_hit = true, cur = [], depth = [], rest = [$ty:ident :: $var:ident { $($f:tt)* } , $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = false, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = true, cur = [], depth = [], rest = [$ty:ident :: $var:ident ( $($f:tt)* ) , $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = false, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = true, cur = [], depth = [], rest = [$ty:ident :: $var:ident , $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = false, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [$ty:ident :: $var:ident { $($f:tt)* }], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = $or_hit, cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [$ty:ident :: $var:ident ( $($f:tt)* )], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = $or_hit, cont = $cont, }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [$ty:ident :: $var:ident], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = $or_hit, cont = $cont, }
    };
    // General `|` alternative boundary at `depth = []`.
    (@res_seq or_hit = true, cur = [$($cur:tt)+], depth = [], rest = [| $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = true, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = false, cur = [$($cur:tt)+], depth = [], rest = [| $($rest:tt)*], cont = [$($cont:tt)*],) => {
        $crate::refinement! {
            @res_branch
            toks = [$($cur)+],
            cont = [(seq_or [$($rest)*]) $($cont)*],
        }
    };
    // General `,` element boundary at `depth = []`.
    (@res_seq or_hit = true, cur = [$($cur:tt)+], depth = [], rest = [, $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = false, cur = [], depth = [], rest = [$($rest)*], cont = $cont, }
    };
    (@res_seq or_hit = false, cur = [$($cur:tt)+], depth = [], rest = [, $($rest:tt)*], cont = [$($cont:tt)*],) => {
        $crate::refinement! {
            @res_branch
            toks = [$($cur)+],
            cont = [(seq_and [$($rest)*]) $($cont)*],
        }
    };
    // End of group: empty remainder after a trailing comma (all prior elements were catch-alls).
    (@res_seq or_hit = $or_hit:ident, cur = [], depth = [], rest = [], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_seq or_hit = true, cur = [$($cur:tt)+], depth = [$($depth:tt)*], rest = [], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_seq or_hit = false, cur = [$($cur:tt)+], depth = [$($depth:tt)*], rest = [], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($cur)+], cont = $cont, }
    };
    // Angle-bracket depth tracking for generic commas inside `<...>`.
    (@res_seq or_hit = $or_hit:ident, cur = [$($cur:tt)*], depth = [$($depth:tt)*], rest = [<< $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! {
            @res_seq
            or_hit = $or_hit,
            cur = [$($cur)* <<],
            depth = [() () $($depth)*],
            rest = [$($rest)*],
            cont = $cont,
        }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [$($cur:tt)*], depth = [$($depth:tt)*], rest = [< $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! {
            @res_seq
            or_hit = $or_hit,
            cur = [$($cur)* <],
            depth = [() $($depth)*],
            rest = [$($rest)*],
            cont = $cont,
        }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [$($cur:tt)*], depth = [() $($depth:tt)*], rest = [> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! {
            @res_seq
            or_hit = $or_hit,
            cur = [$($cur)* >],
            depth = [$($depth)*],
            rest = [$($rest)*],
            cont = $cont,
        }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [$($cur:tt)*], depth = [() () $($depth:tt)*], rest = [>> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! {
            @res_seq
            or_hit = $or_hit,
            cur = [$($cur)* >>],
            depth = [$($depth)*],
            rest = [$($rest)*],
            cont = $cont,
        }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [$($cur:tt)*], depth = [() $($depth:tt)*], rest = [>> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! {
            @res_seq
            or_hit = $or_hit,
            cur = [$($cur)* >>],
            depth = [],
            rest = [$($rest)*],
            cont = $cont,
        }
    };
    (@res_seq or_hit = $or_hit:ident, cur = [$($cur:tt)*], depth = [$($depth:tt)*], rest = [$head:tt $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! {
            @res_seq
            or_hit = $or_hit,
            cur = [$($cur)* $head],
            depth = [$($depth)*],
            rest = [$($rest)*],
            cont = $cont,
        }
    };

    // Single `|`-free, `,`-free pattern branch evaluator (allowlist polarity:
    // ONLY explicitly allowlisted refutable patterns yield `val = false`;
    // every unrecognized or single-segment shape fails closed to `val = true`).
    (@res_branch toks = [&& mut $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [&& $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [& mut $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [& $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [ref mut $ident:ident @ $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [ref $ident:ident @ $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [mut $ident:ident @ $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    (@res_branch toks = [$ident:ident @ $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_branch toks = [$($rest)+], cont = $cont, }
    };
    // Allowlisted refutable literal patterns.
    (@res_branch toks = [true], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_branch toks = [false], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_branch toks = [$lit:literal], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_branch toks = [- $lit:literal], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    // Non-empty grouped / tuple / array / slice patterns (recursively checked;
    // empty `()` and `[]` are NOT allowlisted and fail closed).
    (@res_branch toks = [($($inner:tt)+)], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = false, cur = [], depth = [], rest = [$($inner)+], cont = $cont, }
    };
    (@res_branch toks = [[$($inner:tt)+]], cont = $cont:tt,) => {
        $crate::refinement! { @res_seq or_hit = false, cur = [], depth = [], rest = [$($inner)+], cont = $cont, }
    };
    // Module-root prefixes must never hit the two-segment variant fast paths.
    (@res_branch toks = [crate $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_start toks = [crate $($rest)+], cont = $cont, }
    };
    (@res_branch toks = [self $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_start toks = [self $($rest)+], cont = $cont, }
    };
    (@res_branch toks = [super $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_start toks = [super $($rest)+], cont = $cont, }
    };
    // Fast-path for standard non-module-root two-segment qualified enum
    // variants (no macro `!`).
    (@res_branch toks = [$ty:ident :: $var:ident], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_branch toks = [$ty:ident :: $var:ident { $($fields:tt)* }], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_branch toks = [$ty:ident :: $var:ident ( $($fields:tt)* )], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    // All remaining shapes must pass the fail-closed qualified-variant grammar.
    (@res_branch toks = [$($other:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_start toks = [$($other)+], cont = $cont, }
    };

    // Fail-closed allowlist grammar for qualified enum-variant paths.
    //
    // Accepts ONLY:
    //   `[::krate::]? (crate:: | self:: | super::)* Seg0 (::<...>)? :: Seg1 (::<...> :: SegN)* ({...} | (...))?`
    // where `Seg0` and `Seg1` are non-root identifiers (at least two
    // `::`-separated identifier segments after stripping optional external-crate
    // root `::krate::` and any leading `crate::`/`self::`/`super::` module-root
    // prefixes).
    // Macro invocations (`path!(...)`, `path![...]`, `path!{...}`) at any
    // evaluated segment position produce an immediate `compile_error!`.
    // Every other token sequence fails closed (`val = true`).
    (@res_path_start toks = [:: $krate:ident :: $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_roots toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_start toks = [:: $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_path_start toks = [$($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_roots toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_start toks = [], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };

    // Strip leading module-root prefixes (`crate::`, `self::`, `super::`)
    // without counting them as the enum-type segment (`crate::Body { .. }` has
    // only 1 non-module-root segment -> rejected).
    (@res_path_roots toks = [crate $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_root_sep toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_roots toks = [self $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_root_sep toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_roots toks = [super $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_root_sep toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_roots toks = [$($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_seg0 toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_roots toks = [], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_path_root_sep toks = [:: $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_roots toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_root_sep toks = [$($other:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };

    // Segment 0 (enum type or leading module): must be followed by `::` (after
    // optional turbofish) and at least one further segment.
    (@res_path_seg0 toks = [$seg:ident ! ($($m:tt)*) $($rest:tt)*], cont = $_cont:tt,) => {
        ::core::compile_error!(
            "refinement!: `unreachable` residual patterns must list explicit variants directly; macro invocations are forbidden"
        );
    };
    (@res_path_seg0 toks = [$seg:ident ! [$($m:tt)*] $($rest:tt)*], cont = $_cont:tt,) => {
        ::core::compile_error!(
            "refinement!: `unreachable` residual patterns must list explicit variants directly; macro invocations are forbidden"
        );
    };
    (@res_path_seg0 toks = [$seg:ident ! {$($m:tt)*} $($rest:tt)*], cont = $_cont:tt,) => {
        ::core::compile_error!(
            "refinement!: `unreachable` residual patterns must list explicit variants directly; macro invocations are forbidden"
        );
    };
    (@res_path_seg0 toks = [$seg:ident :: << $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [() ()], toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_seg0 toks = [$seg:ident :: < $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [()], toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_seg0 toks = [$seg:ident :: $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_seg1 toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_seg0 toks = [$($other:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };

    // Segment >= 1 (enum variant or subsequent module/type segment): accepts
    // unit variant, single `{ ... }` or `( ... )` payload with no trailing
    // tokens, optional turbofish before another `:: Segment`, or further
    // `::`-separated segments. Terminal arm fails closed.
    (@res_path_seg1 toks = [$seg:ident ! ($($m:tt)*) $($rest:tt)*], cont = $_cont:tt,) => {
        ::core::compile_error!(
            "refinement!: `unreachable` residual patterns must list explicit variants directly; macro invocations are forbidden"
        );
    };
    (@res_path_seg1 toks = [$seg:ident ! [$($m:tt)*] $($rest:tt)*], cont = $_cont:tt,) => {
        ::core::compile_error!(
            "refinement!: `unreachable` residual patterns must list explicit variants directly; macro invocations are forbidden"
        );
    };
    (@res_path_seg1 toks = [$seg:ident ! {$($m:tt)*} $($rest:tt)*], cont = $_cont:tt,) => {
        ::core::compile_error!(
            "refinement!: `unreachable` residual patterns must list explicit variants directly; macro invocations are forbidden"
        );
    };
    (@res_path_seg1 toks = [$seg:ident], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_path_seg1 toks = [$seg:ident { $($fields:tt)* }], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_path_seg1 toks = [$seg:ident ( $($fields:tt)* )], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = false, cont = $cont, }
    };
    (@res_path_seg1 toks = [$seg:ident :: << $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [() ()], toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_seg1 toks = [$seg:ident :: < $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [()], toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_seg1 toks = [$seg:ident :: $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_seg1 toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_seg1 toks = [$($other:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };

    // Skip balanced `<...>` turbofish generic arguments inside a qualified path,
    // then require `:: Segment` (rejecting generic single-segment structs like
    // `Body::<u8> { .. }`).
    (@res_path_skip_args depth = [()], toks = [> :: $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_seg1 toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_skip_args depth = [() ()], toks = [>> :: $($rest:tt)+], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_seg1 toks = [$($rest)+], cont = $cont, }
    };
    (@res_path_skip_args depth = [()], toks = [> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_path_skip_args depth = [() ()], toks = [>> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_path_skip_args depth = [() () $($d:tt)+], toks = [>> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [$($d)+], toks = [$($rest)*], cont = $cont, }
    };
    (@res_path_skip_args depth = [() $($d:tt)+], toks = [> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [$($d)+], toks = [$($rest)*], cont = $cont, }
    };
    (@res_path_skip_args depth = [$($d:tt)+], toks = [<< $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [() () $($d)+], toks = [$($rest)*], cont = $cont, }
    };
    (@res_path_skip_args depth = [$($d:tt)+], toks = [< $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [() $($d)+], toks = [$($rest)*], cont = $cont, }
    };
    (@res_path_skip_args depth = [()], toks = [>> $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };
    (@res_path_skip_args depth = [$($d:tt)+], toks = [$head:tt $($rest:tt)*], cont = $cont:tt,) => {
        $crate::refinement! { @res_path_skip_args depth = [$($d)+], toks = [$($rest)*], cont = $cont, }
    };
    (@res_path_skip_args depth = [$($d:tt)*], toks = [], cont = $cont:tt,) => {
        $crate::refinement! { @res_bool val = true, cont = $cont, }
    };

    // CPS boolean continuation dispatcher for `@check_residual_no_wildcard`.
    (@res_bool val = $val:ident, cont = [(seq_or [$($rest:tt)*]) $($cont:tt)*],) => {
        $crate::refinement! {
            @res_seq
            or_hit = $val,
            cur = [],
            depth = [],
            rest = [$($rest)*],
            cont = [$($cont)*],
        }
    };
    (@res_bool val = true, cont = [(seq_and [$($rest:tt)*]) $($cont:tt)*],) => {
        $crate::refinement! {
            @res_seq
            or_hit = false,
            cur = [],
            depth = [],
            rest = [$($rest)*],
            cont = [$($cont)*],
        }
    };
    (@res_bool val = false, cont = [(seq_and $_rest:tt) $($cont:tt)*],) => {
        $crate::refinement! { @res_bool val = false, cont = [$($cont)*], }
    };
    (@res_bool val = true, cont = [(done)],) => {
        ::core::compile_error!(
            "refinement!: `unreachable` requires an explicit list of qualified residual source variants; catch-all wildcards and bare bindings are forbidden"
        );
    };
    (@res_bool val = false, cont = [(done)],) => {};

    // Terminal with `unreachable` residual list (partial mapping proved dead under Verus).
    (
        @error_block
        attrs = [$(#[$eattr:meta])*],
        vis = [$($evis:tt)*],
        spec_vis = [$($espec_vis:tt)*],
        name = [$name:ident],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
        spec_arms = [$($spec_arms:tt)*],
        total_arms = [$($total_arms:tt)*],
        wire_arms = [$($wire_arms:tt)*],
        body = [unreachable $($res_toks:tt)+],
    ) => {
        $crate::refinement! { @check_residual_no_wildcard toks = [$($res_toks)+], }
        $crate::refinement! {
            @error_emit_partial
            attrs = [$(#[$eattr])*],
            vis = [$($evis)*],
            spec_vis = [$($espec_vis)*],
            name = [$name],
            error = [$error],
            source = [$source],
            inner = [$inner],
            rule = [$($rule)+],
            formatter = [$f],
            variants = [$($variants)*],
            displays = [$($displays)*],
            spec_arms = [$($spec_arms)*],
            wire_arms = [$($wire_arms)*],
            residual_toks = [$($res_toks)+],
        }
    };

    // Terminal with NO `unreachable` arm (total mapping: zero dead branches).
    (
        @error_block
        attrs = [$(#[$eattr:meta])*],
        vis = [$($evis:tt)*],
        spec_vis = [$($espec_vis:tt)*],
        name = [$name:ident],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
        spec_arms = [$($spec_arms:tt)*],
        total_arms = [$($total_arms:tt)*],
        wire_arms = [$($wire_arms:tt)*],
        body = [],
    ) => {
        $crate::refinement! {
            @error_emit_total
            attrs = [$(#[$eattr])*],
            vis = [$($evis)*],
            spec_vis = [$($espec_vis)*],
            name = [$name],
            error = [$error],
            source = [$source],
            inner = [$inner],
            rule = [$($rule)+],
            formatter = [$f],
            variants = [$($variants)*],
            displays = [$($displays)*],
            spec_arms = [$($spec_arms)*],
            total_arms = [$($total_arms)*],
        }
    };

    // Step: one mapped error arm.
    (
        @error_block
        attrs = [$(#[$eattr:meta])*],
        vis = [$($evis:tt)*],
        spec_vis = [$($espec_vis:tt)*],
        name = [$name:ident],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
        spec_arms = [$($spec_arms:tt)*],
        total_arms = [$($total_arms:tt)*],
        wire_arms = [$($wire_arms:tt)*],
        body = [
            $(#[$vattr:meta])*
            $pat:pat => $variant:ident $({
                $($(#[$vfattr:meta])* $field:ident : $fty:ty),+ $(,)?
            })? : $display:literal
            $(, $($rest:tt)*)?
        ],
    ) => {
        $crate::refinement! {
            @error_block
            attrs = [$(#[$eattr])*],
            vis = [$($evis)*],
            spec_vis = [$($espec_vis)*],
            name = [$name],
            error = [$error],
            source = [$source],
            inner = [$inner],
            rule = [$($rule)+],
            formatter = [$f],
            variants = [
                $($variants)*
                $(#[$vattr])*
                $variant $({ $($(#[$vfattr])* $field: $fty),+ })?,
            ],
            displays = [
                $($displays)*
                Self::$variant $({ $($field),+ })? => ::core::write!($f, $display),
            ],
            spec_arms = [
                $($spec_arms)*
                $pat => ::core::option::Option::Some(Self::$variant $({ $($field),+ })?),
            ],
            total_arms = [
                $($total_arms)*
                $pat => Self::$variant $({ $($field),+ })?,
            ],
            wire_arms = [
                $($wire_arms)*
                $pat => $crate::boundary::serde::MappedWireError::Mapped(
                    $error::$variant $({ $($field),+ })?,
                ),
            ],
            body = [$($($rest)*)?],
        }
    };

    // Emit partial error enum + `try_map_source` + `VerifiedErrorMapper` using
    // Layer 0's audited `unwrap_proved_some` (zero `unreachable!()` in user code).
    (
        @error_emit_partial
        attrs = [$(#[$eattr:meta])*],
        vis = [$($evis:tt)*],
        spec_vis = [$($espec_vis:tt)*],
        name = [$name:ident],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
        spec_arms = [$($spec_arms:tt)*],
        wire_arms = [$($wire_arms:tt)*],
        residual_toks = [$residual:pat $(,)?],
    ) => {
        #[$crate::__vstd::prelude::verus_verify]
        $(#[$eattr])*
        #[derive(Debug, PartialEq, Eq)]
        $($evis)* enum $error {
            $($variants)*
        }

        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::Model for $error {
                type M = Self;

                open spec fn model(&self) -> Self {
                    *self
                }
            }

            impl $crate::kernel::StableModel for $error {}

            impl $error {
                /// Specification-level partial mapping from concrete source
                /// errors to domain error variants (`None` on residual arms).
                $($espec_vis)* spec fn spec_try_map_source(
                    err: $source,
                ) -> ::core::option::Option<Self> {
                    match err {
                        $($spec_arms)*
                        $residual => ::core::option::Option::None,
                    }
                }

                /// Private total classifier mapping reachable source errors to
                /// `Some` and declared residual variants to `None` (never panics).
                #[deny(unreachable_patterns)]
                #[allow(
                    unused_parens,
                    clippy::allow_attributes,
                    clippy::missing_const_for_fn,
                    clippy::rest_pat_in_fully_bound_structs,
                    clippy::rest_pattern_accessible_field,
                    reason = "macro-generated error mapper handles both Copy and Drop source errors and explicit parenthesized or `{ .. }` residual patterns"
                )]
                #[inline]
                fn try_map_source(err: $source) -> (out: ::core::option::Option<Self>)
                    ensures
                        out == Self::spec_try_map_source(err),
                {
                    match err {
                        $($spec_arms)*
                        $residual => ::core::option::Option::None,
                    }
                }
            }
        }

        $crate::refinement! {
            @error_emit_mapper_partial
            vis = [$($evis)*],
            error = [$error],
            source = [$source],
            inner = [$inner],
            rule = [$($rule)+],
        }

        impl ::core::fmt::Display for $error {
            #[inline]
            fn fmt(&self, $f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                match self {
                    $($displays)*
                }
            }
        }

        impl ::core::error::Error for $error {}

        $crate::__vs_emit_serde!(
            refinement_error_partial
            $name,
            $inner,
            $($rule)+,
            $source,
            $error,
            [$($wire_arms)*],
            [$residual],
        );
    };

    // Partial `VerifiedErrorMapper` impl: `open` when error enum is `pub`,
    // `closed` for restricted visibilities (`pub(crate)`, `pub(in ...)`, private).
    (
        @error_emit_mapper_partial
        vis = [pub],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedErrorMapper<$inner, $($rule)+> for $error {
                type Error = Self;

                open spec fn spec_map_error(
                    src: <$source as $crate::kernel::Model>::M,
                ) -> Self {
                    if exists|e: $source| #[trigger] $crate::kernel::Model::model(&e) == src
                        && Self::spec_try_map_source(e).is_some()
                    {
                        let e: $source = choose|e: $source|
                            #[trigger] $crate::kernel::Model::model(&e) == src
                                && Self::spec_try_map_source(e).is_some();
                        Self::spec_try_map_source(e).unwrap()
                    } else {
                        $crate::__vstd::prelude::arbitrary()
                    }
                }

                #[inline]
                fn map_error(
                    rejected: $crate::kernel::Rejected<$inner, $($rule)+>,
                ) -> (out: Self) {
                    let err = rejected.into_err();
                    let mapped = Self::try_map_source(err);
                    proof {
                        assert(
                            $crate::kernel::Model::model(&err)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    rejected.spec_raw(),
                                )
                        );
                    }
                    $crate::kernel::unwrap_proved_some(mapped)
                }
            }
        }
    };
    (
        @error_emit_mapper_partial
        vis = [$($non_pub:tt)*],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedErrorMapper<$inner, $($rule)+> for $error {
                type Error = Self;

                closed spec fn spec_map_error(
                    src: <$source as $crate::kernel::Model>::M,
                ) -> Self {
                    if exists|e: $source| #[trigger] $crate::kernel::Model::model(&e) == src
                        && Self::spec_try_map_source(e).is_some()
                    {
                        let e: $source = choose|e: $source|
                            #[trigger] $crate::kernel::Model::model(&e) == src
                                && Self::spec_try_map_source(e).is_some();
                        Self::spec_try_map_source(e).unwrap()
                    } else {
                        $crate::__vstd::prelude::arbitrary()
                    }
                }

                #[inline]
                fn map_error(
                    rejected: $crate::kernel::Rejected<$inner, $($rule)+>,
                ) -> (out: Self) {
                    let err = rejected.into_err();
                    let mapped = Self::try_map_source(err);
                    proof {
                        assert(
                            $crate::kernel::Model::model(&err)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    rejected.spec_raw(),
                                )
                        );
                    }
                    $crate::kernel::unwrap_proved_some(mapped)
                }
            }
        }
    };

    // Emit total error enum + `VerifiedErrorMapper` (no dead arms at all).
    (
        @error_emit_total
        attrs = [$(#[$eattr:meta])*],
        vis = [$($evis:tt)*],
        spec_vis = [$($espec_vis:tt)*],
        name = [$name:ident],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
        spec_arms = [$($spec_arms:tt)*],
        total_arms = [$($total_arms:tt)*],
    ) => {
        #[$crate::__vstd::prelude::verus_verify]
        $(#[$eattr])*
        #[derive(Debug, PartialEq, Eq)]
        $($evis)* enum $error {
            $($variants)*
        }

        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::Model for $error {
                type M = Self;

                open spec fn model(&self) -> Self {
                    *self
                }
            }

            impl $crate::kernel::StableModel for $error {}

            impl $error {
                /// Specification-level total mapping from concrete source
                /// errors to domain error variants.
                $($espec_vis)* spec fn spec_try_map_source(
                    err: $source,
                ) -> ::core::option::Option<Self> {
                    match err {
                        $($spec_arms)*
                    }
                }

                /// Private total mapper covering every source variant without
                /// residual branches.
                #[deny(unreachable_patterns)]
                #[allow(
                    unused_parens,
                    clippy::allow_attributes,
                    clippy::missing_const_for_fn,
                    clippy::rest_pat_in_fully_bound_structs,
                    clippy::rest_pattern_accessible_field,
                    reason = "macro-generated total error mapper handles both Copy and Drop source errors and explicit parenthesized or `{ .. }` patterns"
                )]
                #[inline]
                fn map_source(err: $source) -> (out: Self)
                    ensures
                        ::core::option::Option::Some(out) == Self::spec_try_map_source(err),
                {
                    match err {
                        $($total_arms)*
                    }
                }
            }
        }

        $crate::refinement! {
            @error_emit_mapper_total
            vis = [$($evis)*],
            error = [$error],
            source = [$source],
            inner = [$inner],
            rule = [$($rule)+],
        }

        impl ::core::fmt::Display for $error {
            #[inline]
            fn fmt(&self, $f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                match self {
                    $($displays)*
                }
            }
        }

        impl ::core::error::Error for $error {}

        $crate::__vs_emit_serde!(
            refinement_error_total
            $name,
            $inner,
            $($rule)+,
            $error,
        );
    };

    // Total `VerifiedErrorMapper` impl: `open` when error enum is `pub`,
    // `closed` for restricted visibilities (`pub(crate)`, `pub(in ...)`, private).
    (
        @error_emit_mapper_total
        vis = [pub],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedErrorMapper<$inner, $($rule)+> for $error {
                type Error = Self;

                open spec fn spec_map_error(
                    src: <$source as $crate::kernel::Model>::M,
                ) -> Self {
                    if exists|e: $source| #[trigger] $crate::kernel::Model::model(&e) == src
                        && Self::spec_try_map_source(e).is_some()
                    {
                        let e: $source = choose|e: $source|
                            #[trigger] $crate::kernel::Model::model(&e) == src
                                && Self::spec_try_map_source(e).is_some();
                        Self::spec_try_map_source(e).unwrap()
                    } else {
                        $crate::__vstd::prelude::arbitrary()
                    }
                }

                #[inline]
                fn map_error(
                    rejected: $crate::kernel::Rejected<$inner, $($rule)+>,
                ) -> (out: Self) {
                    let err = rejected.into_err();
                    let out = Self::map_source(err);
                    proof {
                        assert(
                            $crate::kernel::Model::model(&err)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    rejected.spec_raw(),
                                )
                        );
                        assert(Self::spec_try_map_source(err).is_some());
                    }
                    out
                }
            }
        }
    };
    (
        @error_emit_mapper_total
        vis = [$($non_pub:tt)*],
        error = [$error:ident],
        source = [$source:ty],
        inner = [$inner:ty],
        rule = [$($rule:tt)+],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedErrorMapper<$inner, $($rule)+> for $error {
                type Error = Self;

                closed spec fn spec_map_error(
                    src: <$source as $crate::kernel::Model>::M,
                ) -> Self {
                    if exists|e: $source| #[trigger] $crate::kernel::Model::model(&e) == src
                        && Self::spec_try_map_source(e).is_some()
                    {
                        let e: $source = choose|e: $source|
                            #[trigger] $crate::kernel::Model::model(&e) == src
                                && Self::spec_try_map_source(e).is_some();
                        Self::spec_try_map_source(e).unwrap()
                    } else {
                        $crate::__vstd::prelude::arbitrary()
                    }
                }

                #[inline]
                fn map_error(
                    rejected: $crate::kernel::Rejected<$inner, $($rule)+>,
                ) -> (out: Self) {
                    let err = rejected.into_err();
                    let out = Self::map_source(err);
                    proof {
                        assert(
                            $crate::kernel::Model::model(&err)
                                == <$($rule)+ as $crate::kernel::SpecRule<$inner>>::spec_error(
                                    rejected.spec_raw(),
                                )
                        );
                        assert(Self::spec_try_map_source(err).is_some());
                    }
                    out
                }
            }
        }
    };
}

pub use crate::refinement;
