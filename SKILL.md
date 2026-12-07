# `vs` (versus)

`vs` is a Verus-verified, self-hosted Rust library for parse-don't-validate
refinement types. Untrusted raw inputs cross a single narrowing boundary
(`try_new` or gated `Deserialize`) *versus* admissible domain invariants;
downstream code receives a zero-cost `#[repr(transparent)]` carrier whose
invariant is enforced at construction in ordinary Rust and elevated to a
machine-checked `#[verifier::type_invariant]` under Verus.

The core discipline is a strict separation between the domain surface and rule
machinery: the nominal newtype (or constructive `closed_set!` enum) is the
domain, the rule composition underneath is implementation, and the public error
is a flat domain enum that never leaks `And` / `Or` / raw primitive error
variants.

## When to Activate

- Replacing primitive fields (`String`, `i32`, `f64`, `Vec<T>`, `BTreeMap`,
  `Duration`, `IpAddr`, `NaiveDate`, `DateTime<Utc>`, `Decimal`, `Url`) with
  narrowed domain types.
- Replacing scattered ad-hoc `try_new` / `from_str` validators with a single
  declared source of truth driving construction, `serde` gating, `proptest`
  generation, `Schema` reflection, and Verus specs.
- Modelling a finite set of wire strings (`closed_set!`) or a total mapping
  over a closed key set (`TotalMap<K, V>`).
- Enforcing a static cross-field invariant over owned fields (`record!`).
- Adding new domain types, narrowing foreign carriers (`Opaque<T>` or local
  newtypes), composing heterogeneous collection/map rules, or writing Verus
  proofs against `vs` carriers.

## When Not to Use

- **Dynamic or environment-dependent invariants** (runtime config, database
  rows, aggregate lifecycles): `vs` rules are pure synchronous functions on one
  carried value; contextual rules (`VS-API-05`) are deliberately deferred.
- **Arbitrary in-place mutation** outside checked collection methods
  (`try_push`, `try_extend`): `Refined` exposes no `&mut T` escape hatch
  (use `into_inner` -> mutate -> `try_new`, or `try_map`).
- **Nominal-only newtypes** with no invariant (`VS-NG-02`).
- **Invariants already proved by stdlib smart constructors** (`NonZeroU16`,
  `NonZeroUsize`, `VS-NG-03`), unless narrowing to a strictly smaller sub-range.
- **Localised end-user error strings**: `vs` errors are machine-readable
  variants whose `Display` text is diagnostic, not a stability contract.

## Mental Model and Layer 0 Kernel

`vs-core` (`#![no_std]` + `alloc`, zero `unsafe`, zero nightly features) builds
on a verified Layer 0 microkernel (`crates/vs-core/src/kernel/`):

- **`Model` and `StableModel`**: local logical specification model (no
  `'static` bound). All integers model uniformly as `int`; containers model
  deeply (`Vec<T: Model>` -> `Seq<T::M>`). `StableModel` is unsealed so
  consumer domain structs and macro-generated types compose inside
  `Vec<DomainType>` and `record!` under the no-interior-mutability contract
  (`VS-CORE-02`).
- **`VerifiedClone`, `VerifiedEq`, `VerifiedOrd`**: law-bearing carrier traits
  connecting runtime cloning and comparisons to `Model`.
- **`SpecRule<T>` and `Rule<T>`** (no `'static` bound on `T`):
  `Rule::refine(raw: T) -> Result<T, Self::Error>` consumes `raw` by value,
  may canonicalise it, and proves soundness, carried-set idempotence, and
  deterministic `spec_error`. `Rule::accepts(raw)` is the verified boolean
  projection.
- **`PureFilter<T>` (sealed)**: rules that return `Ok(raw)` verbatim with
  `carried(R) == adm(R)`. Consumer custom pure filters implement `Check<T>`
  (`fn check(v: &T) -> Result<(), Self::Error>`) and wrap it in library-owned
  `Filter<P>`, which implements sealed `PureFilter<T>` and `PipelineCompatible`
  by construction.
- **`Refined<T, R>`**: `#[repr(transparent)]` over `T` + zero-sized
  `RuleMarker<R>`. Sole public construction path is `try_new` (plus
  proof-preserving `weaken`, `try_weaken`, `try_map`, `map_items`, and checked
  `&mut self` `try_push`/`try_extend`). Accessors `as_inner` (`const fn`) and
  `into_inner` carry zero runtime cost; under Verus both expose `R::rule_wf()`
  and `R::spec_carried(ret.model())`.
- **`Rejected<T, R>` and `VerifiedErrorMapper<T, R>`**: proof-carrying error
  wrapper constructible only inside `MapErr::refine`, preventing callers from
  forging source errors into excluded residual arms (`VS-VERUS-05`).
- **`Implies<T, W>` (sealed across `(S, T, W)`)**: library-proved subtyping
  edges with compile-time `EdgeGate::VALID` checks (`weaken` moves `inner`
  without re-running `refine`). Custom user rules use `try_weaken`, which
  re-validates in ordinary Rust while Verus callers prove `Ok` statically.

## Feature Flags

All features are off by default (`default = []`) and strictly additive:

| Feature | Dependency | Layer | Surface |
| --- | --- | --- | --- |
| `serde` | `serde` (`alloc`) | L4 | Gated codecs, streaming bounds |
| `proptest` | `proptest` (`std`) | L4 | `ArbitraryRule`, `testing` |
| `literals` | `vs-macros` | L3 | `duration!`, `date!`, `decimal!` |
| `hex` | (none) | L1 | `HexChar`, `HexFixed*` |
| `url` | `url` | L4 | `HttpUrl` (`<= 2_048` byte cap) |
| `regex` | `regex`, `vs-macros` | L4 | `Pattern<P>`, `define_pattern!` |
| `chrono` | `chrono` | L4 | `Date*`, `DateTime*` (`Utc`) |
| `decimal` | `rust_decimal` | L4 | `Decimal{Positive,Scale,...}` |
| `unicode` | `unicode-general-category` | L4 | `PrintableChar` allowlist |

(`literals` also enables `float_range!`; `date!` additionally requires `chrono`
and `decimal!` additionally requires `decimal`.)

`vs-core` is `#![no_std]` + `alloc`; only `regex` and `proptest` pull in `std`.
`serde` forwards `chrono?/serde`, `rust_decimal?/serde`, and `url?/serde`
automatically.

## Shipped Rule Families

### Numeric (`primitive/numeric.rs`, `Rule<T: Numeric>`, `NumericError`)

- Carriers: `i8..=i128`, `u8..=u64`, `isize`, `usize`, and `NonZeroUsize`
  (`u128` is excluded because it cannot widen losslessly into `i128`).
- Rules: `Within<MIN, MAX>`, `AtLeast<MIN>`, `AtMost<MAX>`, `GreaterThan<MIN>`,
  `LessThan<MAX>`, `EqualTo<N>`, `Not<R>`, `Xor<A, B>`, plus aliases
  `NotEqualTo<N>`, `NonZero`, `Positive`, `Negative`.
- Compile-time carrier-width gates reject empty ranges and out-of-width bounds
  (e.g., `Within<0, 300>` or `GreaterThan<255>` on `u8`). Const constructors
  (`try_new_i8`..`try_new_usize`) support `const` evaluation.

### Finite Indices (`primitive/index.rs`, `Rule<usize>`, `IndexError`)

- `IndexBelow<const N: usize>` admits `0..N` (rejects `N == 0` at compile
  time). Provides `const fn try_new`, proof-preserving `checked_add` /
  `checked_sub`, and Verus-proved panic-free `get_from(&[T; N])` /
  `get_mut_from(&mut [T; N])`. Intentionally omits `SchemaRule`.

### Float (`boundary/float.rs`, `Rule<F: Float>`, `FloatError`)

- Carriers: `f32`, `f64` (sealed `Float` trait; raw floats omit `VerifiedEq`
  and `VerifiedOrd` because `NaN != NaN`).
- Rules: `NotNan`, `NotInfinite`, `Finite`, and
  `InClosedRange<MIN_NUM, MIN_DEN, MAX_NUM, MAX_DEN>` (prefer
  `float_range!(lo..=hi)` with `literals` enabled).
- Wire round-trip note (`VS-CORE-06`): JSON cannot represent `NaN` or `±inf`.
  Use `Finite` for unconditional JSON round-trips (enable
  `serde_json/float_roundtrip` for exact `f64` recovery). `NotInfinite` admits
  `NaN` (intentionally omits `SchemaRule`) and round-trips under binary formats
  preserving IEEE-754 total-order/bit equivalence.

### Fixed-Point Decimal (`boundary/decimal.rs`, `decimal` feature)

- Carrier: `rust_decimal::Decimal`, `DecimalError`.
- Rules: `DecimalPositive`, `DecimalScale<S>` (`S <= 28`),
  `DecimalPrecision<P>` (`P <= 29`, treating `0` as `0` significant digits),
  and `DecimalInRange<MIN_REPR, MAX_REPR, SCALE>` (prefer `decimal!(lo..=hi)`
  with `literals` enabled).
- Quotient vs representation: `Decimal::Model` is `(mantissa: int, scale: nat)`
  so scale/precision rules are exact. `Decimal` intentionally omits
  `VerifiedEq`/`VerifiedOrd` because `Decimal::eq`/`cmp` checks mathematical
  quotient equality (`1.0 == 1.00`), not structural `(mantissa, scale)`.
  `DecimalPositive` and `DecimalInRange` implement `SchemaRule`; `DecimalScale`
  and `DecimalPrecision` intentionally omit `SchemaRule`.

### String Grammar and Transformers (`primitive/string.rs`, `transform.rs`)

- Carrier-generic over sealed `StrCarrier` (`String`, `&str`, `Box<str>`,
  `Cow<'_, str>`) with **no `'static` bound** (`Refined<&str, NonEmpty>` is
  first-class). All return `StringError`.
- Rules: `LenChars<MIN, MAX>`, `LenBytes<MIN, MAX>`, `NonEmpty`, `EachChar<P>`,
  `FirstChar<P>` (vacuously admits `""`; compose with `NonEmpty` or `LenChars`
  to forbid empty), plus aliases `BoundedLine<MAX>` and `BoundedText<MAX>`.
- Unconditional `CharPredicate`s (zero deps, full `SchemaChar`/`SchemaRule`):
  `Ascii`, `AsciiGraphic`, `AsciiAlphabetic`, `AsciiAlphanumeric`,
  `AsciiUppercase`, `AsciiLowercase`, `AsciiDigit`, `IdentChar`, `IdentStart`,
  `IdentDashChar`, `NonControl`, `PrintableLine`, `PrintableMultiline`,
  `CharLiteral<CODE>` (and `vs::char_literal!('-')`), `CharEither<A, B>`,
  `CharExcept<A, B>`.
- `hex` feature (zero deps): `HexChar`, `HexLowerChar`, `HexFixedLower<LEN>`,
  `HexFixedAny<LEN>`, `HexFixedNormalized<LEN>` (`LEN` must be even).
- `unicode` feature (`unicode-general-category`): `PrintableChar` (23-category
  allowlist; intentionally omits `SchemaChar` and `RejectsTrimWhitespace`
  because `SpaceSeparator` `Zs` characters are printable).
- Transformers (`transform.rs`): `Trim<R>` (all `StrCarrier`s),
  `AsciiLowercase<R>`, and `AsciiUppercase<R>` (`OwnedStrCarrier`: `String`,
  `Box<str>`, `Cow<'_, str>`, excluding `&str`). Transformers normalize first
  and require `PreservesTrimmed` / `PreservesAsciiLowercase` /
  `PreservesAsciiUppercase` on `R` to maintain whole-pipeline idempotence.

### Collections (`primitive/collection.rs`, `Rule<Vec<T>>`, `CollectionError<EI>`)

- No `T: 'static` bound (`Refined<Vec<&str>, Distinct>` works natively).
- Rules: `LenItems<MIN, MAX>`, `NonEmptyVec<MAX>`, `AllItems<R>`,
  `UniqueByKey<K>` (`K: KeyFn<T>`), `Distinct` (`UniqueByKey<IdentityKey>`),
  `Sorted<K>`, `NoneOf<P>`, `AnyOf<P>` (`P: ItemPredicate<T>`).
- Composition helper: `AndCollection<A, B, EI>` lifts `LenItems`'s
  `CollectionError<Infallible>` via `CollectionLenLift` into
  `CollectionError<EI>`. Put `LenItems` first so `serde` streams the upper
  bound and `PipelineCompatible` holds for any `AllItems<R>`.
- Proof-preserving operations: `map_items` (requires `StableUnderElementMap`),
  panic-free `first`/`last`/`split_first` (when `MIN >= 1` via
  `NonEmptyCollection`), and checked `&mut self` `try_push` / `try_extend`
  returning `Result<(), PushError<Payload>>` (`CapacityFull` vs `AllocFailed`,
  all-or-nothing, preserving the original receiver on any error).

### Maps (`primitive/map.rs`, `Rule<BTreeMap<K, V>>`, `MapError<EK, EV>`)

- Rules (zero `Clone` bounds on `K` or `V`): `LenEntries<MIN, MAX>`,
  `AllKeys<R: PureFilter<K>>` (pure filters only, preventing key-collision data
  loss), and `AllValues<R: Rule<V>>` (permits value canonicalisation).
- Composition helper: `AllMap<(Len, Keys, Vals), EK, EV>` (2-tuple and 3-tuple)
  using `MapLenLift`, `MapKeyLift`, and `MapValLift`. Put `LenEntries` first
  for streaming wire bounds (last-wins distinct-key counting: repeated keys
  within `MAX` distinct keys succeed; exceeding `MAX` distinct keys aborts).
- **`VerifiedBTreeKey` key-domain scope:** `BTreeMap` rules require
  `K: VerifiedBTreeKey`, which proves `Ord::cmp_spec` agrees with
  `VerifiedOrd::spec_lt`. Supported keys are:
  - integers (`i8..=i128`, `isize`, `u8..=u64`, `usize`);
  - `Option<K>` (for `K: VerifiedBTreeKey`);
  - tuples of arities `2..=8` of `VerifiedBTreeKey` elements; and
  - `Refined<K, R>` (for `K: VerifiedBTreeKey`).
  - **Not supported** as `VerifiedBTreeKey`: `String`, `&str`, `char`, `bool`,
    and `NonZeroUsize` (pinned `vstd = 0.0.0-2026-11-01-0251` omits
    `OrdSpecImpl` for them; `vs` refuses to add unproved `Ord` axioms).

### Temporal, Network, Path, URL, and Pattern

- **Duration** (`primitive/duration.rs`, zero deps, `DurationError`):
  `DurationAtLeast<MIN_NANOS>`, `DurationAtMost<MAX_NANOS>`,
  `DurationInRange<MIN_NANOS, MAX_NANOS>`. Prefer `duration!(250ms..=30s)`,
  `duration!(500us..)`, or `duration!(..=5m)` (`literals` feature).
- **Date & DateTime** (`boundary/date.rs`, `boundary/datetime.rs`, `chrono`
  feature): `DateAtLeast`, `DateAtMost`, `DateInRange` over `NaiveDate` (prefer
  `date!(2020-01-01..=2030-12-31)`, `date!(2000-01-01..)`,
  `date!(..=2100-12-31)` with `literals`); `DateTimeAtLeast`, `DateTimeAtMost`,
  `DateTimeInRange` over `DateTime<Utc>` (`i64` Unix seconds, preserving full
  sub-second and leap-second ordering at `2_000_000_000` ticks/sec).
- **Network** (`primitive/net.rs`, zero deps, `NetError`): `NonLoopback`,
  `NonUnspecified`, `NonMulticast` over `core::net::IpAddr`, plus
  `HostPort<R: PureFilter<IpAddr>>` over `core::net::SocketAddr`. Intentionally
  omit `SchemaRule`.
- **Path** (`primitive/path.rs`, zero deps, `PathError`): `RelativePath` over
  `String`, `&str`, `Cow<'_, str>` with exact 4-stage precedence: (1) empty,
  (2) backslash `\` and control/NUL byte-offset scan, (3) Unix `/` and Windows
  drive/UNC root rejection, (4) `/` segment scan rejecting `..` and empty
  segments while admitting `.`. Intentionally omits `SchemaRule`.
- **URL** (`boundary/url.rs`, `url` feature, `HttpUrlError`): `HttpUrl` over
  `url::Url` (`HTTP_URL_MAX_LEN == 2_048`). `HttpUrl::parse` enforces the byte
  cap on both raw ingress AND post-parse canonical output (catching
  percent-encoding / punycode expansion), requires `http`/`https` + host, and
  forbids userinfo and fragments. Intentionally omits `SchemaRule`.
- **Pattern** (`boundary/pattern.rs`, `regex` feature, `PatternError`):
  `Pattern<P: RegexPattern>` over all `StrCarrier`s, anchored as `\A(?:RE)\z`
  on **100% stable Rust** (zero nightly features). Define with
  `define_pattern!(pub Id = r"...")`, which validates `\A(?:RE)\z` at compile
  time (catching `(?x)x #tail` comment hazards). Malformed handwritten
  `RegexPattern` impls return `Err(PatternError::InvalidPattern)` rather than
  panicking. `SchemaView::Regex` is documented as uninterpreted Layer 4 TCB.

### Closed Sets and Total Maps (`closed_set!`, `algebra/total_map.rs`)

- **`closed_set!`**: constructive unit-variant enum with single injective
  `members()` table, Z3-proved `lemma_table_wf` + `lemma_bijection`, compile-
  time duplicate-wire rejection, verified `parse` returning self-hosted
  `ClosedSetError<Self>` (carrying a bounded `Refined<String, LenChars<0, 64>>`
  snippet), exact `schema()`, `FromStr`, `TryFrom<&str>`, `Display`,
  `AsRef<str>`, and feature-gated `serde`/`proptest`. Hand-written `ClosedSet`
  impls can run `vs::closed_set::verify_table` in tests.
- **`TotalMap<K: ClosedSet, V>`**: total map storing one `V` per member in
  declaration order. `try_new` rejects missing and duplicate keys in
  `<= |K| + 1` steps; `from_fn`, `map`, `zip`, and pointwise `PartialOrd`
  preserve totality. `get` and `Index<K>` are O(1) and Verus-proved panic-free
  for verified closed sets; `try_get` scans `K::members()` defensively for
  unverified hand-written closed sets.

### Composition, Subtyping, and Schema Reflection

- **Composition (`composition.rs`)**: `And<A, B>`, `Or<A, B>`, n-ary
  `All<(R1, ..., RN)>` / `Any<(R1, ..., RN)>` (`2..=8`), numeric `Not<R>` /
  `Xor<A, B>`, `MapErr<R, M>`, and heterogeneous `LiftErr` / `AndLift` /
  `AllLift` (`2..=8`) with `ErrorLift` markers (`IdLift`, `CollectionLenLift`,
  `MapLenLift`, `MapKeyLift`, `MapValLift`).
  - `And`/`All`/`AndLift`/`AllLift` require sealed `PipelineCompatible`,
    statically rejecting non-idempotent pipelines such as
    `And<LenChars<3, 3>, Trim<NonEmpty>>`. Put canonicalisers *outside* or
    *first* (`Trim<LenChars<3, 3>>`, `And<Trim<NonEmpty>, LenChars<3, 3>>`).
- **Weakening (`implies.rs`)**: `Refined::weaken` (library-proved sealed
  `Implies` edges with compile-time `EdgeGate::VALID`), `Refined::try_weaken`
  (custom user rules), plus single-sided `project_left`, `project_right`,
  `weaken_left`, and `weaken_right` on `And` and `AndLift`.
- **Self-hosted algebra & Schema (`algebra/`)**: `LenBound`, `CharRange`,
  surrogate-aware `CharSet`, sealed regime-typed `Schema` (`Schema::Empty` for
  total intersection), `SizeProfile`, and `SchemaRule::lemma_schema_exact`. Use
  `admitted_set!(T, R)` to inspect the canonical schema description (falls back
  to `"opaque (hand-written refine)"` for rules without `SchemaRule`).

## Decision Guides and Pitfalls

### `Refined<Vec<T>, AllItems<R>>` vs `Vec<Refined<T, R>>`

Both have identical memory layout (`#[repr(transparent)]`):

- **Pass `&[T]` directly to slice APIs -> `Refined<Vec<T>, AllItems<R>>`**:
  stores a flat `Vec<T>` whose `as_inner().iter()` yields `&T` (Verus callers
  still retain `forall|i| R::spec_carried(v.model()[i])`).
- **Keep per-element proofs in ordinary Rust -> `Vec<Refined<T, R>>`**:
  indexing, iteration, and extraction retain `Refined<T, R>` without
  re-validating.
- **Bounded count + per-element proofs ->
  `Refined<Vec<DomainType>, LenItems<1, 64>>`**: combines a streaming
  cardinality cap with named domain elements.

### Foreign Carriers: `Opaque<T>` vs Local Newtype

- **`Opaque<T>`** (`#[repr(transparent)]`): wraps any third-party type with
  `Model::M = T`, `StableModel`, and transparent `serde` forwarding. Supplies
  `VerifiedClone` **only when `T: Copy`** (under `VS-CORE-02` conditional
  persistence — never wrap interior-mutability types like `Cell`/`RefCell`).
  Intentionally omits `VerifiedEq`, `VerifiedOrd`, and non-`Copy`
  `VerifiedClone`.
- **Local newtype** (see `tests/foreign_carriers.rs`): when you need
  `VerifiedClone`, `Distinct`, or `Sorted` over a **non-`Copy`** third-party
  type, define a local `#[repr(transparent)]` newtype implementing `Model`,
  `StableModel`, `VerifiedClone`, `VerifiedEq`, and `VerifiedOrd` with per-type
  evidence.

### `Trim` + `proptest` (`no_proptest;`)

`ArbitraryRule` for `Trim<R>` requires `R: StableUnderTrim<S>` so every sample
generated for `R` remains admissible after trimming. `EachChar<P>`,
`FirstChar<P: RejectsTrimWhitespace>`, and `HexFixed*` implement
`StableUnderTrim`, whereas `LenChars<MIN, MAX>`, `LenBytes<MIN, MAX>`, and
`NonEmpty` intentionally do **not** (trimming `" a "` shrinks its length).

When a `refinement!` rule wraps a non-`StableUnderTrim` conjunction inside
`Trim<...>` (e.g., `Trim<AsciiLowercase<And<LenChars<2, 16>, ...>>>`) or uses
a custom rule without `ArbitraryRule`, add `no_proptest;` to suppress the
auto-emitted `Arbitrary` impl and supply a manual `Arbitrary` impl if needed.

### Avoiding `recursion_limit = "128"` in `refinement!`

`refinement!` runs a Tier 1 declarative CPS TT-matcher over inline built-in
rule syntax to synthesize flat Verus specs. Deeply nested inline rules (for
example, nested `All<(..., EachChar<CharEither<...>>)>` inside transformers)
can hit Rust's default `recursion_limit = "128"`.

Fix without raising `#![recursion_limit]`: extract a local `type` alias for
nested predicates or the composed rule before invoking `refinement!`:

```rust
type UpperAlnum = CharEither<AsciiUppercase, AsciiDigit>;

refinement! {
    /// Flight code with aliased character predicate (stays Tier 1 flat).
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub FlightCode: String, All<(LenChars<3, 7>, FirstChar<AsciiUppercase>, EachChar<UpperAlnum>)>;
}
```

Aliasing the entire rule (`type SlugRule = Trim<...>;`) routes cleanly through
Tier 2 trait-projected Verus specs (`lemma_wf` + `lemma_reveal_spec`) with
minimal macro depth.

## Declarative and Procedural Macros

- **`refinement!`**: simple form (`pub Port: u16, Within<1, 65535>;`) and
  error-block form (`error SourceErr => pub DomainErr { ..., unreachable ... }`).
  Optional clauses: `const try_new;` (or `const try_new = path;`),
  `impl Display;`, `impl TryFrom<&str>;`, `impl AsRef<str>;`,
  `verified(Clone, Eq, Ord);`, `no_proptest;`, `weaken [name] => Target;`,
  `try_weaken [name] => Target;`. Never use `_` in `unreachable` arms.
- **`record!`**: 2..=8 named fields over a private `Refined<(F1, ...), _>`
  tuple with `rule(f1, f2) { ... }` (single-source exec + Verus spec) or
  split `exec_rule` / `spec_rule` / `proof_equiv`, flat `serde` rejecting
  unknown/duplicate/missing fields, and filtered `proptest` `Arbitrary`.
- **`closed_set!`**: unit-variant enum + injective wire table + `parse` /
  `as_str` / `schema()` + `serde` / `proptest`.
- **`deserialize_rule!`** (`serde` feature): stamps `parse_then_refine`
  `DeserializeRule<'de, Carrier>` impls for custom rules (no `'static` needed).
- **`serialize_flat!`** (`serde` feature): delegates flat struct `Serialize`
  for hand-written wrapper types.
- **`admitted_set!(T, R)`**: returns canonical schema description or
  `"opaque (hand-written refine)"`.
- **Literal & pattern proc-macros (`vs-macros`)**:
  - `duration!(lo..=hi | lo.. | ..=hi)` (`literals`)
  - `date!(YYYY-MM-DD..=YYYY-MM-DD | lo.. | ..=hi)` (`chrono` + `literals`)
  - `float_range!(lo..=hi)` (closed only, `literals`)
  - `decimal!(lo..=hi)` (closed only, `decimal` + `literals`)
  - `define_pattern!(pub Id = r"...")` (`regex`, zero nightly)

## Serde, Proptest, and `vs::testing`

- **Serde (`serde` feature)**: `Refined<T, R>: Deserialize` delegates to
  `DeserializeRule<'de, T>` (never bypassing `try_new`, zero
  `Refined::from_proven`). `LenItems` and `LenEntries` stream their upper bound
  using Layer 1's verified `StreamingSeqBound` and `StreamingMapBound`; place
  cardinality bounds *first* in `And` / `All` / `AndCollection` / `AllMap` to
  stream the whole composition. Transport byte/nesting caps remain the caller's
  responsibility (`VS-TCB-02`).
- **Proptest (`proptest` feature)**: `ArbitraryRule<T>` generates admissible
  values constructively (with `SizeProfile` / `profiled_refined`); any strategy
  violation panics loudly in `Refined::try_new`. Custom `Check<T>` rules opt in
  via `ArbitraryCheck<T>`. Conjunction strategies require `PureFilter` operands
  and fuse verified schemas when available.
- **`vs::testing` (`proptest` feature)**: `prop_total`, `prop_image_refines`,
  `assert_schema_boundary_matrix`, `assert_int_boundary_matrix`,
  `assert_string_boundary_matrix`, `assert_collection_boundary_matrix`,
  `prop_schema_cross_check`, `prop_rule_schema_cross_check`, and
  `prop_string_schema_cross_check`. Keep one hand-written reject test per
  error variant to pin the exact error payload (schemas test accept/reject
  membership only).

## Least-Power Decision Table

| Over-powered choice | Weakest sufficient |
| --- | --- |
| `Within<0, N>` on unsigned carrier | `AtMost<N>` |
| `define_pattern!` for finite token set | `closed_set!` |
| `define_pattern!` for length + charset | `LenChars` + `EachChar<P>` |
| `LenBytes` as default text length | `LenChars` |
| Narrow charset on external provider text | `BoundedLine` / `BoundedText` |
| `Refined<u16, Within<1, 65535>>` | `NonZeroU16` |
| Custom `Rule` for a standard shape | Library primitive composition |
| `AllItems<R>` when callers extract items | `Vec<Refined<T, R>>` |

## Anti-Patterns

- Never expose `Refined<T, R>` as a public field or `pub type` domain alias.
- Never leak `StringError` / `NumericError` / `[E; 2]` from a domain type's
  public API; map to a flat domain error enum.
- Never place a canonicaliser after a length or content rule
  (`And<LenChars<3, 3>, Trim<NonEmpty>>` fails to compile).
- Never use `#[coverage(off)]` to silence uncovered branches (only Layer 0's
  audited `unwrap_proved_some` uses it).
- Never wrap interior-mutability types (`Cell`, `RefCell`, `Mutex`) inside
  `Opaque<T>` or a custom `StableModel`.
- Never assert rendered `Display` error text in consumer contracts; branch on
  structured error variants and payloads.

## Validation Checklist and Local Gates

A `vs` domain type is complete when:

- The invariant is documented on a nominal struct (`refinement!` / `record!`)
  or constructive enum (`closed_set!`), with a private inner field.
- Public error variants are flat, structured, and exhaustively mapped (no `_`
  in `unreachable` arms).
- Doctests cover admit and reject cases; unit/property tests exercise every
  error variant and round-trip under enabled `serde` / `proptest` features.
- Verification gates pass offline:
  - `just ci` — `fmt-check`, `verusfmt-check`, `lint`, `verify` (13 parallel
    Verus jobs + AST hygiene + 7/7 `ARCHITECTURE.md` blocks + downstream
    fixtures), `test`, `test-default-build`, `doc-build`, `docs` (`mado`).
  - `just verify-gate` — all 23 negative-control and hygiene tests.
  - `just coverage` — 100.00% region, function, line, and branch coverage.
  - `just mutants` — isolated mutation testing (clean `mutants.out*` before
    committing).

Install local git hooks once after cloning (`bash scripts/install-hooks.sh`):
`pre-commit` runs `cargo fmt --all -- --check`; `pre-push` runs
`cargo test -p vs-core --no-run --offline` and the 100%
`cargo coverage --offline` gate.
