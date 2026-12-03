//! Remaining Layer 2 `Schema`/`BranchList` architectural spike witnesses
//! (`SPIKE-03`: `VS-SELF-02`, `VS-SCH-01`, `ARC-L2-02`), retained until
//! `L2-02a` promotes `Schema`/`BranchList` into `algebra/schema.rs`.
//!
//! `char_succ` and `CharSet` have been promoted to production Layer 2
//! (`algebra/char_range.rs` in `L2-01a` and `algebra/char_set.rs` in `L2-01b`).
//! This module exercises production [`CharSet`] inside the recursive `Schema` /
//! `BranchList` / `SchemaRule` witnesses.

use crate::algebra::char_range::CharRange;
use crate::algebra::char_set::CharSet;
#[cfg(verus_only)]
use crate::algebra::char_set::{spec_ranges_contains, spec_ranges_lt};
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use alloc::vec::Vec;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

// ═════════════════════════════════════════════════════════════════════════════
// 1. Opaque Recursive `BranchList` Inside Sealed `Schema` (`ARC-L2-02`)
// ═════════════════════════════════════════════════════════════════════════════
/// Branch combinator kind (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchKind {
    /// Disjunction of `>= 2` canonical non-`Empty`, non-`Union` schemas.
    Union,
    /// Conjunction of `>= 2` canonical non-`Empty`, non-`Intersection` schemas.
    Intersection,
}

/// Well-typed value universe for schema denotation (`ARC-L2-02`).
#[cfg_attr(
    not(verus_only),
    expect(dead_code, reason = "spec-only Verus denotation universe")
)]
pub enum SpecSchemaValue {
    /// Mathematical integer value.
    Int(int),
    /// Unicode scalar character value.
    Char(char),
}

/// Abstract canonical schema model (`ARC-L2-02`).
#[cfg_attr(
    not(verus_only),
    expect(dead_code, reason = "spec-only Verus canonical schema model")
)]
pub enum SpecSchema {
    /// Explicit empty denotation (`∅`).
    Empty,
    /// Closed integer interval `[lo, hi]` (`lo <= hi`).
    IntRange { lo: int, hi: int },
    /// Canonical non-empty Unicode scalar set.
    CharSet(Seq<(char, char)>),
    /// Canonical union of `>= 2` flat sorted branches.
    Union(Seq<Self>),
    /// Canonical intersection of `>= 2` flat sorted branches.
    Intersection(Seq<Self>),
}

/// Discriminant rank for canonical total ordering on `SpecSchema`.
pub open spec fn spec_schema_rank(s: SpecSchema) -> nat {
    match s {
        SpecSchema::Empty => 0,
        SpecSchema::IntRange { .. } => 1,
        SpecSchema::CharSet(_) => 2,
        SpecSchema::Union(_) => 3,
        SpecSchema::Intersection(_) => 4,
    }
}

/// Strict lexicographical order on `Seq<SpecSchema>`.
pub open spec fn spec_schema_seq_lt(a: Seq<SpecSchema>, b: Seq<SpecSchema>) -> bool
    decreases a, b, 0nat,
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] == b[0] {
        spec_schema_seq_lt(a.skip(1), b.skip(1))
    } else {
        spec_schema_lt(a[0], b[0])
    }
}

/// Strict canonical total order on `SpecSchema`.
pub open spec fn spec_schema_lt(a: SpecSchema, b: SpecSchema) -> bool
    decreases a, b, 1nat,
{
    if spec_schema_rank(a) != spec_schema_rank(b) {
        spec_schema_rank(a) < spec_schema_rank(b)
    } else {
        match (a, b) {
            (SpecSchema::Empty, SpecSchema::Empty) => false,
            (SpecSchema::IntRange { lo: l1, hi: h1 }, SpecSchema::IntRange { lo: l2, hi: h2 }) => {
                l1 < l2 || (l1 == l2 && h1 < h2)
            },
            (SpecSchema::CharSet(r1), SpecSchema::CharSet(r2)) => spec_ranges_lt(r1, r2),
            (SpecSchema::Union(xs), SpecSchema::Union(ys)) => spec_schema_seq_lt(xs, ys),
            (SpecSchema::Intersection(xs), SpecSchema::Intersection(ys)) => {
                spec_schema_seq_lt(xs, ys)
            },
            _ => false,
        }
    }
}

proof fn lemma_seq_head_tail_eq<T>(a: Seq<T>, b: Seq<T>)
    requires
        a.len() > 0,
        b.len() > 0,
        a[0] == b[0],
        a.skip(1) == b.skip(1),
    ensures
        a =~= b,
{
    assert(a =~= seq![a[0]] + a.skip(1));
    assert(b =~= seq![b[0]] + b.skip(1));
}

proof fn lemma_schema_seq_lt_irreflexive(a: Seq<SpecSchema>)
    ensures
        !spec_schema_seq_lt(a, a),
    decreases a, 0nat,
{
    if a.len() > 0 {
        lemma_schema_seq_lt_irreflexive(a.skip(1));
    }
}

proof fn lemma_schema_lt_irreflexive(a: SpecSchema)
    ensures
        !spec_schema_lt(a, a),
    decreases a, 1nat,
{
    match a {
        SpecSchema::Empty | SpecSchema::IntRange { .. } => {},
        SpecSchema::CharSet(r) => <CharSet as VerifiedOrd>::lemma_ord_irreflexive(r),
        SpecSchema::Union(xs) | SpecSchema::Intersection(xs) => {
            lemma_schema_seq_lt_irreflexive(xs);
        },
    }
}

proof fn lemma_schema_seq_lt_transitive(a: Seq<SpecSchema>, b: Seq<SpecSchema>, c: Seq<SpecSchema>)
    requires
        spec_schema_seq_lt(a, b),
        spec_schema_seq_lt(b, c),
    ensures
        spec_schema_seq_lt(a, c),
    decreases a, b, c, 0nat,
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        if a[0] == b[0] && b[0] == c[0] {
            lemma_schema_seq_lt_transitive(a.skip(1), b.skip(1), c.skip(1));
        } else if a[0] != b[0] && b[0] != c[0] {
            lemma_schema_lt_transitive(a[0], b[0], c[0]);
            lemma_schema_lt_irreflexive(a[0]);
        }
    }
}

proof fn lemma_schema_lt_transitive(a: SpecSchema, b: SpecSchema, c: SpecSchema)
    requires
        spec_schema_lt(a, b),
        spec_schema_lt(b, c),
    ensures
        spec_schema_lt(a, c),
    decreases a, b, c, 1nat,
{
    if spec_schema_rank(a) == spec_schema_rank(b) && spec_schema_rank(b) == spec_schema_rank(c) {
        match (a, b, c) {
            (SpecSchema::CharSet(r1), SpecSchema::CharSet(r2), SpecSchema::CharSet(r3)) => {
                <CharSet as VerifiedOrd>::lemma_ord_transitive(r1, r2, r3);
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys), SpecSchema::Union(zs))
            | (
                SpecSchema::Intersection(xs),
                SpecSchema::Intersection(ys),
                SpecSchema::Intersection(zs),
            ) => {
                lemma_schema_seq_lt_transitive(xs, ys, zs);
            },
            _ => {},
        }
    }
}

proof fn lemma_schema_seq_lt_total(a: Seq<SpecSchema>, b: Seq<SpecSchema>)
    ensures
        spec_schema_seq_lt(a, b) || a == b || spec_schema_seq_lt(b, a),
    decreases a, b, 0nat,
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 {
        if a[0] == b[0] {
            lemma_schema_seq_lt_total(a.skip(1), b.skip(1));
            if a.skip(1) == b.skip(1) {
                lemma_seq_head_tail_eq(a, b);
            }
        } else {
            lemma_schema_lt_total(a[0], b[0]);
        }
    }
}

proof fn lemma_schema_lt_total(a: SpecSchema, b: SpecSchema)
    ensures
        spec_schema_lt(a, b) || a == b || spec_schema_lt(b, a),
    decreases a, b, 1nat,
{
    if spec_schema_rank(a) == spec_schema_rank(b) {
        match (a, b) {
            (SpecSchema::CharSet(r1), SpecSchema::CharSet(r2)) => {
                <CharSet as VerifiedOrd>::lemma_ord_total(r1, r2);
            },
            (SpecSchema::Union(xs), SpecSchema::Union(ys))
            | (SpecSchema::Intersection(xs), SpecSchema::Intersection(ys)) => {
                lemma_schema_seq_lt_total(xs, ys);
            },
            _ => {},
        }
    }
}

impl SpecSchema {
    /// Denotational semantics `⟦self⟧(val)` over well-typed `SpecSchemaValue`.
    pub open spec fn denotes(self, val: SpecSchemaValue) -> bool
        decreases self,
    {
        match self {
            Self::Empty => false,
            Self::IntRange { lo, hi } => match val {
                SpecSchemaValue::Int(n) => lo <= n && n <= hi,
                SpecSchemaValue::Char(_) => false,
            },
            Self::CharSet(ranges) => match val {
                SpecSchemaValue::Char(c) => spec_ranges_contains(ranges, c),
                SpecSchemaValue::Int(_) => false,
            },
            Self::Union(branches) => exists|i: int|
                0 <= i < branches.len() && (#[trigger] branches[i]).denotes(val),
            Self::Intersection(branches) => forall|i: int|
                0 <= i < branches.len() ==> (#[trigger] branches[i]).denotes(val),
        }
    }
}

/// Sealed integer interval carrying `lo <= hi` (`ARC-L2-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntInterval {
    lo: i64,
    hi: i64,
}

impl IntInterval {
    /// Type invariant: non-inverted integer interval (`lo <= hi`).
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.lo <= self.hi
    }

    /// Logical `(lo, hi)` model.
    pub closed spec fn spec_bounds(self) -> (int, int) {
        (self.lo as int, self.hi as int)
    }

    /// Checked constructor rejecting inverted intervals (`lo > hi`).
    pub const fn try_new(lo: i64, hi: i64) -> (res: Option<Self>)
        ensures
            res.is_some() <==> lo <= hi,
            match res {
                Some(iv) => iv.spec_bounds() == (lo as int, hi as int),
                None => lo > hi,
            },
    {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Read `(lo, hi)` while proving `lo <= hi`.
    pub const fn bounds(&self) -> (b: (i64, i64))
        ensures
            b.0 <= b.1,
            (b.0 as int, b.1 as int) == self.spec_bounds(),
    {
        proof {
            use_type_invariant(self);
        }
        (self.lo, self.hi)
    }
}

/// Private structural node backing sealed [`Schema`].
///
/// Wrapping `SchemaNode` inside an opaque [`Schema`] eliminates the
/// tag-vs-`BranchList.kind` mismatch state (`Schema::Union` holding an
/// `Intersection` `BranchList`), achieving `I_repr = ∅` structurally.
#[derive(Debug)]
enum SchemaNode {
    Empty,
    IntRange(IntInterval),
    CharSet(CharSet),
    Union(BranchList),
    Intersection(BranchList),
}

/// Opaque recursive canonical branch list (`VS-SELF-02`, `ARC-L2-02`).
///
/// Enforces via `#[verifier::type_invariant]`:
/// 1. `items.len() >= 2`
/// 2. No `Schema::Empty` children
/// 3. Flatness wrt `self.kind` (no nested `Union` in `Union`, no nested
///    `Intersection` in `Intersection`)
/// 4. Strict canonical ordering (`spec_schema_lt(m[i], m[i + 1])`)
#[derive(Debug)]
pub struct BranchList {
    kind: BranchKind,
    items: Vec<Schema>,
}

/// Sealed canonical schema carrying `I_repr = ∅` (`VS-SELF-02`, `ARC-L2-02`).
#[derive(Debug)]
pub struct Schema {
    node: SchemaNode,
}

/// Specification predicate: is `child` allowed inside a `BranchList` of `kind`?
pub open spec fn spec_spec_child_allowed(kind: BranchKind, child: SpecSchema) -> bool {
    match child {
        SpecSchema::Empty => false,
        SpecSchema::Union(_) => kind != BranchKind::Union,
        SpecSchema::Intersection(_) => kind != BranchKind::Intersection,
        SpecSchema::IntRange { .. } | SpecSchema::CharSet(_) => true,
    }
}

/// Specification predicate: is `items` a valid canonical branch list for `kind`?
pub open spec fn spec_branch_models_valid(kind: BranchKind, models: Seq<SpecSchema>) -> bool {
    models.len() >= 2 && (forall|i: int|
        0 <= i < models.len() ==> spec_spec_child_allowed(kind, #[trigger] models[i])) && (forall|
        i: int,
    |
        0 <= i < models.len() - 1 ==> spec_schema_lt(#[trigger] models[i], models[i + 1]))
}

impl Model for Schema {
    type M = SpecSchema;

    closed spec fn model(&self) -> SpecSchema {
        self.spec_model()
    }
}

impl StableModel for Schema {

}

impl BranchList {
    /// Logical branch combinator kind.
    pub closed spec fn spec_kind(self) -> BranchKind {
        self.kind
    }

    /// Deep sequence of child [`SpecSchema`] models.
    ///
    /// Note the explicit bounds guard inside the `Seq::new` closure so Verus
    /// proves termination for every universally quantified `i: int`.
    pub closed spec fn spec_items_model(self) -> Seq<SpecSchema>
        decreases self,
    {
        Seq::new(
            self.items@.len(),
            |i: int|
                if 0 <= i < self.items@.len() {
                    self.items@[i].spec_model()
                } else {
                    SpecSchema::Empty
                },
        )
    }

    /// Type invariant: `len >= 2`, no `Empty`, flat wrt `self.kind`, and
    /// strictly sorted under `spec_schema_lt`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_branch_models_valid(self.kind, self.spec_items_model())
    }

    /// Read the combinator kind.
    #[must_use]
    pub const fn kind(&self) -> (k: BranchKind)
        ensures
            k == self.spec_kind(),
    {
        self.kind
    }

    /// Number of branches (statically proved `>= 2`).
    #[must_use]
    pub const fn len(&self) -> (n: usize)
        ensures
            n >= 2,
            n as nat == self.spec_items_model().len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.items.len()
    }

    /// Checked constructor with biconditional postcondition enforcing `len >= 2`,
    /// no `Empty`, flatness wrt `kind`, and strict canonical sorting.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves 0 <= i < len and i >= 1 before indexing i - 1"
    )]
    pub fn try_new(kind: BranchKind, items: Vec<Schema>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_branch_models_valid(kind, items.model()),
            match res {
                Some(bl) => bl.spec_kind() == kind && bl.spec_items_model() == items.model(),
                None => !spec_branch_models_valid(kind, items.model()),
            },
    {
        let len = items.len();
        if len < 2 {
            return None;
        }
        let mut i: usize = 0;
        while i < len
            invariant
                len == items@.len(),
                len >= 2,
                0 <= i <= len,
                forall|k: int|
                    0 <= k < i ==> spec_spec_child_allowed(kind, #[trigger] items.model()[k]),
                forall|k: int|
                    0 <= k < i - 1 ==> spec_schema_lt(
                        #[trigger] items.model()[k],
                        items.model()[k + 1],
                    ),
            decreases len - i,
        {
            let allowed = match &items[i].node {
                SchemaNode::Empty => false,
                SchemaNode::Union(_) => !matches!(kind, BranchKind::Union),
                SchemaNode::Intersection(_) => !matches!(kind, BranchKind::Intersection),
                SchemaNode::IntRange(_) | SchemaNode::CharSet(_) => true,
            };
            if !allowed {
                proof {
                    assert(!spec_spec_child_allowed(kind, items.model()[i as int]));
                }
                return None;
            }
            if i > 0 && !matches!(items[i - 1].verified_cmp(&items[i]), Ordering::Less) {
                proof {
                    assert(!spec_schema_lt(items.model()[i - 1], items.model()[i as int]));
                }
                return None;
            }
            i += 1;
        }
        proof {
            let ghost candidate = Self { kind, items };
            assert(candidate.spec_items_model() =~= items.model());
            assert(spec_branch_models_valid(kind, candidate.spec_items_model()));
        }
        let out = Self { kind, items };
        proof {
            assert(out.spec_items_model() =~= items.model());
        }
        Some(out)
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::comparison_chain,
    clippy::indexing_slicing,
    reason = "Verus proves 0 <= i < a.items.len() and 0 <= i < b.items.len() and verifies explicit `<`/`==` branches directly"
)]
fn cmp_branch_lists(a: &BranchList, b: &BranchList) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_schema_seq_lt(a.spec_items_model(), b.spec_items_model()),
        (ord == Ordering::Equal) <==> (a.spec_items_model() == b.spec_items_model()),
        (ord == Ordering::Greater) <==> spec_schema_seq_lt(
            b.spec_items_model(),
            a.spec_items_model(),
        ),
    decreases *a, *b, 0nat,
{
    let a_len = a.items.len();
    let b_len = b.items.len();
    let ghost am = a.spec_items_model();
    let ghost bm = b.spec_items_model();
    proof {
        assert(am.skip(0) =~= am);
        assert(bm.skip(0) =~= bm);
    }
    let mut i: usize = 0;
    while i < a_len && i < b_len
        invariant
            a_len == a.items@.len(),
            b_len == b.items@.len(),
            am == a.spec_items_model(),
            bm == b.spec_items_model(),
            0 <= i <= a_len,
            0 <= i <= b_len,
            forall|k: int| 0 <= k < i ==> am[k] == bm[k],
            spec_schema_seq_lt(am, bm) <==> spec_schema_seq_lt(
                am.skip(i as int),
                bm.skip(i as int),
            ),
            spec_schema_seq_lt(bm, am) <==> spec_schema_seq_lt(
                bm.skip(i as int),
                am.skip(i as int),
            ),
        decreases a_len - i,
    {
        let ghost sa = am.skip(i as int);
        let ghost sb = bm.skip(i as int);
        proof {
            assert(sa[0] == a.items@[i as int].spec_model());
            assert(sb[0] == b.items@[i as int].spec_model());
        }
        let item_ord = cmp_schemas(&a.items[i], &b.items[i]);
        if !matches!(item_ord, Ordering::Equal) {
            return item_ord;
        }
        proof {
            assert(sa.skip(1) =~= am.skip(i + 1));
            assert(sb.skip(1) =~= bm.skip(i + 1));
        }
        i += 1;
    }
    proof {
        assert(am.skip(i as int).len() == a_len - i);
        assert(bm.skip(i as int).len() == b_len - i);
    }
    if a_len == b_len {
        proof {
            assert(am =~= bm);
        }
        Ordering::Equal
    } else if a_len < b_len {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

const fn cmp_intervals(iv1: IntInterval, iv2: IntInterval) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> (iv1.spec_bounds().0 < iv2.spec_bounds().0 || (
        iv1.spec_bounds().0 == iv2.spec_bounds().0 && iv1.spec_bounds().1 < iv2.spec_bounds().1)),
        (ord == Ordering::Equal) <==> (iv1.spec_bounds() == iv2.spec_bounds()),
        (ord == Ordering::Greater) <==> (iv2.spec_bounds().0 < iv1.spec_bounds().0 || (
        iv2.spec_bounds().0 == iv1.spec_bounds().0 && iv2.spec_bounds().1 < iv1.spec_bounds().1)),
{
    let (l1, h1) = iv1.bounds();
    let (l2, h2) = iv2.bounds();
    if l1 != l2 {
        if l1 < l2 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else if h1 != h2 {
        if h1 < h2 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else {
        Ordering::Equal
    }
}

/// Total recursive comparison over [`Schema`] with ZERO dead arms.
fn cmp_schemas(a: &Schema, b: &Schema) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_schema_lt(a.spec_model(), b.spec_model()),
        (ord == Ordering::Equal) <==> (a.spec_model() == b.spec_model()),
        (ord == Ordering::Greater) <==> spec_schema_lt(b.spec_model(), a.spec_model()),
    decreases *a, *b, 1nat,
{
    match &a.node {
        SchemaNode::Empty => match &b.node {
            SchemaNode::Empty => Ordering::Equal,
            SchemaNode::IntRange(_)
            | SchemaNode::CharSet(_)
            | SchemaNode::Union(_)
            | SchemaNode::Intersection(_) => Ordering::Less,
        },
        SchemaNode::IntRange(iv1) => match &b.node {
            SchemaNode::Empty => Ordering::Greater,
            SchemaNode::IntRange(iv2) => cmp_intervals(*iv1, *iv2),
            SchemaNode::CharSet(_) | SchemaNode::Union(_) | SchemaNode::Intersection(_) => {
                Ordering::Less
            },
        },
        SchemaNode::CharSet(c1) => match &b.node {
            SchemaNode::Empty | SchemaNode::IntRange(_) => Ordering::Greater,
            SchemaNode::CharSet(c2) => c1.verified_cmp(c2),
            SchemaNode::Union(_) | SchemaNode::Intersection(_) => Ordering::Less,
        },
        SchemaNode::Union(b1) => match &b.node {
            SchemaNode::Empty | SchemaNode::IntRange(_) | SchemaNode::CharSet(_) => {
                Ordering::Greater
            },
            SchemaNode::Union(b2) => cmp_branch_lists(b1, b2),
            SchemaNode::Intersection(_) => Ordering::Less,
        },
        SchemaNode::Intersection(b1) => match &b.node {
            SchemaNode::Empty
            | SchemaNode::IntRange(_)
            | SchemaNode::CharSet(_)
            | SchemaNode::Union(_) => Ordering::Greater,
            SchemaNode::Intersection(b2) => cmp_branch_lists(b1, b2),
        },
    }
}

impl VerifiedEq for Schema {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!(cmp_schemas(self, other), Ordering::Equal)
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "Verus proves 0 <= i < bl.items.len() and structural decreases on recursive clone"
)]
fn clone_branch_list(bl: &BranchList) -> (out: BranchList)
    ensures
        out.spec_kind() == bl.spec_kind(),
        out.spec_items_model() == bl.spec_items_model(),
    decreases *bl, 0nat,
{
    proof {
        use_type_invariant(bl);
    }
    let len = bl.items.len();
    let ghost src_models = bl.spec_items_model();
    let mut items: Vec<Schema> = Vec::with_capacity(len);
    let mut i: usize = 0;
    while i < len
        invariant
            len == bl.items@.len(),
            src_models == bl.spec_items_model(),
            spec_branch_models_valid(bl.spec_kind(), src_models),
            0 <= i <= len,
            items@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] items@[k]).spec_model() == src_models[k],
        decreases len - i,
    {
        let cloned = clone_schema(&bl.items[i]);
        items.push(cloned);
        i += 1;
    }
    proof {
        let cloned_models = Seq::new(
            items@.len(),
            |k: int|
                if 0 <= k < items@.len() {
                    items@[k].spec_model()
                } else {
                    SpecSchema::Empty
                },
        );
        assert(cloned_models =~= src_models);
        assert(spec_branch_models_valid(bl.kind, cloned_models));
    }
    BranchList { kind: bl.kind, items }
}

fn clone_schema(s: &Schema) -> (out: Schema)
    ensures
        out.spec_model() == s.spec_model(),
    decreases *s, 1nat,
{
    proof {
        use_type_invariant(s);
    }
    match &s.node {
        SchemaNode::Empty => Schema { node: SchemaNode::Empty },
        SchemaNode::IntRange(iv) => Schema { node: SchemaNode::IntRange(*iv) },
        SchemaNode::CharSet(cs) => Schema { node: SchemaNode::CharSet(cs.verified_clone()) },
        SchemaNode::Union(bl) => Schema { node: SchemaNode::Union(clone_branch_list(bl)) },
        SchemaNode::Intersection(bl) => {
            Schema { node: SchemaNode::Intersection(clone_branch_list(bl)) }
        },
    }
}

impl VerifiedClone for Schema {
    fn verified_clone(&self) -> (out: Self) {
        clone_schema(self)
    }
}

impl VerifiedOrd for Schema {
    open spec fn spec_lt(a: SpecSchema, b: SpecSchema) -> bool {
        spec_schema_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: SpecSchema) {
        lemma_schema_lt_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: SpecSchema, b: SpecSchema, c: SpecSchema) {
        lemma_schema_lt_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: SpecSchema, b: SpecSchema) {
        lemma_schema_lt_total(a, b);
    }

    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        cmp_schemas(self, other)
    }
}

impl Schema {
    /// Recursive abstract model projection into [`SpecSchema`].
    pub closed spec fn spec_model(self) -> SpecSchema
        decreases self,
    {
        match self.node {
            SchemaNode::Empty => SpecSchema::Empty,
            SchemaNode::IntRange(iv) => SpecSchema::IntRange {
                lo: iv.spec_bounds().0,
                hi: iv.spec_bounds().1,
            },
            SchemaNode::CharSet(cs) => SpecSchema::CharSet(cs.model()),
            SchemaNode::Union(bl) => SpecSchema::Union(bl.spec_items_model()),
            SchemaNode::Intersection(bl) => SpecSchema::Intersection(bl.spec_items_model()),
        }
    }

    /// Type invariant ensuring `Union`/`Intersection` tags agree with their
    /// inner `BranchList::spec_kind()`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        match self.node {
            SchemaNode::Union(bl) => bl.spec_kind() == BranchKind::Union,
            SchemaNode::Intersection(bl) => bl.spec_kind() == BranchKind::Intersection,
            SchemaNode::Empty | SchemaNode::IntRange(_) | SchemaNode::CharSet(_) => true,
        }
    }

    /// Construct the explicit empty schema (`∅`).
    #[must_use]
    pub const fn empty() -> (s: Self)
        ensures
            s.model() == SpecSchema::Empty,
    {
        Self { node: SchemaNode::Empty }
    }

    /// Construct a closed integer interval schema (`lo <= hi`).
    pub const fn try_int_range(lo: i64, hi: i64) -> (res: Option<Self>)
        ensures
            res.is_some() <==> lo <= hi,
            match res {
                Some(s) => s.model() == (SpecSchema::IntRange { lo: lo as int, hi: hi as int }),
                None => lo > hi,
            },
    {
        match IntInterval::try_new(lo, hi) {
            Some(iv) => Some(Self { node: SchemaNode::IntRange(iv) }),
            None => None,
        }
    }

    /// Construct a `CharSet` schema.
    #[must_use]
    pub const fn char_set(cs: CharSet) -> (s: Self)
        ensures
            s.model() == SpecSchema::CharSet(cs.model()),
    {
        Self { node: SchemaNode::CharSet(cs) }
    }

    /// Construct a canonical `Union` schema from a verified `BranchList` of
    /// kind `BranchKind::Union`.
    #[expect(
        clippy::manual_map,
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Option match directly without closure spec plumbing"
    )]
    pub fn try_union(items: Vec<Self>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_branch_models_valid(BranchKind::Union, items.model()),
            match res {
                Some(s) => s.model() == SpecSchema::Union(items.model()),
                None => !spec_branch_models_valid(BranchKind::Union, items.model()),
            },
    {
        match BranchList::try_new(BranchKind::Union, items) {
            Some(bl) => Some(Self { node: SchemaNode::Union(bl) }),
            None => None,
        }
    }

    /// Construct a canonical `Intersection` schema from a verified `BranchList`
    /// of kind `BranchKind::Intersection`.
    #[expect(
        clippy::manual_map,
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Option match directly without closure spec plumbing"
    )]
    pub fn try_intersection(items: Vec<Self>) -> (res: Option<Self>)
        ensures
            res.is_some() <==> spec_branch_models_valid(BranchKind::Intersection, items.model()),
            match res {
                Some(s) => s.model() == SpecSchema::Intersection(items.model()),
                None => !spec_branch_models_valid(BranchKind::Intersection, items.model()),
            },
    {
        match BranchList::try_new(BranchKind::Intersection, items) {
            Some(bl) => Some(Self { node: SchemaNode::Intersection(bl) }),
            None => None,
        }
    }

    /// Total, panic-free intersection of two integer intervals returning
    /// `Schema::empty()` whenever the intervals are disjoint (`VS-SELF-02`).
    #[must_use]
    pub const fn intersect_int_intervals(a: IntInterval, b: IntInterval) -> (s: Self)
        ensures
            ({
                let lo = if a.spec_bounds().0 > b.spec_bounds().0 {
                    a.spec_bounds().0
                } else {
                    b.spec_bounds().0
                };
                let hi = if a.spec_bounds().1 < b.spec_bounds().1 {
                    a.spec_bounds().1
                } else {
                    b.spec_bounds().1
                };
                s.model() == if lo <= hi {
                    SpecSchema::IntRange { lo, hi }
                } else {
                    SpecSchema::Empty
                }
            }),
            forall|v: SpecSchemaValue| #[trigger]
                s.model().denotes(v) <==> (SpecSchema::IntRange {
                    lo: a.spec_bounds().0,
                    hi: a.spec_bounds().1,
                }.denotes(v) && SpecSchema::IntRange {
                    lo: b.spec_bounds().0,
                    hi: b.spec_bounds().1,
                }.denotes(v)),
    {
        let (a_lo, a_hi) = a.bounds();
        let (b_lo, b_hi) = b.bounds();
        let lo = if a_lo > b_lo {
            a_lo
        } else {
            b_lo
        };
        let hi = if a_hi < b_hi {
            a_hi
        } else {
            b_hi
        };
        match IntInterval::try_new(lo, hi) {
            Some(iv) => Self { node: SchemaNode::IntRange(iv) },
            None => Self::empty(),
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// 4. `SchemaValue`, `SchemaRule::lemma_schema_exact`, and Named Witnesses
// ═════════════════════════════════════════════════════════════════════════════
/// Carrier projection into the well-typed schema value universe (`ARC-L2-02`).
pub trait SchemaValue: StableModel {
    /// Embed a logical carrier model into [`SpecSchemaValue`].
    spec fn to_schema_val(v: Self::M) -> SpecSchemaValue;
}

impl SchemaValue for i64 {
    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
        SpecSchemaValue::Int(v)
    }
}

impl SchemaValue for char {
    open spec fn to_schema_val(v: char) -> SpecSchemaValue {
        SpecSchemaValue::Char(v)
    }
}

/// Verified schema reflection contract (`VS-SCH-01`, `ARC-L2-02`).
pub trait SchemaRule<T: SchemaValue + 'static>: SpecRule<T> {
    /// Canonical specification schema for this rule.
    spec fn spec_schema() -> SpecSchema;

    /// Executable canonical schema matching [`Self::spec_schema`].
    fn schema() -> (s: Schema)
        requires
            Self::rule_wf(),
        ensures
            s.model() == Self::spec_schema(),
    ;

    /// Machine-checked denotational exactness (`⟦schema()⟧ = carried(R)`).
    proof fn lemma_schema_exact(v: T::M)
        requires
            Self::rule_wf(),
        ensures
            Self::spec_schema().denotes(T::to_schema_val(v)) <==> Self::spec_carried(v),
    ;
}

/// Typed rejection error for [`IntRangeRule`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutOfIntRange;

impl Model for OutOfIntRange {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Concrete closed integer interval rule `LO <= x <= HI` implementing
/// `SpecRule`, `Rule`, and `SchemaRule`.
pub struct IntRangeRule<const LO: i64, const HI: i64>;

impl<const LO: i64, const HI: i64> SpecRule<i64> for IntRangeRule<LO, HI> {
    type Error = OutOfIntRange;

    open spec fn rule_wf() -> bool {
        LO <= HI
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        (LO as int) <= raw && raw <= (HI as int)
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        (LO as int) <= val && val <= (HI as int)
    }

    open spec fn spec_error(raw: int) -> OutOfIntRange {
        OutOfIntRange
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl<const LO: i64, const HI: i64> Rule<i64> for IntRangeRule<LO, HI> {
    fn refine(raw: i64) -> (res: Result<i64, OutOfIntRange>) {
        if LO <= raw && raw <= HI {
            Ok(raw)
        } else {
            Err(OutOfIntRange)
        }
    }
}

impl<const LO: i64, const HI: i64> SchemaRule<i64> for IntRangeRule<LO, HI> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::IntRange { lo: LO as int, hi: HI as int }
    }

    fn schema() -> (s: Schema) {
        crate::kernel::unwrap_proved_some(Schema::try_int_range(LO, HI))
    }

    proof fn lemma_schema_exact(v: int) {
    }
}

/// Typed rejection error for [`SurrogateBridgeCharRule`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutsideSurrogateBridge;

impl Model for OutsideSurrogateBridge {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

/// Concrete `CharSet`-backed `SchemaRule<char>` admitting scalars in
/// `['\u{D700}'..='\u{E0FF}']`.
pub struct SurrogateBridgeCharRule;

impl SpecRule<char> for SurrogateBridgeCharRule {
    type Error = OutsideSurrogateBridge;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: char) -> bool {
        ('\u{D700}' as u32) <= (raw as u32) && (raw as u32) <= ('\u{E0FF}' as u32)
    }

    open spec fn spec_canon(raw: char) -> char {
        raw
    }

    open spec fn spec_carried(val: char) -> bool {
        ('\u{D700}' as u32) <= (val as u32) && (val as u32) <= ('\u{E0FF}' as u32)
    }

    open spec fn spec_error(raw: char) -> OutsideSurrogateBridge {
        OutsideSurrogateBridge
    }

    proof fn lemma_canon_carried(raw: char) {
    }

    proof fn lemma_carried_admits(val: char) {
    }

    proof fn lemma_carried_idempotent(val: char) {
    }
}

impl Rule<char> for SurrogateBridgeCharRule {
    #[expect(
        clippy::as_conversions,
        reason = "char -> u32 scalar widening is lossless"
    )]
    fn refine(raw: char) -> (res: Result<char, OutsideSurrogateBridge>) {
        if ('\u{D700}' as u32) <= (raw as u32) && (raw as u32) <= ('\u{E0FF}' as u32) {
            Ok(raw)
        } else {
            Err(OutsideSurrogateBridge)
        }
    }
}

impl SchemaRule<char> for SurrogateBridgeCharRule {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::CharSet(seq![('\u{D700}', '\u{E0FF}')])
    }

    fn schema() -> (s: Schema) {
        let cs = CharSet::from_range(CharRange::from_proven('\u{D700}', '\u{E0FF}'));
        Schema::char_set(cs)
    }

    proof fn lemma_schema_exact(v: char) {
        let ranges = seq![('\u{D700}', '\u{E0FF}')];
        if spec_ranges_contains(ranges, v) {
            let idx = choose|i: int|
                0 <= i < ranges.len() && CharRange::spec_contains(#[trigger] ranges[i], v);
            assert(idx == 0);
        }
        if ('\u{D700}' as u32) <= (v as u32) && (v as u32) <= ('\u{E0FF}' as u32) {
            assert(CharRange::spec_contains(ranges[0], v));
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════
// Named Spike Witnesses (discharged by Verus AND exercised at runtime)
// ═════════════════════════════════════════════════════════════════════════════
/// Witness 3: Opaque recursive `BranchList` inside `Schema`:
/// `Union([IntRange(0, 5), Intersection([IntRange(10, 20), IntRange(15, 25)])])`
/// verifies non-empty, `len >= 2`, strict canonical ordering, flatness wrt
/// `BranchKind` (allowing `Intersection` nested inside `Union`), and exact
/// recursive denotation.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::new + push directly without vec! macro expansion"
)]
fn witness_recursive_branch_list() -> (s: Schema)
    ensures
        s.model().denotes(SpecSchemaValue::Int(3)),
        s.model().denotes(SpecSchemaValue::Int(17)),
        !s.model().denotes(SpecSchemaValue::Int(12)),
        !s.model().denotes(SpecSchemaValue::Int(30)),
{
    let s_a = IntRangeRule::<0, 5>::schema();
    let s_b = IntRangeRule::<10, 20>::schema();
    let s_c = IntRangeRule::<15, 25>::schema();

    let mut inter_items: Vec<Schema> = Vec::new();
    inter_items.push(s_b);
    inter_items.push(s_c);
    proof {
        let m = inter_items.model();
        assert(m.len() == 2);
        assert(m[0] == (SpecSchema::IntRange { lo: 10, hi: 20 }));
        assert(m[1] == (SpecSchema::IntRange { lo: 15, hi: 25 }));
        assert(spec_schema_lt(m[0], m[1]));
        assert(spec_branch_models_valid(BranchKind::Intersection, m));
    }
    let inter = crate::kernel::unwrap_proved_some(Schema::try_intersection(inter_items));

    let mut union_items: Vec<Schema> = Vec::new();
    union_items.push(s_a);
    union_items.push(inter);
    proof {
        let m = union_items.model();
        assert(m.len() == 2);
        assert(m[0] == (SpecSchema::IntRange { lo: 0, hi: 5 }));
        assert(spec_schema_rank(m[0]) == 1);
        assert(spec_schema_rank(m[1]) == 4);
        assert(spec_schema_lt(m[0], m[1]));
        assert(spec_branch_models_valid(BranchKind::Union, m));
    }
    let union = crate::kernel::unwrap_proved_some(Schema::try_union(union_items));
    proof {
        match union.model() {
            SpecSchema::Union(ub) => {
                assert(ub.len() == 2);
                assert(ub[0] == (SpecSchema::IntRange { lo: 0, hi: 5 }));
                assert(ub[0].denotes(SpecSchemaValue::Int(3)));
                match ub[1] {
                    SpecSchema::Intersection(ib) => {
                        assert(ib.len() == 2);
                        assert(ib[0] == (SpecSchema::IntRange { lo: 10, hi: 20 }));
                        assert(ib[1] == (SpecSchema::IntRange { lo: 15, hi: 25 }));
                        assert forall|i: int| 0 <= i < ib.len() implies (#[trigger] ib[i]).denotes(
                            SpecSchemaValue::Int(17),
                        ) by {
                            if i == 0 {
                            } else {
                                assert(i == 1);
                            }
                        }
                        assert(ub[1].denotes(SpecSchemaValue::Int(17)));
                        assert(!ib[1].denotes(SpecSchemaValue::Int(12)));
                        assert(!ub[1].denotes(SpecSchemaValue::Int(12)));
                        assert(!ub[0].denotes(SpecSchemaValue::Int(12)));
                        assert forall|i: int| 0 <= i < ub.len() implies !(#[trigger] ub[i]).denotes(
                            SpecSchemaValue::Int(12),
                        ) by {
                            if i == 0 {
                            } else {
                                assert(i == 1);
                            }
                        }
                        assert(!ib[0].denotes(SpecSchemaValue::Int(30)));
                        assert(!ub[1].denotes(SpecSchemaValue::Int(30)));
                        assert(!ub[0].denotes(SpecSchemaValue::Int(30)));
                        assert forall|i: int| 0 <= i < ub.len() implies !(#[trigger] ub[i]).denotes(
                            SpecSchemaValue::Int(30),
                        ) by {
                            if i == 0 {
                            } else {
                                assert(i == 1);
                            }
                        }
                    },
                    _ => assert(false),
                }
            },
            _ => assert(false),
        }
    }
    union
}

/// Witness 4a (overlap): `IntRangeRule<0, 10>` and `IntRangeRule<5, 15>`
/// share the concrete witness value `7`, linked via `lemma_schema_exact`.
fn witness_schema_overlap() -> (out: (Schema, Schema))
    ensures
        out.0.model().denotes(SpecSchemaValue::Int(7)),
        out.1.model().denotes(SpecSchemaValue::Int(7)),
        IntRangeRule::<0, 10>::spec_carried(7),
        IntRangeRule::<5, 15>::spec_carried(7),
{
    let s1 = IntRangeRule::<0, 10>::schema();
    let s2 = IntRangeRule::<5, 15>::schema();
    proof {
        IntRangeRule::<0, 10>::lemma_schema_exact(7);
        IntRangeRule::<5, 15>::lemma_schema_exact(7);
    }
    (s1, s2)
}

/// Witness 4b (disjoint): `IntRangeRule<0, 5>` and `IntRangeRule<10, 20>` have
/// empty intersection (`forall|v| !(s1.denotes(v) && s2.denotes(v))`), and
/// `Schema::intersect_int_intervals` evaluates to `Schema::Empty`.
fn witness_schema_disjoint() -> (out: (Schema, Schema, Schema))
    ensures
        forall|v: SpecSchemaValue| !(out.0.model().denotes(v) && out.1.model().denotes(v)),
        out.2.model() == SpecSchema::Empty,
{
    let s1 = IntRangeRule::<0, 5>::schema();
    let s2 = IntRangeRule::<10, 20>::schema();
    let iv1 = crate::kernel::unwrap_proved_some(IntInterval::try_new(0, 5));
    let iv2 = crate::kernel::unwrap_proved_some(IntInterval::try_new(10, 20));
    let inter = Schema::intersect_int_intervals(iv1, iv2);
    proof {
        assert forall|v: SpecSchemaValue| !(s1.model().denotes(v) && s2.model().denotes(v)) by {
            match v {
                SpecSchemaValue::Int(n) => {
                    IntRangeRule::<0, 5>::lemma_schema_exact(n);
                    IntRangeRule::<10, 20>::lemma_schema_exact(n);
                },
                SpecSchemaValue::Char(_) => {},
            }
        }
        assert(inter.model() == SpecSchema::Empty);
    }
    (s1, s2, inter)
}

/// Witness 4c (`Schema::Empty`): denotes no value in `SpecSchemaValue`.
const fn witness_schema_empty() -> (s: Schema)
    ensures
        s.model() == SpecSchema::Empty,
        forall|v: SpecSchemaValue| !s.model().denotes(v),
{
    Schema::empty()
}

} // verus!
impl Clone for Schema {
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl PartialEq for Schema {
    fn eq(&self, other: &Self) -> bool {
        self.verified_eq(other)
    }
}

impl Eq for Schema {}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use core::cmp::Ordering;

    use super::{
        BranchKind, BranchList, IntInterval, IntRangeRule, OutOfIntRange, OutsideSurrogateBridge,
        Schema, SchemaRule, SurrogateBridgeCharRule, witness_recursive_branch_list,
        witness_schema_disjoint, witness_schema_empty, witness_schema_overlap,
    };
    use crate::algebra::char_range::CharRange;
    use crate::algebra::char_set::CharSet;
    use crate::kernel::traits::{Rule, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn r(lo: char, hi: char) -> CharRange {
        CharRange::try_new(lo, hi).expect("valid test range")
    }

    #[test]
    fn branch_list_invariants_and_interval_intersections() {
        assert!(IntInterval::try_new(10, 5).is_none());
        let iv_a = IntInterval::try_new(0, 10).expect("valid");
        let iv_b = IntInterval::try_new(5, 15).expect("valid");
        let iv_c = IntInterval::try_new(20, 30).expect("valid");
        assert_eq!(
            Schema::intersect_int_intervals(iv_a, iv_b),
            Schema::try_int_range(5, 10).expect("valid")
        );
        assert_eq!(
            Schema::intersect_int_intervals(iv_b, iv_a),
            Schema::try_int_range(5, 10).expect("valid")
        );
        assert_eq!(Schema::intersect_int_intervals(iv_a, iv_c), Schema::empty());
        assert!(Schema::try_int_range(5, 0).is_none());

        let r1 = IntRangeRule::<0, 5>::schema();
        let r2 = IntRangeRule::<0, 10>::schema();
        let r3 = IntRangeRule::<1, 5>::schema();
        assert!(BranchList::try_new(BranchKind::Union, vec![r1.clone()]).is_none());
        assert!(Schema::try_union(vec![r1.clone()]).is_none());
        assert!(Schema::try_intersection(vec![r1.clone()]).is_none());
        assert!(Schema::try_union(vec![Schema::empty(), r1.clone()]).is_none());
        assert!(Schema::try_union(vec![r2.clone(), r1.clone()]).is_none());
        assert!(Schema::try_union(vec![r1.clone(), r1.clone()]).is_none());

        let u_valid = Schema::try_union(vec![r1.clone(), r2.clone()]).expect("valid union");
        let i_valid = Schema::try_intersection(vec![r1.clone(), r2.clone()]).expect("valid inter");
        assert!(Schema::try_union(vec![r3.clone(), u_valid.clone()]).is_none());
        assert!(Schema::try_intersection(vec![r3, i_valid.clone()]).is_none());

        let rec = witness_recursive_branch_list();
        let nested_in_inter =
            Schema::try_intersection(vec![r1.clone(), u_valid]).expect("cross-kind ok");
        assert!(rec.verified_eq(&rec.clone()));
        assert!(!rec.verified_eq(&nested_in_inter));
        let empty_s = Schema::empty();
        assert_eq!(empty_s.verified_clone(), empty_s);
        assert_eq!(i_valid.clone(), i_valid);

        let bl = BranchList::try_new(BranchKind::Union, vec![r1, r2]).expect("valid branch list");
        assert_eq!(bl.kind(), BranchKind::Union);
        assert_eq!(bl.len(), 2);
    }

    #[test]
    fn schema_total_ordering_covers_all_variant_pairs() {
        let empty = witness_schema_empty();
        let r1 = IntRangeRule::<0, 5>::schema();
        let r2 = IntRangeRule::<0, 10>::schema();
        let r3 = IntRangeRule::<1, 5>::schema();
        let cs1 = Schema::char_set(CharSet::from_range(r('a', 'b')));
        let cs2 = Schema::char_set(CharSet::from_range(r('a', 'c')));
        let cs3 = Schema::char_set(CharSet::from_range(r('b', 'c')));
        let cs_long =
            Schema::char_set(CharSet::try_new(vec![r('a', 'b'), r('d', 'e')]).expect("cs_long"));
        let u1 = Schema::try_union(vec![r1.clone(), r2.clone()]).expect("u1");
        let u2 = Schema::try_union(vec![r1.clone(), r3.clone()]).expect("u2");
        let u3 = Schema::try_union(vec![r1.clone(), r2.clone(), r3.clone()]).expect("u3");
        let inter = Schema::try_intersection(vec![r1.clone(), r2.clone()]).expect("inter");

        // Cross-variant ordering across all 5 variants (both directions).
        let ladder = [empty, r1.clone(), cs1.clone(), u1.clone(), inter];
        for (i, lhs) in ladder.iter().enumerate() {
            assert_eq!(lhs.verified_cmp(lhs), Ordering::Equal);
            for rhs in ladder.iter().skip(i + 1) {
                assert_eq!(lhs.verified_cmp(rhs), Ordering::Less);
                assert_eq!(rhs.verified_cmp(lhs), Ordering::Greater);
            }
        }
        assert_eq!(cs1.clone(), cs1);

        // Within-variant IntRange, CharSet, and BranchList comparisons.
        assert_eq!(r1.verified_cmp(&r3), Ordering::Less);
        assert_eq!(r3.verified_cmp(&r1), Ordering::Greater);
        assert_eq!(r1.verified_cmp(&r2), Ordering::Less);
        assert_eq!(r2.verified_cmp(&r1), Ordering::Greater);

        assert_eq!(cs1.verified_cmp(&cs3), Ordering::Less);
        assert_eq!(cs3.verified_cmp(&cs1), Ordering::Greater);
        assert_eq!(cs1.verified_cmp(&cs2), Ordering::Less);
        assert_eq!(cs2.verified_cmp(&cs1), Ordering::Greater);
        assert_eq!(cs1.verified_cmp(&cs_long), Ordering::Less);
        assert_eq!(cs_long.verified_cmp(&cs1), Ordering::Greater);

        assert_eq!(u1.verified_cmp(&u2), Ordering::Less);
        assert_eq!(u2.verified_cmp(&u1), Ordering::Greater);
        assert_eq!(u1.verified_cmp(&u3), Ordering::Less);
        assert_eq!(u3.verified_cmp(&u1), Ordering::Greater);
    }

    #[test]
    fn schema_rule_exactness_and_named_witnesses() {
        assert_eq!(IntRangeRule::<0, 10>::refine(7), Ok(7));
        assert_eq!(IntRangeRule::<0, 10>::refine(-1), Err(OutOfIntRange));
        assert_eq!(IntRangeRule::<0, 10>::refine(11), Err(OutOfIntRange));

        assert_eq!(SurrogateBridgeCharRule::refine('\u{D7FF}'), Ok('\u{D7FF}'));
        assert_eq!(SurrogateBridgeCharRule::refine('\u{E000}'), Ok('\u{E000}'));
        assert_eq!(
            SurrogateBridgeCharRule::refine('A'),
            Err(OutsideSurrogateBridge)
        );
        assert_eq!(
            SurrogateBridgeCharRule::refine('\u{F000}'),
            Err(OutsideSurrogateBridge)
        );
        let bridge_schema = SurrogateBridgeCharRule::schema();
        assert_eq!(
            bridge_schema,
            Schema::char_set(CharSet::from_range(r('\u{D700}', '\u{E0FF}')))
        );

        let (o1, o2) = witness_schema_overlap();
        assert_eq!(o1.verified_cmp(&o2), Ordering::Less);

        let (d1, d2, d_inter) = witness_schema_disjoint();
        assert_eq!(d1.verified_cmp(&d2), Ordering::Less);
        assert_eq!(d_inter, Schema::empty());
    }
}
