//! Layer 1 unconditional pure verification state machines and range engines
//! (`ARC-L1-06`, `ARC-STRAT-01`, `VS-CORE-07`, `VS-VERUS-04`).
//!
//! Every engine in this module compiles and verifies unconditionally on default
//! features (`#![no_std]` + `alloc`, zero external ecosystem dependencies):
//!
//! - [`StreamingSeqBound`]: bounded wire sequence counter for `LenItems`.
//! - [`StreamingMapBound`]: bounded distinct-key last-wins map counter for
//!   `LenEntries`.
//! - [`HttpUrlLenGuard`]: `1..=2048` UTF-8 byte-length guard for HTTP(S) URLs.
//! - [`DateDaysBound`]: proleptic Gregorian CE-day range engine (`i32`).
//! - [`DateTimeTicksBound`]: `2_000_000_000` ticks/sec timestamp range engine
//!   preserving full sub-second and leap-second ordering (`nanos in 0..2_000_000_000`).
//! - [`DecimalRangeBound`]: overflow-free cross-scale decimal ordering, range,
//!   scale, and precision engine over `(mantissa: i128, scale: u32)`.

use crate::kernel::traits::{Check, Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
use crate::trusted_std::{Gate, force_gate, sealed::GateSealed};
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

// ─── Shared bound-order and range errors ─────────────────────────────────────
/// Error returned when a closed range bound is inverted (`lo > hi`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BoundOrderError;

impl Model for BoundOrderError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for BoundOrderError {

}

impl VerifiedClone for BoundOrderError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for BoundOrderError {
    #[inline]
    fn verified_eq(&self, _other: &Self) -> (eq: bool) {
        true
    }
}

/// Structured rejection for a value falling outside a closed bound `[min, max]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum RangeBoundError<T> {
    /// Observed value was strictly less than the lower bound.
    TooLow {
        /// Observed value.
        actual: T,
        /// Inclusive lower bound.
        min: T,
    },
    /// Observed value was strictly greater than the upper bound.
    TooHigh {
        /// Observed value.
        actual: T,
        /// Inclusive upper bound.
        max: T,
    },
}

impl<T: Model> Model for RangeBoundError<T> {
    type M = RangeBoundError<T::M>;

    open spec fn model(&self) -> RangeBoundError<T::M> {
        match self {
            Self::TooLow { actual, min } => RangeBoundError::TooLow {
                actual: actual.model(),
                min: min.model(),
            },
            Self::TooHigh { actual, max } => RangeBoundError::TooHigh {
                actual: actual.model(),
                max: max.model(),
            },
        }
    }
}

impl<T: StableModel> StableModel for RangeBoundError<T> {

}

impl<T: VerifiedClone> VerifiedClone for RangeBoundError<T> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        match self {
            Self::TooLow { actual, min } => Self::TooLow {
                actual: actual.verified_clone(),
                min: min.verified_clone(),
            },
            Self::TooHigh { actual, max } => Self::TooHigh {
                actual: actual.verified_clone(),
                max: max.verified_clone(),
            },
        }
    }
}

impl<T: VerifiedEq> VerifiedEq for RangeBoundError<T> {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::TooLow { actual: a1, min: b1 }, Self::TooLow { actual: a2, min: b2 })
            | (
                Self::TooHigh { actual: a1, max: b1 },
                Self::TooHigh { actual: a2, max: b2 },
            ) => a1.verified_eq(a2) && b1.verified_eq(b2),
            (Self::TooLow { .. }, Self::TooHigh { .. })
            | (Self::TooHigh { .. }, Self::TooLow { .. }) => false,
        }
    }
}

/// Finalisation error for [`StreamingSeqBound`] and [`StreamingMapBound`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StreamBoundError {
    /// Fewer than `min` items or distinct keys were observed.
    TooShort {
        /// Exact observed count (`< min`).
        actual: usize,
        /// Minimum required count.
        min: usize,
    },
    /// More than `max` items or distinct keys were observed.
    TooLong {
        /// Saturating observed count (`>= max`, and `> max` whenever `max < usize::MAX`).
        actual: usize,
        /// Maximum permitted count.
        max: usize,
    },
    /// Total wire map entries exceeded the `O(max)` streaming wire-entry cap
    /// (for example, via duplicate-key flooding).
    WireCapExceeded {
        /// Maximum permitted total wire entries (`max_map_wire_entries(max)`).
        max_wire_entries: usize,
    },
}

impl Model for StreamBoundError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for StreamBoundError {

}

impl VerifiedClone for StreamBoundError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for StreamBoundError {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::TooShort { actual: a1, min: b1 }, Self::TooShort { actual: a2, min: b2 })
            | (Self::TooLong { actual: a1, max: b1 }, Self::TooLong { actual: a2, max: b2 }) => *a1
                == *a2 && *b1 == *b2,
            (
                Self::WireCapExceeded { max_wire_entries: m1 },
                Self::WireCapExceeded { max_wire_entries: m2 },
            ) => *m1 == *m2,
            (Self::TooShort { .. }, Self::TooLong { .. } | Self::WireCapExceeded { .. })
            | (Self::TooLong { .. }, Self::TooShort { .. } | Self::WireCapExceeded { .. })
            | (Self::WireCapExceeded { .. }, Self::TooShort { .. } | Self::TooLong { .. }) => false,
        }
    }
}

// ─── Engine 1: StreamingSeqBound ─────────────────────────────────────────────
/// Outcome of stepping [`StreamingSeqBound`] with one wire item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SeqStreamStep {
    /// Item fits within `MAX` and may be buffered.
    Accept,
    /// `MAX` has been exceeded; discard/drain the item without buffering.
    Drain,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SeqPhase {
    Accepting { count: usize },
    Draining { seen: usize },
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus proves x < usize::MAX in the increment branch"
)]
#[inline]
pub(crate) const fn saturating_inc_usize(x: usize) -> (out: usize)
    ensures
        out == if x < usize::MAX {
            (x + 1) as usize
        } else {
            usize::MAX
        },
{
    if x < usize::MAX {
        x + 1
    } else {
        usize::MAX
    }
}

/// Sealed compile-time gate enforcing `MIN <= MAX` for const-generic streaming
/// bound state machines (`StreamingSeqBound`, `StreamingMapBound`).
pub struct BoundOrderGate<const MIN: usize, const MAX: usize>;

impl<const MIN: usize, const MAX: usize> GateSealed for BoundOrderGate<MIN, MAX> {

}

impl<const MIN: usize, const MAX: usize> Gate for BoundOrderGate<MIN, MAX> {
    #[verifier::external_body]
    const VALID: () = assert!(MIN <= MAX, "minimum bound must not exceed maximum bound");

    open spec fn gate_wf() -> bool {
        MIN <= MAX
    }
}

spec fn spec_seq_phase_wf(phase: SeqPhase, total_seen: nat, min: usize, max: usize) -> bool {
    min <= max && match phase {
        SeqPhase::Accepting { count } => count <= max && total_seen == count as nat,
        SeqPhase::Draining { seen } => total_seen > max as nat && seen == if total_seen
            <= usize::MAX as nat {
            total_seen as usize
        } else {
            usize::MAX
        },
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus proves count < max <= usize::MAX before incrementing"
)]
#[inline]
const fn step_seq_phase(phase: SeqPhase, max: usize) -> (out: (SeqPhase, SeqStreamStep))
    requires
        match phase {
            SeqPhase::Accepting { count } => count <= max,
            SeqPhase::Draining { .. } => true,
        },
    ensures
        match (phase, out) {
            (SeqPhase::Accepting { count }, (next_phase, step)) => if count < max {
                next_phase == SeqPhase::Accepting { count: (count + 1) as usize } && step
                    == SeqStreamStep::Accept
            } else {
                next_phase == SeqPhase::Draining {
                    seen: if count < usize::MAX {
                        (count + 1) as usize
                    } else {
                        usize::MAX
                    },
                } && step == SeqStreamStep::Drain
            },
            (SeqPhase::Draining { seen }, (next_phase, step)) => next_phase == SeqPhase::Draining {
                seen: if seen < usize::MAX {
                    (seen + 1) as usize
                } else {
                    usize::MAX
                },
            } && step == SeqStreamStep::Drain,
        },
{
    match phase {
        SeqPhase::Accepting { count } => {
            if count < max {
                (SeqPhase::Accepting { count: count + 1 }, SeqStreamStep::Accept)
            } else {
                (SeqPhase::Draining { seen: saturating_inc_usize(count) }, SeqStreamStep::Drain)
            }
        },
        SeqPhase::Draining { seen } => (
            SeqPhase::Draining { seen: saturating_inc_usize(seen) },
            SeqStreamStep::Drain,
        ),
    }
}

#[inline]
const fn finish_seq_phase(phase: SeqPhase, min: usize, max: usize) -> (res: Result<
    usize,
    StreamBoundError,
>)
    requires
        min <= max,
        match phase {
            SeqPhase::Accepting { count } => count <= max,
            SeqPhase::Draining { .. } => true,
        },
    ensures
        match (phase, res) {
            (SeqPhase::Accepting { count }, Ok(out)) => out == count && min <= count && count
                <= max,
            (
                SeqPhase::Accepting { count },
                Err(StreamBoundError::TooShort { actual, min: m }),
            ) => actual == count && count < min && m == min,
            (
                SeqPhase::Draining { seen },
                Err(StreamBoundError::TooLong { actual, max: m }),
            ) => actual == seen && m == max,
            _ => false,
        },
{
    match phase {
        SeqPhase::Accepting { count } => {
            if count < min {
                Err(StreamBoundError::TooShort { actual: count, min })
            } else {
                Ok(count)
            }
        },
        SeqPhase::Draining { seen } => Err(StreamBoundError::TooLong { actual: seen, max }),
    }
}

#[expect(
    clippy::rest_pattern_accessible_field,
    reason = "draining phase caps buffered count at max regardless of seen count"
)]
#[inline]
const fn seq_phase_buffered(phase: SeqPhase, max: usize) -> (count: usize)
    requires
        match phase {
            SeqPhase::Accepting { count } => count <= max,
            SeqPhase::Draining { .. } => true,
        },
    ensures
        count <= max,
        count == match phase {
            SeqPhase::Accepting { count } => count,
            SeqPhase::Draining { .. } => max,
        },
{
    match phase {
        SeqPhase::Accepting { count } => count,
        SeqPhase::Draining { .. } => max,
    }
}

#[expect(
    clippy::rest_pattern_accessible_field,
    reason = "phase tag alone determines draining state"
)]
#[inline]
const fn seq_phase_is_draining(phase: SeqPhase) -> (draining: bool)
    ensures
        draining == matches!(phase, SeqPhase::Draining { .. }),
{
    matches!(phase, SeqPhase::Draining { .. })
}

/// Pure verified streaming sequence cardinality state machine (`ARC-L1-06`).
///
/// Guarantees:
/// - [`Self::buffered_count`] never exceeds `MAX`;
/// - [`Self::is_draining`] is monotonic (once draining, stays draining forever);
/// - [`Self::finish`] returns `Ok(count)` iff `MIN <= spec_total_seen() <= MAX`.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct StreamingSeqBound<const MIN: usize, const MAX: usize> {
    phase: SeqPhase,
    #[cfg_attr(
        not(verus_only),
        expect(dead_code, reason = "ghost total count read in Verus specs")
    )]
    total_seen: Ghost<nat>,
}

impl<const MIN: usize, const MAX: usize> StreamingSeqBound<MIN, MAX> {
    /// Exact mathematical count of all items observed so far.
    pub closed spec fn spec_total_seen(self) -> nat {
        self.total_seen@
    }

    /// Logical buffered item count (capped at `MAX`).
    pub closed spec fn spec_buffered_count(self) -> nat {
        match self.phase {
            SeqPhase::Accepting { count } => count as nat,
            SeqPhase::Draining { .. } => MAX as nat,
        }
    }

    /// Logical draining predicate (`true` iff more than `MAX` items were seen).
    pub closed spec fn spec_is_draining(self) -> bool {
        matches!(self.phase, SeqPhase::Draining { .. })
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_seq_phase_wf(self.phase, self.total_seen@, MIN, MAX)
    }

    /// Create a new [`StreamingSeqBound`] in the accepting state (`count == 0`).
    ///
    /// Enforces `MIN <= MAX` at compile time via [`BoundOrderGate`]:
    ///
    /// ```compile_fail
    /// use vs_core::primitive::pure_engines::StreamingSeqBound;
    /// let _ = StreamingSeqBound::<3, 2>::new();
    /// ```
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::unreachable,
            reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
        )
    )]
    #[inline]
    #[must_use]
    pub const fn new() -> (out: Self)
        ensures
            MIN <= MAX,
            out.spec_total_seen() == 0,
            out.spec_buffered_count() == 0,
            !out.spec_is_draining(),
    {
        force_gate::<BoundOrderGate<MIN, MAX>>();
        Self { phase: SeqPhase::Accepting { count: 0 }, total_seen: Ghost(0nat) }
    }

    /// Return the number of items currently accepted into the bounded buffer
    /// (statically proved `<= MAX`).
    #[inline]
    #[must_use]
    pub const fn buffered_count(&self) -> (count: usize)
        ensures
            count <= MAX,
            count as nat == self.spec_buffered_count(),
    {
        proof {
            use_type_invariant(self);
        }
        seq_phase_buffered(self.phase, MAX)
    }

    /// Return `true` iff the state machine has entered the monotonic draining
    /// phase (`spec_total_seen() > MAX`).
    #[inline]
    #[must_use]
    pub const fn is_draining(&self) -> (draining: bool)
        ensures
            draining == self.spec_is_draining(),
            draining <==> self.spec_total_seen() > MAX as nat,
    {
        proof {
            use_type_invariant(self);
        }
        seq_phase_is_draining(self.phase)
    }

    /// Step the state machine upon receiving one wire item.
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::unreachable,
            reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
        )
    )]
    #[inline]
    pub const fn step_item(&mut self) -> (step: SeqStreamStep)
        ensures
            final(self).spec_total_seen() == old(self).spec_total_seen() + 1,
            final(self).spec_buffered_count() <= MAX as nat,
            old(self).spec_is_draining() ==> final(self).spec_is_draining(),
            match step {
                SeqStreamStep::Accept => !old(self).spec_is_draining()
                    && !final(self).spec_is_draining() && final(self).spec_buffered_count() == old(
                    self,
                ).spec_buffered_count() + 1,
                SeqStreamStep::Drain => final(self).spec_is_draining()
                    && final(self).spec_buffered_count() == MAX as nat,
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost next_total = self.total_seen@ + 1;
        let (next_phase, step) = step_seq_phase(self.phase, MAX);
        *self = Self { phase: next_phase, total_seen: Ghost(next_total) };
        step
    }

    /// Finalise the sequence stream, accepting iff `MIN <= spec_total_seen() <= MAX`.
    ///
    /// # Errors
    ///
    /// Returns [`StreamBoundError::TooShort`] if fewer than `MIN` items arrived,
    /// or [`StreamBoundError::TooLong`] if more than `MAX` items arrived.
    #[inline]
    pub const fn finish(self) -> (res: Result<usize, StreamBoundError>)
        ensures
            res.is_ok() <==> (MIN as nat <= self.spec_total_seen() && self.spec_total_seen()
                <= MAX as nat),
            match res {
                Ok(count) => count as nat == self.spec_total_seen() && MIN <= count && count <= MAX,
                Err(StreamBoundError::TooShort { actual, min }) => actual as nat
                    == self.spec_total_seen() && actual < MIN && min == MIN,
                Err(StreamBoundError::TooLong { actual, max }) => self.spec_total_seen()
                    > MAX as nat && max == MAX && actual == if self.spec_total_seen()
                    <= usize::MAX as nat {
                    self.spec_total_seen() as usize
                } else {
                    usize::MAX
                },
                Err(StreamBoundError::WireCapExceeded { .. }) => false,
            },
    {
        proof {
            use_type_invariant(&self);
        }
        finish_seq_phase(self.phase, MIN, MAX)
    }
}

impl<const MIN: usize, const MAX: usize> Default for StreamingSeqBound<MIN, MAX> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// ─── Engine 2: StreamingMapBound ─────────────────────────────────────────────
/// Mathematical `O(max_distinct)` wire-entry cap for [`StreamingMapBound`].
///
/// Permits up to `2 * max_distinct` wire entries (saturating at `usize::MAX`)
/// so legitimate duplicate-key overwrites succeed while hostile duplicate-key
/// floods abort in strictly bounded `O(max_distinct)` wire work.
pub open spec fn spec_max_map_wire_entries(max_distinct: usize) -> nat {
    if (max_distinct as nat) * 2 <= usize::MAX as nat {
        (max_distinct as nat) * 2
    } else {
        usize::MAX as nat
    }
}

/// Compute the `O(max_distinct)` total wire-entry cap (`2 * max_distinct`,
/// saturating at `usize::MAX`) enforced by [`StreamingMapBound`].
#[expect(
    clippy::arithmetic_side_effects,
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "Verus proves max_distinct <= usize::MAX / 2 before multiplying by 2"
)]
#[inline]
#[must_use]
pub const fn max_map_wire_entries(max_distinct: usize) -> (cap: usize)
    ensures
        cap as nat == spec_max_map_wire_entries(max_distinct),
        cap >= max_distinct,
{
    if max_distinct <= usize::MAX / 2 {
        max_distinct * 2
    } else {
        usize::MAX
    }
}

/// Outcome of stepping [`StreamingMapBound`] with one wire map key.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MapStreamStep {
    /// New distinct key within `MAX` and within the wire-entry cap; insert into
    /// the map.
    Insert,
    /// Duplicate of an already accepted key within the wire-entry cap;
    /// overwrite existing entry without increasing the distinct-key count.
    Overwrite,
    /// More than `MAX` distinct keys observed; drain remaining entries without
    /// growing the map.
    Drain,
    /// Total wire entries exceeded `max_map_wire_entries(MAX)` (for example,
    /// via duplicate-key flooding); abort immediately without decoding further
    /// values or tail entries.
    WireCapExceeded,
}

/// Strictly ascending key sequence under `K::spec_lt`.
pub open spec fn spec_strictly_sorted_keys<K: VerifiedOrd>(s: Seq<K>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> K::spec_lt(s[i].model(), s[j].model())
}

/// Mathematical set of key models present in `s`.
pub open spec fn spec_keys_set<K: Model>(s: Seq<K>) -> Set<K::M>
    decreases s.len(),
{
    if s.len() == 0 {
        Set::empty()
    } else {
        spec_keys_set(s.drop_last()).insert(s.last().model())
    }
}

/// Membership characterization for [`spec_keys_set`].
proof fn lemma_keys_set_contains<K: Model>(s: Seq<K>, m: K::M)
    ensures
        spec_keys_set(s).contains(m) <==> exists|i: int|
            0 <= i < s.len() && (#[trigger] s[i]).model() == m,
    decreases s.len(),
{
    if s.len() > 0 {
        let prefix = s.drop_last();
        lemma_keys_set_contains(prefix, m);
        if spec_keys_set(s).contains(m) {
            if m == s.last().model() {
                assert(s[s.len() - 1].model() == m);
            } else {
                let i = choose|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).model() == m;
                assert(s[i].model() == m);
            }
        }
        if exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).model() == m {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).model() == m;
            if i < prefix.len() {
                assert(prefix[i].model() == m);
            }
        }
    }
}

/// Proves that a strictly sorted key sequence represents a set whose
/// cardinality equals the sequence length.
proof fn lemma_sorted_keys_set_len<K: VerifiedOrd>(s: Seq<K>)
    requires
        spec_strictly_sorted_keys(s),
    ensures
        spec_keys_set(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let prefix = s.drop_last();
        let last = s.last();
        lemma_sorted_keys_set_len(prefix);
        lemma_keys_set_contains(prefix, last.model());
        assert(!spec_keys_set(prefix).contains(last.model())) by {
            if spec_keys_set(prefix).contains(last.model()) {
                let i = choose|i: int|
                    0 <= i < prefix.len() && (#[trigger] prefix[i]).model() == last.model();
                assert(K::spec_lt(s[i].model(), s[s.len() - 1].model()));
                K::lemma_ord_irreflexive(last.model());
            }
        };
    }
}

enum KeyLookup {
    Found,
    NotFound { insert_at: usize },
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "Verus binary-search invariants prove lo <= mid < hi <= keys.len()"
)]
fn binary_search_key<K: VerifiedOrd>(keys: &[K], target: &K) -> (lookup: KeyLookup)
    requires
        spec_strictly_sorted_keys(keys@),
    ensures
        match lookup {
            KeyLookup::Found => spec_keys_set(keys@).contains(target.model()),
            KeyLookup::NotFound { insert_at } => !spec_keys_set(keys@).contains(target.model())
                && insert_at <= keys@.len() && (forall|i: int|
                0 <= i < insert_at ==> K::spec_lt((#[trigger] keys@[i]).model(), target.model()))
                && (forall|i: int|
                insert_at <= i < keys@.len() ==> K::spec_lt(
                    target.model(),
                    (#[trigger] keys@[i]).model(),
                )),
        },
{
    let mut lo: usize = 0;
    let mut hi: usize = keys.len();
    while lo < hi
        invariant
            lo <= hi <= keys@.len(),
            spec_strictly_sorted_keys(keys@),
            forall|i: int|
                0 <= i < lo ==> K::spec_lt((#[trigger] keys@[i]).model(), target.model()),
            forall|i: int|
                hi <= i < keys@.len() ==> K::spec_lt(target.model(), (#[trigger] keys@[i]).model()),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        match keys[mid].verified_cmp(target) {
            Ordering::Less => {
                proof {
                    assert forall|i: int| 0 <= i < mid + 1 implies K::spec_lt(
                        (#[trigger] keys@[i]).model(),
                        target.model(),
                    ) by {
                        if i < mid {
                            K::lemma_ord_transitive(
                                keys@[i].model(),
                                keys@[mid as int].model(),
                                target.model(),
                            );
                        }
                    };
                }
                lo = mid + 1;
            },
            Ordering::Greater => {
                proof {
                    assert forall|i: int| mid <= i < keys@.len() implies K::spec_lt(
                        target.model(),
                        (#[trigger] keys@[i]).model(),
                    ) by {
                        if i > mid {
                            K::lemma_ord_transitive(
                                target.model(),
                                keys@[mid as int].model(),
                                keys@[i].model(),
                            );
                        }
                    };
                }
                hi = mid;
            },
            Ordering::Equal => {
                proof {
                    assert(keys@[mid as int].model() == target.model());
                    lemma_keys_set_contains(keys@, target.model());
                }
                return KeyLookup::Found;
            },
        }
    }
    proof {
        lemma_keys_set_contains(keys@, target.model());
        assert(!spec_keys_set(keys@).contains(target.model())) by {
            if spec_keys_set(keys@).contains(target.model()) {
                let i = choose|i: int|
                    0 <= i < keys@.len() && (#[trigger] keys@[i]).model() == target.model();
                if i < lo {
                    K::lemma_ord_irreflexive(target.model());
                } else {
                    K::lemma_ord_irreflexive(target.model());
                }
            }
        };
    }
    KeyLookup::NotFound { insert_at: lo }
}

enum MapPhase<K> {
    Accepting { keys: Vec<K>, wire_entries: usize },
    Draining,
    WireCapExceeded { buffered: usize },
}

spec fn spec_map_phase_wf<K: VerifiedOrd>(
    phase: MapPhase<K>,
    seen_keys: Set<K::M>,
    total_wire_entries: nat,
    accepted_wire_entries: nat,
    max: usize,
) -> bool {
    accepted_wire_entries <= spec_max_map_wire_entries(max) && accepted_wire_entries
        <= total_wire_entries && match phase {
        MapPhase::Accepting { keys, wire_entries } => keys@.len() <= max
            && spec_strictly_sorted_keys(keys@) && seen_keys == spec_keys_set(keys@)
            && seen_keys.len() == keys@.len() && wire_entries as nat == total_wire_entries
            && wire_entries as nat == accepted_wire_entries && wire_entries as nat
            <= spec_max_map_wire_entries(max),
        MapPhase::Draining => seen_keys.len() > max as nat,
        MapPhase::WireCapExceeded { buffered } => buffered <= max && total_wire_entries
            > spec_max_map_wire_entries(max),
    }
}

spec fn spec_map_phase_buffered<K>(phase: MapPhase<K>, max: usize) -> nat {
    match phase {
        MapPhase::Accepting { keys, .. } => keys@.len(),
        MapPhase::Draining => max as nat,
        MapPhase::WireCapExceeded { buffered } => buffered as nat,
    }
}

spec fn spec_map_phase_draining<K>(phase: MapPhase<K>) -> bool {
    matches!(phase, MapPhase::Draining)
}

spec fn spec_map_phase_wire_cap_exceeded<K>(phase: MapPhase<K>) -> bool {
    matches!(phase, MapPhase::WireCapExceeded { .. })
}

#[expect(
    clippy::rest_pattern_accessible_field,
    reason = "buffered distinct-key count ignores wire_entries counter"
)]
#[inline]
const fn map_phase_buffered<K>(phase: &MapPhase<K>, max: usize) -> (count: usize)
    requires
        match *phase {
            MapPhase::Accepting { keys, .. } => keys@.len() <= max,
            MapPhase::Draining => true,
            MapPhase::WireCapExceeded { buffered } => buffered <= max,
        },
    ensures
        count <= max,
        count as nat == spec_map_phase_buffered(*phase, max),
{
    match phase {
        MapPhase::Accepting { keys, .. } => keys.len(),
        MapPhase::Draining => max,
        MapPhase::WireCapExceeded { buffered } => *buffered,
    }
}

#[inline]
const fn map_phase_is_draining<K>(phase: &MapPhase<K>) -> (draining: bool)
    ensures
        draining == spec_map_phase_draining(*phase),
{
    matches!(phase, MapPhase::Draining)
}

#[expect(
    clippy::rest_pattern_accessible_field,
    reason = "phase tag alone determines wire-cap-exceeded state"
)]
#[inline]
const fn map_phase_is_wire_cap_exceeded<K>(phase: &MapPhase<K>) -> (exceeded: bool)
    ensures
        exceeded == spec_map_phase_wire_cap_exceeded(*phase),
{
    matches!(phase, MapPhase::WireCapExceeded { .. })
}

#[expect(
    clippy::rest_pattern_accessible_field,
    reason = "finalisation inspects keys or phase tag without wire_entries/buffered"
)]
#[inline]
fn finish_map_phase<K: VerifiedOrd>(
    phase: MapPhase<K>,
    Ghost(seen_keys): Ghost<Set<K::M>>,
    Ghost(total_wire_entries): Ghost<nat>,
    Ghost(accepted_wire_entries): Ghost<nat>,
    min: usize,
    max: usize,
) -> (res: Result<usize, StreamBoundError>)
    requires
        min <= max,
        spec_map_phase_wf(phase, seen_keys, total_wire_entries, accepted_wire_entries, max),
    ensures
        res.is_ok() <==> (min as nat <= seen_keys.len() && seen_keys.len() <= max as nat
            && !spec_map_phase_wire_cap_exceeded(phase)),
        match res {
            Ok(count) => count as nat == seen_keys.len() && min <= count && count <= max
                && !spec_map_phase_wire_cap_exceeded(phase),
            Err(StreamBoundError::TooShort { actual, min: m }) => actual as nat == seen_keys.len()
                && actual < min && m == min && !spec_map_phase_wire_cap_exceeded(phase),
            Err(StreamBoundError::TooLong { actual, max: m }) => seen_keys.len() > max as nat && m
                == max && actual as nat <= seen_keys.len() && actual == if max < usize::MAX {
                (max + 1) as usize
            } else {
                usize::MAX
            },
            Err(
                StreamBoundError::WireCapExceeded { max_wire_entries },
            ) => spec_map_phase_wire_cap_exceeded(phase) && total_wire_entries
                > spec_max_map_wire_entries(max) && max_wire_entries as nat
                == spec_max_map_wire_entries(max),
        },
{
    match phase {
        MapPhase::Accepting { keys, .. } => {
            let count = keys.len();
            if count < min {
                Err(StreamBoundError::TooShort { actual: count, min })
            } else {
                Ok(count)
            }
        },
        MapPhase::Draining => Err(
            StreamBoundError::TooLong { actual: saturating_inc_usize(max), max },
        ),
        MapPhase::WireCapExceeded { .. } => Err(
            StreamBoundError::WireCapExceeded { max_wire_entries: max_map_wire_entries(max) },
        ),
    }
}

/// Proves that inserting `key_m` at `insert_at` into strictly sorted `old_keys`
/// preserves strict order, updates `spec_keys_set`, and increments cardinality.
proof fn lemma_insert_sorted_key<K: VerifiedOrd>(
    old_keys: Seq<K>,
    new_keys: Seq<K>,
    insert_at: int,
    key_m: K::M,
)
    requires
        spec_strictly_sorted_keys(old_keys),
        0 <= insert_at <= old_keys.len(),
        new_keys.len() == old_keys.len() + 1,
        new_keys[insert_at].model() == key_m,
        forall|i: int| 0 <= i < insert_at ==> (#[trigger] new_keys[i]) == old_keys[i],
        forall|i: int|
            insert_at < i < new_keys.len() ==> (#[trigger] new_keys[i]) == old_keys[i - 1],
        forall|i: int| 0 <= i < insert_at ==> K::spec_lt((#[trigger] old_keys[i]).model(), key_m),
        forall|i: int|
            insert_at <= i < old_keys.len() ==> K::spec_lt(key_m, (#[trigger] old_keys[i]).model()),
    ensures
        spec_strictly_sorted_keys(new_keys),
        spec_keys_set(new_keys) =~= spec_keys_set(old_keys).insert(key_m),
        spec_keys_set(new_keys).len() == new_keys.len(),
{
    assert(spec_strictly_sorted_keys(new_keys)) by {
        assert forall|i: int, j: int| 0 <= i < j < new_keys.len() implies K::spec_lt(
            new_keys[i].model(),
            new_keys[j].model(),
        ) by {
            if j < insert_at {
                assert(new_keys[i] == old_keys[i] && new_keys[j] == old_keys[j]);
            } else if i == insert_at {
                assert(new_keys[i].model() == key_m);
                assert(new_keys[j] == old_keys[j - 1]);
            } else if j == insert_at {
                assert(new_keys[i] == old_keys[i]);
                assert(new_keys[j].model() == key_m);
            } else if i > insert_at {
                assert(new_keys[i] == old_keys[i - 1] && new_keys[j] == old_keys[j - 1]);
            } else {
                assert(new_keys[i] == old_keys[i]);
                assert(new_keys[j] == old_keys[j - 1]);
            }
        };
    };
    assert(spec_keys_set(new_keys) =~= spec_keys_set(old_keys).insert(key_m)) by {
        assert forall|m: K::M| #[trigger]
            spec_keys_set(new_keys).contains(m) <==> spec_keys_set(old_keys).insert(key_m).contains(
                m,
            ) by {
            lemma_keys_set_contains(new_keys, m);
            lemma_keys_set_contains(old_keys, m);
            if spec_keys_set(new_keys).contains(m) {
                let idx = choose|idx: int|
                    0 <= idx < new_keys.len() && (#[trigger] new_keys[idx]).model() == m;
                if idx < insert_at {
                    assert(old_keys[idx].model() == m);
                } else if idx > insert_at {
                    assert(old_keys[idx - 1].model() == m);
                }
            }
            if spec_keys_set(old_keys).insert(key_m).contains(m) {
                if m == key_m {
                    assert(new_keys[insert_at].model() == m);
                } else {
                    let idx = choose|idx: int|
                        0 <= idx < old_keys.len() && (#[trigger] old_keys[idx]).model() == m;
                    if idx < insert_at {
                        assert(new_keys[idx].model() == m);
                    } else {
                        assert(new_keys[idx + 1].model() == m);
                    }
                }
            }
        };
    };
    lemma_sorted_keys_set_len(new_keys);
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::rest_pattern_accessible_field,
    reason = "Verus proves *wire_entries < max_wire <= usize::MAX before incrementing; WireCapExceeded tag ignores buffered count"
)]
#[cfg_attr(
    not(verus_only),
    expect(
        unused_variables,
        clippy::needless_pass_by_ref_mut,
        reason = "ghost seen-key set and wire counters updated solely in Verus proof blocks"
    )
)]
fn step_map_phase<K: VerifiedOrd>(
    phase: &mut MapPhase<K>,
    seen_keys: &mut Ghost<Set<K::M>>,
    total_wire_entries: &mut Ghost<nat>,
    accepted_wire_entries: &mut Ghost<nat>,
    max: usize,
    key: K,
) -> (step: MapStreamStep)
    requires
        spec_map_phase_wf(
            *old(phase),
            old(seen_keys)@,
            old(total_wire_entries)@,
            old(accepted_wire_entries)@,
            max,
        ),
    ensures
        spec_map_phase_wf(
            *final(phase),
            final(seen_keys)@,
            final(total_wire_entries)@,
            final(accepted_wire_entries)@,
            max,
        ),
        final(seen_keys)@ == old(seen_keys)@.insert(key.model()),
        final(total_wire_entries)@ == old(total_wire_entries)@ + 1,
        final(accepted_wire_entries)@ <= spec_max_map_wire_entries(max),
        spec_map_phase_buffered(*final(phase), max) <= max as nat,
        spec_map_phase_draining(*old(phase)) ==> spec_map_phase_draining(*final(phase)),
        spec_map_phase_wire_cap_exceeded(*old(phase)) ==> spec_map_phase_wire_cap_exceeded(
            *final(phase),
        ),
        match step {
            MapStreamStep::Insert => !spec_map_phase_draining(*old(phase))
                && !spec_map_phase_wire_cap_exceeded(*old(phase)) && !spec_map_phase_draining(
                *final(phase),
            ) && !spec_map_phase_wire_cap_exceeded(*final(phase)) && !old(seen_keys)@.contains(
                key.model(),
            ) && final(seen_keys)@.len() == old(seen_keys)@.len() + 1 && spec_map_phase_buffered(
                *final(phase),
                max,
            ) == spec_map_phase_buffered(*old(phase), max) + 1 && final(accepted_wire_entries)@
                == old(accepted_wire_entries)@ + 1,
            MapStreamStep::Overwrite => !spec_map_phase_draining(*old(phase))
                && !spec_map_phase_wire_cap_exceeded(*old(phase)) && !spec_map_phase_draining(
                *final(phase),
            ) && !spec_map_phase_wire_cap_exceeded(*final(phase)) && old(seen_keys)@.contains(
                key.model(),
            ) && final(seen_keys)@.len() == old(seen_keys)@.len() && spec_map_phase_buffered(
                *final(phase),
                max,
            ) == spec_map_phase_buffered(*old(phase), max) && final(accepted_wire_entries)@ == old(
                accepted_wire_entries,
            )@ + 1,
            MapStreamStep::Drain => spec_map_phase_draining(*final(phase))
                && spec_map_phase_buffered(*final(phase), max) == max as nat
                && final(accepted_wire_entries)@ == old(accepted_wire_entries)@,
            MapStreamStep::WireCapExceeded => spec_map_phase_wire_cap_exceeded(*final(phase))
                && final(total_wire_entries)@ > spec_max_map_wire_entries(max)
                && final(accepted_wire_entries)@ == old(accepted_wire_entries)@
                && spec_map_phase_buffered(*final(phase), max) == spec_map_phase_buffered(
                *old(phase),
                max,
            ),
        },
{
    let ghost key_m = key.model();
    let max_wire = max_map_wire_entries(max);
    match phase {
        MapPhase::Accepting { keys, wire_entries } => match binary_search_key(
            keys.as_slice(),
            &key,
        ) {
            KeyLookup::Found => {
                if *wire_entries < max_wire {
                    *wire_entries += 1;
                    proof {
                        assert(seen_keys@.insert(key_m) =~= seen_keys@);
                        total_wire_entries@ = total_wire_entries@ + 1;
                        accepted_wire_entries@ = accepted_wire_entries@ + 1;
                    }
                    MapStreamStep::Overwrite
                } else {
                    let buffered = keys.len();
                    *phase = MapPhase::WireCapExceeded { buffered };
                    proof {
                        assert(seen_keys@.insert(key_m) =~= seen_keys@);
                        total_wire_entries@ = total_wire_entries@ + 1;
                    }
                    MapStreamStep::WireCapExceeded
                }
            },
            KeyLookup::NotFound { insert_at } => {
                if keys.len() < max {
                    if *wire_entries < max_wire {
                        let ghost old_keys = keys@;
                        keys.insert(insert_at, key);
                        *wire_entries += 1;
                        proof {
                            lemma_insert_sorted_key(old_keys, keys@, insert_at as int, key_m);
                            seen_keys@ = seen_keys@.insert(key_m);
                            total_wire_entries@ = total_wire_entries@ + 1;
                            accepted_wire_entries@ = accepted_wire_entries@ + 1;
                        }
                        MapStreamStep::Insert
                    } else {
                        let buffered = keys.len();
                        *phase = MapPhase::WireCapExceeded { buffered };
                        proof {
                            seen_keys@ = seen_keys@.insert(key_m);
                            total_wire_entries@ = total_wire_entries@ + 1;
                        }
                        MapStreamStep::WireCapExceeded
                    }
                } else {
                    *phase = MapPhase::Draining;
                    proof {
                        seen_keys@ = seen_keys@.insert(key_m);
                        total_wire_entries@ = total_wire_entries@ + 1;
                    }
                    MapStreamStep::Drain
                }
            },
        },
        MapPhase::Draining => {
            proof {
                if seen_keys@.contains(key_m) {
                    assert(seen_keys@.insert(key_m) =~= seen_keys@);
                }
                seen_keys@ = seen_keys@.insert(key_m);
                total_wire_entries@ = total_wire_entries@ + 1;
            }
            MapStreamStep::Drain
        },
        MapPhase::WireCapExceeded { .. } => {
            proof {
                if seen_keys@.contains(key_m) {
                    assert(seen_keys@.insert(key_m) =~= seen_keys@);
                }
                seen_keys@ = seen_keys@.insert(key_m);
                total_wire_entries@ = total_wire_entries@ + 1;
            }
            MapStreamStep::WireCapExceeded
        },
    }
}

/// Pure verified streaming map cardinality state machine with distinct-key
/// last-wins semantics and a strictly monotone `O(MAX)` wire-entry cap
/// (`ARC-L1-06`).
///
/// Guarantees:
/// - Duplicate keys overwrite in place without inflating the distinct-key count
///   (even when `distinct_count == MAX`), up to [`max_map_wire_entries`] for
///   `MAX` total wire entries;
/// - Total accepted steps (`Insert | Overwrite`) are statically proved never to
///   exceed [`max_map_wire_entries`] for `MAX`, preventing duplicate-key `DoS`
///   floods;
/// - Buffered distinct-key count never exceeds `MAX` (and drops stored keys on
///   entering `Draining` or `WireCapExceeded`);
/// - Both [`Self::is_draining`] and [`Self::is_wire_cap_exceeded`] are
///   monotonic;
/// - [`Self::finish`] accepts iff `MIN <= spec_distinct_count() <= MAX` and
///   `!spec_is_wire_cap_exceeded()`.
pub struct StreamingMapBound<K: VerifiedOrd, const MIN: usize, const MAX: usize> {
    phase: MapPhase<K>,
    seen_keys: Ghost<Set<K::M>>,
    total_wire_entries: Ghost<nat>,
    accepted_wire_entries: Ghost<nat>,
}

impl<K: VerifiedOrd, const MIN: usize, const MAX: usize> StreamingMapBound<K, MIN, MAX> {
    /// Exact mathematical set of all distinct key models observed so far.
    pub closed spec fn spec_seen_keys(self) -> Set<K::M> {
        self.seen_keys@
    }

    /// Exact mathematical count of all distinct keys observed so far.
    pub closed spec fn spec_distinct_count(self) -> nat {
        self.seen_keys@.len()
    }

    /// Exact mathematical count of all wire map entries observed so far.
    pub closed spec fn spec_total_wire_entries(self) -> nat {
        self.total_wire_entries@
    }

    /// Exact mathematical count of accepted (`Insert | Overwrite`) steps
    /// returned so far (statically proved `<= spec_max_map_wire_entries(MAX)`).
    pub closed spec fn spec_accepted_wire_entries(self) -> nat {
        self.accepted_wire_entries@
    }

    /// Logical buffered distinct-key count (capped at `MAX`).
    pub closed spec fn spec_buffered_count(self) -> nat {
        spec_map_phase_buffered(self.phase, MAX)
    }

    /// Logical draining predicate (`true` iff more than `MAX` distinct keys
    /// were observed).
    pub closed spec fn spec_is_draining(self) -> bool {
        spec_map_phase_draining(self.phase)
    }

    /// Logical wire-cap predicate (`true` iff total wire entries exceeded
    /// `spec_max_map_wire_entries(MAX)` before distinct keys exceeded `MAX`).
    pub closed spec fn spec_is_wire_cap_exceeded(self) -> bool {
        spec_map_phase_wire_cap_exceeded(self.phase)
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        MIN <= MAX && spec_map_phase_wf(
            self.phase,
            self.seen_keys@,
            self.total_wire_entries@,
            self.accepted_wire_entries@,
            MAX,
        )
    }

    /// Create a new [`StreamingMapBound`] in the accepting state (`0` distinct keys).
    ///
    /// Enforces `MIN <= MAX` at compile time via [`BoundOrderGate`]:
    ///
    /// ```compile_fail
    /// use vs_core::primitive::pure_engines::StreamingMapBound;
    /// let _ = StreamingMapBound::<i32, 3, 2>::new();
    /// ```
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::unreachable,
            reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
        )
    )]
    #[inline]
    #[must_use]
    pub fn new() -> (out: Self)
        ensures
            MIN <= MAX,
            out.spec_seen_keys() == Set::<K::M>::empty(),
            out.spec_distinct_count() == 0,
            out.spec_total_wire_entries() == 0,
            out.spec_accepted_wire_entries() == 0,
            out.spec_buffered_count() == 0,
            !out.spec_is_draining(),
            !out.spec_is_wire_cap_exceeded(),
    {
        force_gate::<BoundOrderGate<MIN, MAX>>();
        let keys: Vec<K> = Vec::new();
        proof {
            assert(spec_keys_set(keys@) =~= Set::<K::M>::empty());
        }
        Self {
            phase: MapPhase::Accepting { keys, wire_entries: 0 },
            seen_keys: Ghost(Set::empty()),
            total_wire_entries: Ghost(0nat),
            accepted_wire_entries: Ghost(0nat),
        }
    }

    /// Return the number of distinct keys currently buffered (proved `<= MAX`).
    #[inline]
    #[must_use]
    pub const fn buffered_count(&self) -> (count: usize)
        ensures
            count <= MAX,
            count as nat == self.spec_buffered_count(),
    {
        proof {
            use_type_invariant(self);
        }
        map_phase_buffered(&self.phase, MAX)
    }

    /// Return `true` iff the state machine has entered the monotonic draining
    /// phase (`spec_distinct_count() > MAX`).
    #[inline]
    #[must_use]
    pub const fn is_draining(&self) -> (draining: bool)
        ensures
            draining == self.spec_is_draining(),
            draining ==> self.spec_distinct_count() > MAX as nat,
    {
        proof {
            use_type_invariant(self);
        }
        map_phase_is_draining(&self.phase)
    }

    /// Return `true` iff the state machine has entered the monotonic
    /// wire-cap-exceeded phase (`spec_total_wire_entries() > spec_max_map_wire_entries(MAX)`).
    #[inline]
    #[must_use]
    pub const fn is_wire_cap_exceeded(&self) -> (exceeded: bool)
        ensures
            exceeded == self.spec_is_wire_cap_exceeded(),
            exceeded ==> self.spec_total_wire_entries() > spec_max_map_wire_entries(MAX),
    {
        proof {
            use_type_invariant(self);
        }
        map_phase_is_wire_cap_exceeded(&self.phase)
    }

    /// Step the state machine with one wire map key under distinct-key
    /// last-wins semantics with a strictly monotone `O(MAX)` wire-entry cap.
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::unreachable,
            reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
        )
    )]
    pub fn step_key(&mut self, key: K) -> (step: MapStreamStep)
        ensures
            final(self).spec_seen_keys() == old(self).spec_seen_keys().insert(key.model()),
            final(self).spec_total_wire_entries() == old(self).spec_total_wire_entries() + 1,
            final(self).spec_accepted_wire_entries() <= spec_max_map_wire_entries(MAX),
            final(self).spec_buffered_count() <= MAX as nat,
            old(self).spec_is_draining() ==> final(self).spec_is_draining(),
            old(self).spec_is_wire_cap_exceeded() ==> final(self).spec_is_wire_cap_exceeded(),
            match step {
                MapStreamStep::Insert => !old(self).spec_is_draining() && !old(
                    self,
                ).spec_is_wire_cap_exceeded() && !final(self).spec_is_draining()
                    && !final(self).spec_is_wire_cap_exceeded() && !old(
                    self,
                ).spec_seen_keys().contains(key.model()) && final(self).spec_distinct_count()
                    == old(self).spec_distinct_count() + 1 && final(self).spec_buffered_count()
                    == old(self).spec_buffered_count() + 1
                    && final(self).spec_accepted_wire_entries() == old(
                    self,
                ).spec_accepted_wire_entries() + 1,
                MapStreamStep::Overwrite => !old(self).spec_is_draining() && !old(
                    self,
                ).spec_is_wire_cap_exceeded() && !final(self).spec_is_draining()
                    && !final(self).spec_is_wire_cap_exceeded() && old(
                    self,
                ).spec_seen_keys().contains(key.model()) && final(self).spec_distinct_count()
                    == old(self).spec_distinct_count() && final(self).spec_buffered_count() == old(
                    self,
                ).spec_buffered_count() && final(self).spec_accepted_wire_entries() == old(
                    self,
                ).spec_accepted_wire_entries() + 1,
                MapStreamStep::Drain => final(self).spec_is_draining()
                    && final(self).spec_buffered_count() == MAX as nat
                    && final(self).spec_accepted_wire_entries() == old(
                    self,
                ).spec_accepted_wire_entries(),
                MapStreamStep::WireCapExceeded => final(self).spec_is_wire_cap_exceeded()
                    && final(self).spec_total_wire_entries() > spec_max_map_wire_entries(MAX)
                    && final(self).spec_accepted_wire_entries() == old(
                    self,
                ).spec_accepted_wire_entries() && final(self).spec_buffered_count() == old(
                    self,
                ).spec_buffered_count(),
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        let empty_keys: Vec<K> = Vec::new();
        proof {
            assert(spec_keys_set(empty_keys@) =~= Set::<K::M>::empty());
        }
        let mut current = Self {
            phase: MapPhase::Accepting { keys: empty_keys, wire_entries: 0 },
            seen_keys: Ghost(Set::empty()),
            total_wire_entries: Ghost(0nat),
            accepted_wire_entries: Ghost(0nat),
        };
        core::mem::swap(self, &mut current);
        let mut phase = current.phase;
        let mut seen_keys = current.seen_keys;
        let mut total_wire_entries = current.total_wire_entries;
        let mut accepted_wire_entries = current.accepted_wire_entries;
        let step = step_map_phase(
            &mut phase,
            &mut seen_keys,
            &mut total_wire_entries,
            &mut accepted_wire_entries,
            MAX,
            key,
        );
        *self = Self { phase, seen_keys, total_wire_entries, accepted_wire_entries };
        step
    }

    /// Finalise the map stream, accepting iff
    /// `MIN <= spec_distinct_count() <= MAX` and `!spec_is_wire_cap_exceeded()`.
    ///
    /// # Errors
    ///
    /// Returns [`StreamBoundError::TooShort`] if fewer than `MIN` distinct keys
    /// arrived, [`StreamBoundError::TooLong`] (carrying the overflow trigger
    /// count `MAX.saturating_add(1)`) if more than `MAX` distinct keys arrived,
    /// or [`StreamBoundError::WireCapExceeded`] if total wire entries exceeded
    /// [`max_map_wire_entries`] for `MAX`.
    #[inline]
    pub fn finish(self) -> (res: Result<usize, StreamBoundError>)
        ensures
            res.is_ok() <==> (MIN as nat <= self.spec_distinct_count() && self.spec_distinct_count()
                <= MAX as nat && !self.spec_is_wire_cap_exceeded()),
            match res {
                Ok(count) => count as nat == self.spec_distinct_count() && MIN <= count && count
                    <= MAX && !self.spec_is_wire_cap_exceeded(),
                Err(StreamBoundError::TooShort { actual, min }) => actual as nat
                    == self.spec_distinct_count() && actual < MIN && min == MIN
                    && !self.spec_is_wire_cap_exceeded(),
                Err(StreamBoundError::TooLong { actual, max }) => self.spec_distinct_count()
                    > MAX as nat && max == MAX && actual as nat <= self.spec_distinct_count()
                    && actual == if MAX < usize::MAX {
                    (MAX + 1) as usize
                } else {
                    usize::MAX
                },
                Err(
                    StreamBoundError::WireCapExceeded { max_wire_entries },
                ) => self.spec_is_wire_cap_exceeded() && self.spec_total_wire_entries()
                    > spec_max_map_wire_entries(MAX) && max_wire_entries as nat
                    == spec_max_map_wire_entries(MAX),
            },
    {
        proof {
            use_type_invariant(&self);
        }
        finish_map_phase(
            self.phase,
            self.seen_keys,
            self.total_wire_entries,
            self.accepted_wire_entries,
            MIN,
            MAX,
        )
    }
}

impl<K: VerifiedOrd, const MIN: usize, const MAX: usize> Default for StreamingMapBound<
    K,
    MIN,
    MAX,
> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// ─── Engine 3: HttpUrlLenGuard ───────────────────────────────────────────────
/// Rejection error for [`HttpUrlLenGuard`] (`1..=2048` UTF-8 bytes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HttpUrlLenError {
    /// Input URL was empty (`0` bytes).
    Empty,
    /// Input URL exceeded [`HttpUrlLenGuard::MAX_LEN`] (`2048`) UTF-8 bytes.
    TooLong {
        /// Observed UTF-8 byte length (`> 2048`).
        actual: usize,
    },
}

impl Model for HttpUrlLenError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for HttpUrlLenError {

}

impl VerifiedClone for HttpUrlLenError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for HttpUrlLenError {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::Empty, Self::Empty) => true,
            (Self::TooLong { actual: a1 }, Self::TooLong { actual: a2 }) => *a1 == *a2,
            (Self::Empty, Self::TooLong { .. }) | (Self::TooLong { .. }, Self::Empty) => false,
        }
    }
}

/// Pure verified `1..=2048` UTF-8 byte-length guard for HTTP(S) URLs
/// (`ARC-L1-06`, `VS-CORE-07`).
///
/// Applied by Layer 4 `HttpUrl` to BOTH raw ingress and post-parse canonical
/// carried output so percent-encoding / punycode expansion never exceeds
/// `MAX_LEN`.
pub struct HttpUrlLenGuard;

impl HttpUrlLenGuard {
    /// Minimum permitted HTTP(S) URL length in UTF-8 bytes (`1`).
    pub const MIN_LEN: usize = 1;

    /// Maximum permitted HTTP(S) URL length in UTF-8 bytes (`2048`).
    pub const MAX_LEN: usize = 2_048;

    /// Specification predicate: `1 <= byte_len <= 2048`.
    pub open spec fn spec_admits_len(byte_len: int) -> bool {
        Self::MIN_LEN as int <= byte_len && byte_len <= Self::MAX_LEN as int
    }

    /// Deterministic rejection error specification for out-of-range byte lengths.
    pub open spec fn spec_error_len(byte_len: int) -> HttpUrlLenError {
        if byte_len < Self::MIN_LEN as int {
            HttpUrlLenError::Empty
        } else {
            HttpUrlLenError::TooLong { actual: byte_len as usize }
        }
    }

    /// Validate a UTF-8 byte length against `1..=2048`.
    ///
    /// # Errors
    ///
    /// Returns [`HttpUrlLenError::Empty`] if `byte_len == 0` or
    /// [`HttpUrlLenError::TooLong`] if `byte_len > 2048`.
    #[inline]
    pub const fn check_len(byte_len: usize) -> (res: Result<(), HttpUrlLenError>)
        ensures
            res.is_ok() <==> Self::spec_admits_len(byte_len as int),
            match res {
                Ok(()) => true,
                Err(e) => e == Self::spec_error_len(byte_len as int),
            },
    {
        if byte_len < Self::MIN_LEN {
            Err(HttpUrlLenError::Empty)
        } else if byte_len > Self::MAX_LEN {
            Err(HttpUrlLenError::TooLong { actual: byte_len })
        } else {
            Ok(())
        }
    }

    /// Validate a byte slice's length against `1..=2048`.
    ///
    /// # Errors
    ///
    /// Returns [`HttpUrlLenError::Empty`] if `bytes.is_empty()` or
    /// [`HttpUrlLenError::TooLong`] if `bytes.len() > 2048`.
    #[inline]
    pub const fn check_bytes(bytes: &[u8]) -> (res: Result<(), HttpUrlLenError>)
        ensures
            res.is_ok() <==> Self::spec_admits_len(bytes@.len() as int),
            match res {
                Ok(()) => true,
                Err(e) => e == Self::spec_error_len(bytes@.len() as int),
            },
    {
        Self::check_len(bytes.len())
    }

    /// Validate a UTF-8 string slice's byte length against `1..=2048`.
    ///
    /// # Errors
    ///
    /// Returns [`HttpUrlLenError::Empty`] if `input.is_empty()` or
    /// [`HttpUrlLenError::TooLong`] if `input.len() > 2048`.
    #[inline]
    pub const fn check_str(input: &str) -> (res: Result<(), HttpUrlLenError>)
        ensures
            res.is_ok() <==> Self::spec_admits_len(input.spec_bytes().len() as int),
            match res {
                Ok(()) => true,
                Err(e) => e == Self::spec_error_len(input.spec_bytes().len() as int),
            },
    {
        Self::check_bytes(input.as_bytes())
    }
}

impl Check<usize> for HttpUrlLenGuard {
    type Error = HttpUrlLenError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        Self::spec_admits_len(raw)
    }

    open spec fn spec_error(raw: int) -> HttpUrlLenError {
        Self::spec_error_len(raw)
    }

    #[inline]
    fn check(v: &usize) -> (res: Result<(), HttpUrlLenError>) {
        Self::check_len(*v)
    }
}

// ─── Engine 4: DateDaysBound ─────────────────────────────────────────────────
/// Pure verified days-since-epoch closed range bound (`i32` CE days, `ARC-L1-06`).
///
/// Enforces `lo <= hi` via `#[verifier::type_invariant]`. Unbounded one-sided
/// shapes (`at_least`, `at_most`) collapse canonically onto `[lo, i32::MAX]`
/// and `[i32::MIN, hi]` with zero extra enum variants.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct DateDaysBound {
    lo: i32,
    hi: i32,
}

impl Model for DateDaysBound {
    type M = (int, int);

    closed spec fn model(&self) -> (int, int) {
        (self.lo as int, self.hi as int)
    }
}

impl StableModel for DateDaysBound {

}

impl VerifiedClone for DateDaysBound {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DateDaysBound {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.lo == other.lo && self.hi == other.hi
    }
}

impl DateDaysBound {
    /// Inclusive lower bound in mathematical integers.
    pub closed spec fn spec_lo(self) -> int {
        self.lo as int
    }

    /// Inclusive upper bound in mathematical integers.
    pub closed spec fn spec_hi(self) -> int {
        self.hi as int
    }

    /// Range membership predicate `spec_lo() <= days <= spec_hi()`.
    pub open spec fn spec_contains(self, days: int) -> bool {
        self.spec_lo() <= days && days <= self.spec_hi()
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.lo <= self.hi
    }

    /// Construct a closed CE-days range `[lo, hi]`.
    ///
    /// # Errors
    ///
    /// Returns [`BoundOrderError`] when `lo > hi`.
    #[inline]
    pub const fn try_new(lo: i32, hi: i32) -> (res: Result<Self, BoundOrderError>)
        ensures
            res.is_ok() <==> lo <= hi,
            match res {
                Ok(b) => b.spec_lo() == lo as int && b.spec_hi() == hi as int,
                Err(_) => lo > hi,
            },
    {
        if lo <= hi {
            Ok(Self { lo, hi })
        } else {
            Err(BoundOrderError)
        }
    }

    /// Construct an infallible lower-bounded range `[lo, i32::MAX]`.
    #[inline]
    #[must_use]
    pub const fn at_least(lo: i32) -> (out: Self)
        ensures
            out.spec_lo() == lo as int,
            out.spec_hi() == i32::MAX as int,
    {
        Self { lo, hi: i32::MAX }
    }

    /// Construct an infallible upper-bounded range `[i32::MIN, hi]`.
    #[inline]
    #[must_use]
    pub const fn at_most(hi: i32) -> (out: Self)
        ensures
            out.spec_lo() == i32::MIN as int,
            out.spec_hi() == hi as int,
    {
        Self { lo: i32::MIN, hi }
    }

    /// Inclusive lower bound.
    #[inline]
    #[must_use]
    pub const fn lo(self) -> (lo: i32)
        ensures
            lo as int == self.spec_lo(),
            lo as int <= self.spec_hi(),
    {
        proof {
            use_type_invariant(&self);
        }
        self.lo
    }

    /// Inclusive upper bound.
    #[inline]
    #[must_use]
    pub const fn hi(self) -> (hi: i32)
        ensures
            hi as int == self.spec_hi(),
            self.spec_lo() <= hi as int,
    {
        proof {
            use_type_invariant(&self);
        }
        self.hi
    }

    /// Return `true` iff `days` lies within `[self.lo(), self.hi()]`.
    #[inline]
    #[must_use]
    pub const fn contains(self, days: i32) -> (ok: bool)
        ensures
            ok <==> self.spec_contains(days as int),
    {
        days >= self.lo && days <= self.hi
    }

    /// Validate `days` against `[self.lo(), self.hi()]`, returning a structured
    /// [`RangeBoundError`] on violation.
    ///
    /// # Errors
    ///
    /// Returns [`RangeBoundError::TooLow`] when `days < self.lo()` or
    /// [`RangeBoundError::TooHigh`] when `days > self.hi()`.
    #[inline]
    pub const fn check(self, days: i32) -> (res: Result<(), RangeBoundError<i32>>)
        ensures
            res.is_ok() <==> self.spec_contains(days as int),
            match res {
                Ok(()) => true,
                Err(RangeBoundError::TooLow { actual, min }) => actual == days && min as int
                    == self.spec_lo() && days < min,
                Err(RangeBoundError::TooHigh { actual, max }) => actual == days && max as int
                    == self.spec_hi() && days > max,
            },
    {
        if days < self.lo {
            Err(RangeBoundError::TooLow { actual: days, min: self.lo })
        } else if days > self.hi {
            Err(RangeBoundError::TooHigh { actual: days, max: self.hi })
        } else {
            Ok(())
        }
    }
}

// ─── Engine 5: DateTimeTicksBound ────────────────────────────────────────────
/// Tick resolution per second (`2_000_000_000` ticks/sec, `ARC-L1-06`).
///
/// Preserves both sub-second nanoseconds (`0..1_000_000_000`) and leap-second
/// nanoseconds (`1_000_000_000..2_000_000_000`) in strict instant order.
pub const TICKS_PER_SECOND: i128 = 2_000_000_000;

/// Exclusive upper bound on sub-second + leap-second nanoseconds (`2_000_000_000`).
pub const MAX_SUBSEC_NANOS_EXCLUSIVE: u32 = 2_000_000_000;

/// Mathematical tick projection `secs * 2_000_000_000 + nanos`.
pub open spec fn spec_timestamp_ticks(secs: int, nanos: int) -> int {
    secs * (TICKS_PER_SECOND as int) + nanos
}

/// Proves that `spec_timestamp_ticks` is a strict order isomorphism from
/// lexicographical `(secs, nanos)` with `0 <= nanos < 2_000_000_000` to `int`,
/// preserving both sub-second and leap-second ordering against whole-second
/// bounds.
pub proof fn lemma_timestamp_ticks_order_iso(s1: int, n1: int, s2: int, n2: int)
    requires
        0 <= n1 < (MAX_SUBSEC_NANOS_EXCLUSIVE as int),
        0 <= n2 < (MAX_SUBSEC_NANOS_EXCLUSIVE as int),
    ensures
        spec_timestamp_ticks(s1, n1) < spec_timestamp_ticks(s2, n2) <==> (s1 < s2 || (s1 == s2 && n1
            < n2)),
        spec_timestamp_ticks(s1, n1) == spec_timestamp_ticks(s2, n2) <==> (s1 == s2 && n1 == n2),
{
    assert(spec_timestamp_ticks(s1, n1) < spec_timestamp_ticks(s2, n2) <==> (s1 < s2 || (s1 == s2
        && n1 < n2))) by (nonlinear_arith)
        requires
            0 <= n1 < 2_000_000_000,
            0 <= n2 < 2_000_000_000,
            spec_timestamp_ticks(s1, n1) == s1 * 2_000_000_000 + n1,
            spec_timestamp_ticks(s2, n2) == s2 * 2_000_000_000 + n2,
    ;
}

/// Error returned when a timestamp's nanosecond field is `>= 2_000_000_000`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InvalidNanosError {
    /// Out-of-range nanosecond value (`>= 2_000_000_000`).
    pub nanos: u32,
}

impl Model for InvalidNanosError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for InvalidNanosError {

}

impl VerifiedClone for InvalidNanosError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for InvalidNanosError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.nanos == other.nanos
    }
}

/// Combined rejection error for [`DateTimeTicksBound::check_timestamp`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DateTimeCheckError {
    /// Timestamp nanoseconds were `>= 2_000_000_000`.
    InvalidNanos {
        /// Out-of-range nanosecond value.
        nanos: u32,
    },
    /// Valid timestamp ticks fell outside `[lo, hi]`.
    OutOfRange(RangeBoundError<i128>),
}

impl Model for DateTimeCheckError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for DateTimeCheckError {

}

impl VerifiedClone for DateTimeCheckError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DateTimeCheckError {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::InvalidNanos { nanos: n1 }, Self::InvalidNanos { nanos: n2 }) => *n1 == *n2,
            (Self::OutOfRange(e1), Self::OutOfRange(e2)) => e1.verified_eq(e2),
            (Self::InvalidNanos { .. }, Self::OutOfRange(_))
            | (Self::OutOfRange(_), Self::InvalidNanos { .. }) => false,
        }
    }
}

/// Convert a whole-second Unix timestamp `secs` into `2_000_000_000` ticks/sec.
///
/// Overflow-free for all `i64`: `|secs * 2_000_000_000| < 2^95 << i128::MAX`.
#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    reason = "Verus verifies lossless i64 -> i128 widening and overflow-free multiplication"
)]
#[inline]
#[must_use]
pub const fn whole_second_ticks(secs: i64) -> (ticks: i128)
    ensures
        ticks as int == spec_timestamp_ticks(secs as int, 0),
{
    (secs as i128) * TICKS_PER_SECOND
}

/// Convert `(secs, nanos)` into `2_000_000_000` ticks/sec, rejecting
/// `nanos >= 2_000_000_000`.
///
/// # Errors
///
/// Returns [`InvalidNanosError`] when `nanos >= 2_000_000_000`.
#[expect(
    clippy::as_conversions,
    clippy::arithmetic_side_effects,
    reason = "Verus verifies lossless widening and overflow-free i128 tick arithmetic"
)]
#[inline]
pub const fn timestamp_to_ticks(secs: i64, nanos: u32) -> (res: Result<i128, InvalidNanosError>)
    ensures
        res.is_ok() <==> nanos < MAX_SUBSEC_NANOS_EXCLUSIVE,
        match res {
            Ok(ticks) => ticks as int == spec_timestamp_ticks(secs as int, nanos as int),
            Err(InvalidNanosError { nanos: n }) => n == nanos && nanos
                >= MAX_SUBSEC_NANOS_EXCLUSIVE,
        },
{
    if nanos >= MAX_SUBSEC_NANOS_EXCLUSIVE {
        Err(InvalidNanosError { nanos })
    } else {
        Ok((secs as i128) * TICKS_PER_SECOND + (nanos as i128))
    }
}

/// Pure verified timestamp ticks range engine (`ARC-L1-06`, `VS-PRIM-05`).
///
/// Enforces `lo <= hi` over `i128` ticks at `2_000_000_000` ticks/sec.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct DateTimeTicksBound {
    lo: i128,
    hi: i128,
}

impl Model for DateTimeTicksBound {
    type M = (int, int);

    closed spec fn model(&self) -> (int, int) {
        (self.lo as int, self.hi as int)
    }
}

impl StableModel for DateTimeTicksBound {

}

impl VerifiedClone for DateTimeTicksBound {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DateTimeTicksBound {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.lo == other.lo && self.hi == other.hi
    }
}

impl DateTimeTicksBound {
    /// Inclusive lower bound in ticks.
    pub closed spec fn spec_lo(self) -> int {
        self.lo as int
    }

    /// Inclusive upper bound in ticks.
    pub closed spec fn spec_hi(self) -> int {
        self.hi as int
    }

    /// Range membership predicate `spec_lo() <= ticks <= spec_hi()`.
    pub open spec fn spec_contains(self, ticks: int) -> bool {
        self.spec_lo() <= ticks && ticks <= self.spec_hi()
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.lo <= self.hi
    }

    /// Construct a closed tick range `[lo, hi]`.
    ///
    /// # Errors
    ///
    /// Returns [`BoundOrderError`] when `lo > hi`.
    #[inline]
    pub const fn try_new(lo: i128, hi: i128) -> (res: Result<Self, BoundOrderError>)
        ensures
            res.is_ok() <==> lo <= hi,
            match res {
                Ok(b) => b.spec_lo() == lo as int && b.spec_hi() == hi as int,
                Err(_) => lo > hi,
            },
    {
        if lo <= hi {
            Ok(Self { lo, hi })
        } else {
            Err(BoundOrderError)
        }
    }

    /// Construct a closed tick range from whole-second Unix bounds `[lo_secs, hi_secs]`.
    ///
    /// # Errors
    ///
    /// Returns [`BoundOrderError`] when `lo_secs > hi_secs`.
    #[inline]
    pub const fn try_from_whole_seconds(lo_secs: i64, hi_secs: i64) -> (res: Result<
        Self,
        BoundOrderError,
    >)
        ensures
            res.is_ok() <==> lo_secs <= hi_secs,
            match res {
                Ok(b) => b.spec_lo() == spec_timestamp_ticks(lo_secs as int, 0) && b.spec_hi()
                    == spec_timestamp_ticks(hi_secs as int, 0),
                Err(_) => lo_secs > hi_secs,
            },
    {
        Self::try_new(whole_second_ticks(lo_secs), whole_second_ticks(hi_secs))
    }

    /// Construct an infallible lower-bounded tick range `[lo, i128::MAX]`.
    #[inline]
    #[must_use]
    pub const fn at_least(lo: i128) -> (out: Self)
        ensures
            out.spec_lo() == lo as int,
            out.spec_hi() == i128::MAX as int,
    {
        Self { lo, hi: i128::MAX }
    }

    /// Construct an infallible upper-bounded tick range `[i128::MIN, hi]`.
    #[inline]
    #[must_use]
    pub const fn at_most(hi: i128) -> (out: Self)
        ensures
            out.spec_lo() == i128::MIN as int,
            out.spec_hi() == hi as int,
    {
        Self { lo: i128::MIN, hi }
    }

    /// Construct an infallible lower-bounded range starting at `lo_secs.000_000_000`.
    #[inline]
    #[must_use]
    pub const fn at_least_secs(lo_secs: i64) -> (out: Self)
        ensures
            out.spec_lo() == spec_timestamp_ticks(lo_secs as int, 0),
            out.spec_hi() == i128::MAX as int,
    {
        Self::at_least(whole_second_ticks(lo_secs))
    }

    /// Construct an infallible upper-bounded range ending at `hi_secs.000_000_000`.
    #[inline]
    #[must_use]
    pub const fn at_most_secs(hi_secs: i64) -> (out: Self)
        ensures
            out.spec_lo() == i128::MIN as int,
            out.spec_hi() == spec_timestamp_ticks(hi_secs as int, 0),
    {
        Self::at_most(whole_second_ticks(hi_secs))
    }

    /// Inclusive lower bound in ticks.
    #[inline]
    #[must_use]
    pub const fn lo(self) -> (lo: i128)
        ensures
            lo as int == self.spec_lo(),
            lo as int <= self.spec_hi(),
    {
        proof {
            use_type_invariant(&self);
        }
        self.lo
    }

    /// Inclusive upper bound in ticks.
    #[inline]
    #[must_use]
    pub const fn hi(self) -> (hi: i128)
        ensures
            hi as int == self.spec_hi(),
            self.spec_lo() <= hi as int,
    {
        proof {
            use_type_invariant(&self);
        }
        self.hi
    }

    /// Return `true` iff `ticks` lies within `[self.lo(), self.hi()]`.
    #[inline]
    #[must_use]
    pub const fn contains(self, ticks: i128) -> (ok: bool)
        ensures
            ok <==> self.spec_contains(ticks as int),
    {
        ticks >= self.lo && ticks <= self.hi
    }

    /// Validate pre-computed `ticks` against `[self.lo(), self.hi()]`.
    ///
    /// # Errors
    ///
    /// Returns [`RangeBoundError::TooLow`] or [`RangeBoundError::TooHigh`].
    #[inline]
    pub const fn check(self, ticks: i128) -> (res: Result<(), RangeBoundError<i128>>)
        ensures
            res.is_ok() <==> self.spec_contains(ticks as int),
            match res {
                Ok(()) => true,
                Err(RangeBoundError::TooLow { actual, min }) => actual == ticks && min as int
                    == self.spec_lo() && ticks < min,
                Err(RangeBoundError::TooHigh { actual, max }) => actual == ticks && max as int
                    == self.spec_hi() && ticks > max,
            },
    {
        if ticks < self.lo {
            Err(RangeBoundError::TooLow { actual: ticks, min: self.lo })
        } else if ticks > self.hi {
            Err(RangeBoundError::TooHigh { actual: ticks, max: self.hi })
        } else {
            Ok(())
        }
    }

    /// Validate `(secs, nanos)` against `nanos < 2_000_000_000` and `[lo, hi]`.
    ///
    /// # Errors
    ///
    /// Returns [`DateTimeCheckError::InvalidNanos`] when `nanos >= 2_000_000_000`,
    /// or [`DateTimeCheckError::OutOfRange`] when the computed ticks fall
    /// outside `[lo, hi]`.
    #[inline]
    pub const fn check_timestamp(self, secs: i64, nanos: u32) -> (res: Result<
        (),
        DateTimeCheckError,
    >)
        ensures
            res.is_ok() <==> (nanos < MAX_SUBSEC_NANOS_EXCLUSIVE && self.spec_contains(
                spec_timestamp_ticks(secs as int, nanos as int),
            )),
            match res {
                Ok(()) => true,
                Err(DateTimeCheckError::InvalidNanos { nanos: n }) => n == nanos && nanos
                    >= MAX_SUBSEC_NANOS_EXCLUSIVE,
                Err(DateTimeCheckError::OutOfRange(RangeBoundError::TooLow { actual, min })) => {
                    nanos < MAX_SUBSEC_NANOS_EXCLUSIVE && actual as int == spec_timestamp_ticks(
                        secs as int,
                        nanos as int,
                    ) && min as int == self.spec_lo() && actual < min
                },
                Err(DateTimeCheckError::OutOfRange(RangeBoundError::TooHigh { actual, max })) => {
                    nanos < MAX_SUBSEC_NANOS_EXCLUSIVE && actual as int == spec_timestamp_ticks(
                        secs as int,
                        nanos as int,
                    ) && max as int == self.spec_hi() && actual > max
                },
            },
    {
        match timestamp_to_ticks(secs, nanos) {
            Err(InvalidNanosError { nanos: bad }) => Err(
                DateTimeCheckError::InvalidNanos { nanos: bad },
            ),
            Ok(ticks) => match self.check(ticks) {
                Ok(()) => Ok(()),
                Err(err) => Err(DateTimeCheckError::OutOfRange(err)),
            },
        }
    }
}

// ─── Engine 6: DecimalRangeBound ─────────────────────────────────────────────
/// Largest exponent `e` for which `10^e` fits in signed `i128` (`10^38 <= i128::MAX`).
pub const MAX_I128_POW10_EXP: u32 = 38;

/// Mathematical power of 10 (`10^n`).
pub open spec fn spec_pow10(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * spec_pow10((n - 1) as nat)
    }
}

/// Proves `spec_pow10(n) >= 1` for all `n`.
pub proof fn lemma_pow10_pos(n: nat)
    ensures
        spec_pow10(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_pow10_pos((n - 1) as nat);
    }
}

/// Proves `spec_pow10(a + b) == spec_pow10(a) * spec_pow10(b)`.
pub proof fn lemma_pow10_add(a: nat, b: nat)
    ensures
        spec_pow10(a + b) == spec_pow10(a) * spec_pow10(b),
    decreases a,
{
    if a == 0 {
    } else {
        lemma_pow10_add((a - 1) as nat, b);
        let p_prev = spec_pow10((a - 1) as nat);
        let p_b = spec_pow10(b);
        assert(10 * (p_prev * p_b) == (10 * p_prev) * p_b) by (nonlinear_arith);
    }
}

/// Proves monotonicity of `spec_pow10`.
pub proof fn lemma_pow10_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        spec_pow10(a) <= spec_pow10(b),
    decreases b - a,
{
    if a < b {
        lemma_pow10_mono(a, (b - 1) as nat);
        lemma_pow10_pos((b - 1) as nat);
    }
}

/// Proves exact `10^38` and `10^39` bounds relative to `i128::MIN` and `i128::MAX`.
proof fn lemma_pow10_i128_thresholds()
    ensures
        spec_pow10(38) == 100_000_000_000_000_000_000_000_000_000_000_000_000,
        spec_pow10(38) <= i128::MAX as int,
        spec_pow10(39) > -(i128::MIN as int),
{
    assert(spec_pow10(6) == 1_000_000) by (compute_only);
    lemma_pow10_add(6, 6);
    assert(spec_pow10(12) == 1_000_000_000_000) by (nonlinear_arith)
        requires
            spec_pow10(12) == spec_pow10(6) * spec_pow10(6),
            spec_pow10(6) == 1_000_000,
    ;
    lemma_pow10_add(12, 12);
    assert(spec_pow10(24) == 1_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires
            spec_pow10(24) == spec_pow10(12) * spec_pow10(12),
            spec_pow10(12) == 1_000_000_000_000,
    ;
    lemma_pow10_add(24, 12);
    assert(spec_pow10(36) == 1_000_000_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires
            spec_pow10(36) == spec_pow10(24) * spec_pow10(12),
            spec_pow10(24) == 1_000_000_000_000_000_000_000_000,
            spec_pow10(12) == 1_000_000_000_000,
    ;
    assert(spec_pow10(2) == 100) by (compute_only);
    lemma_pow10_add(36, 2);
    assert(spec_pow10(38) == 100_000_000_000_000_000_000_000_000_000_000_000_000)
        by (nonlinear_arith)
        requires
            spec_pow10(38) == spec_pow10(36) * spec_pow10(2),
            spec_pow10(36) == 1_000_000_000_000_000_000_000_000_000_000_000_000,
            spec_pow10(2) == 100,
    ;
    assert(spec_pow10(39) == 10 * spec_pow10(38));
}

/// Exact cross-scale strict rational ordering:
/// `a.0 / 10^a.1 < b.0 / 10^b.1` iff `a.0 * 10^b.1 < b.0 * 10^a.1`.
pub open spec fn spec_decimal_lt(a: (int, nat), b: (int, nat)) -> bool {
    a.0 * spec_pow10(b.1) < b.0 * spec_pow10(a.1)
}

/// Exact cross-scale rational equality:
/// `a.0 / 10^a.1 == b.0 / 10^b.1` iff `a.0 * 10^b.1 == b.0 * 10^a.1`.
pub open spec fn spec_decimal_eq(a: (int, nat), b: (int, nat)) -> bool {
    a.0 * spec_pow10(b.1) == b.0 * spec_pow10(a.1)
}

/// Proves transitivity of exact cross-scale decimal ordering.
pub proof fn lemma_decimal_lt_transitive(a: (int, nat), b: (int, nat), c: (int, nat))
    requires
        spec_decimal_lt(a, b),
        spec_decimal_lt(b, c),
    ensures
        spec_decimal_lt(a, c),
{
    lemma_pow10_pos(a.1);
    lemma_pow10_pos(b.1);
    lemma_pow10_pos(c.1);
    let pa = spec_pow10(a.1);
    let pb = spec_pow10(b.1);
    let pc = spec_pow10(c.1);
    assert(a.0 * pc < c.0 * pa) by (nonlinear_arith)
        requires
            pa >= 1,
            pb >= 1,
            pc >= 1,
            a.0 * pb < b.0 * pa,
            b.0 * pc < c.0 * pb,
    ;
}

/// Connects scaled comparison `(m1 * 10^(s2 - s1))` vs `m2` (when `s1 <= s2`)
/// back to cross-multiplied `spec_decimal_lt` / `spec_decimal_eq`.
proof fn lemma_scale_up_equiv(m1: int, s1: nat, m2: int, s2: nat)
    requires
        s1 <= s2,
    ensures
        (m1 * spec_pow10((s2 - s1) as nat) < m2) <==> spec_decimal_lt((m1, s1), (m2, s2)),
        (m1 * spec_pow10((s2 - s1) as nat) == m2) <==> spec_decimal_eq((m1, s1), (m2, s2)),
        (m1 * spec_pow10((s2 - s1) as nat) > m2) <==> spec_decimal_lt((m2, s2), (m1, s1)),
{
    let d = (s2 - s1) as nat;
    lemma_pow10_pos(s1);
    lemma_pow10_add(d, s1);
    let pd = spec_pow10(d);
    let ps1 = spec_pow10(s1);
    let ps2 = spec_pow10(s2);
    assert(((m1 * pd < m2) <==> (m1 * ps2 < m2 * ps1)) && ((m1 * pd == m2) <==> (m1 * ps2 == m2
        * ps1)) && ((m1 * pd > m2) <==> (m2 * ps1 < m1 * ps2))) by (nonlinear_arith)
        requires
            ps1 >= 1,
            ps2 == pd * ps1,
    ;
}

/// Compute `10^exp` in `i128` for `exp <= 38`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus proves exp <= 38 implies 10^i <= 10^38 <= i128::MAX on every iteration"
)]
const fn pow10_i128(exp: u32) -> (out: i128)
    requires
        exp <= MAX_I128_POW10_EXP,
    ensures
        out as int == spec_pow10(exp as nat),
        out >= 1,
{
    let mut acc: i128 = 1;
    let mut i: u32 = 0;
    while i < exp
        invariant
            i <= exp <= MAX_I128_POW10_EXP,
            acc as int == spec_pow10(i as nat),
            acc >= 1,
        decreases exp - i,
    {
        proof {
            lemma_pow10_i128_thresholds();
            lemma_pow10_mono((i + 1) as nat, 38);
            assert(spec_pow10((i + 1) as nat) == 10 * spec_pow10(i as nat));
        }
        acc *= 10;
        i += 1;
    }
    acc
}

/// Exact overflow-checked multiplication `lhs * rhs` for positive `rhs > 0`.
#[expect(
    clippy::as_conversions,
    clippy::cast_sign_loss,
    clippy::arithmetic_side_effects,
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "Verus proves rhs > 0 and checks exact unsigned magnitude bounds before multiplying"
)]
const fn checked_mul_pos_i128(lhs: i128, rhs: i128) -> (out: Option<i128>)
    requires
        rhs > 0,
    ensures
        match out {
            Some(prod) => prod as int == (lhs as int) * (rhs as int),
            None => (lhs as int) * (rhs as int) > i128::MAX as int || (lhs as int) * (rhs as int)
                < i128::MIN as int,
        },
{
    let rhs_u: u128 = rhs as u128;
    let overflows = if lhs >= 0 {
        let lhs_u: u128 = lhs as u128;
        lhs_u > (i128::MAX as u128) / rhs_u
    } else {
        let mag: u128 = if lhs == i128::MIN {
            (i128::MAX as u128) + 1
        } else {
            (-lhs) as u128
        };
        let min_mag: u128 = (i128::MAX as u128) + 1;
        mag > min_mag / rhs_u
    };
    proof {
        if lhs >= 0 {
            let lhs_u = lhs as u128;
            let q = (i128::MAX as u128) / rhs_u;
            let r = (i128::MAX as u128) % rhs_u;
            assert((q as int) * (rhs_u as int) + (r as int) == i128::MAX as int && 0 <= r < rhs_u)
                by (nonlinear_arith)
                requires
                    rhs_u > 0,
                    q == (i128::MAX as u128) / rhs_u,
                    r == (i128::MAX as u128) % rhs_u,
            ;
            if overflows {
                assert((lhs as int) * (rhs as int) > i128::MAX as int) by (nonlinear_arith)
                    requires
                        lhs >= 0,
                        rhs > 0,
                        lhs_u as int == lhs as int,
                        rhs_u as int == rhs as int,
                        lhs_u > q,
                        (q as int) * (rhs_u as int) + (r as int) == i128::MAX as int,
                        0 <= r < rhs_u,
                ;
            } else {
                assert(0 <= (lhs as int) * (rhs as int) && (lhs as int) * (rhs as int)
                    <= i128::MAX as int) by (nonlinear_arith)
                    requires
                        lhs >= 0,
                        rhs > 0,
                        lhs_u as int == lhs as int,
                        rhs_u as int == rhs as int,
                        lhs_u <= q,
                        (q as int) * (rhs_u as int) + (r as int) == i128::MAX as int,
                        0 <= r < rhs_u,
                ;
            }
        } else {
            let mag = (-lhs) as nat;
            let min_mag: u128 = ((i128::MAX as u128) + 1) as u128;
            let q = min_mag / rhs_u;
            let r = min_mag % rhs_u;
            assert((q as int) * (rhs_u as int) + (r as int) == min_mag as int && 0 <= r < rhs_u)
                by (nonlinear_arith)
                requires
                    rhs_u > 0,
                    q == min_mag / rhs_u,
                    r == min_mag % rhs_u,
            ;
            if overflows {
                assert((lhs as int) * (rhs as int) < i128::MIN as int) by (nonlinear_arith)
                    requires
                        lhs < 0,
                        rhs > 0,
                        mag as int == -(lhs as int),
                        rhs_u as int == rhs as int,
                        min_mag as int == -(i128::MIN as int),
                        mag > q,
                        (q as int) * (rhs_u as int) + (r as int) == min_mag as int,
                        0 <= r < rhs_u,
                ;
            } else {
                assert(i128::MIN as int <= (lhs as int) * (rhs as int) && (lhs as int) * (
                rhs as int) < 0) by (nonlinear_arith)
                    requires
                        lhs < 0,
                        rhs > 0,
                        mag as int == -(lhs as int),
                        rhs_u as int == rhs as int,
                        min_mag as int == -(i128::MIN as int),
                        mag <= q,
                        (q as int) * (rhs_u as int) + (r as int) == min_mag as int,
                        0 <= r < rhs_u,
                ;
            }
        }
    }
    if overflows {
        None
    } else {
        Some(lhs * rhs)
    }
}

/// Exact decimal digit count of a non-negative integer (`0` has `1` digit).
pub open spec fn spec_abs_digits(mag: nat) -> nat
    decreases mag,
{
    if mag < 10 {
        1
    } else {
        1 + spec_abs_digits(mag / 10)
    }
}

/// Exact decimal digit count of a signed mantissa (`0` has `1` digit).
pub open spec fn spec_mantissa_digits(mantissa: int) -> nat {
    if mantissa >= 0 {
        spec_abs_digits(mantissa as nat)
    } else {
        spec_abs_digits((-mantissa) as nat)
    }
}

proof fn lemma_abs_digits_monotone(a: nat, b: nat)
    requires
        a <= b,
    ensures
        spec_abs_digits(a) <= spec_abs_digits(b),
    decreases b,
{
    if a < 10 {
        if b >= 10 {
            lemma_abs_digits_monotone(0, b / 10);
        }
    } else {
        lemma_abs_digits_monotone(a / 10, b / 10);
    }
}

proof fn lemma_abs_digits_le_pow10(mag: nat, k: nat)
    requires
        k >= 1,
        mag < spec_pow10(k) as nat,
    ensures
        spec_abs_digits(mag) <= k,
    decreases k,
{
    if k == 1 {
        assert(spec_pow10(1) == 10) by (compute_only);
    } else if mag >= 10 {
        lemma_pow10_pos((k - 1) as nat);
        assert(spec_pow10(k) == 10 * spec_pow10((k - 1) as nat));
        lemma_abs_digits_le_pow10(mag / 10, (k - 1) as nat);
    }
}

proof fn lemma_i128_abs_digits_bound(mag: u128)
    requires
        mag <= (i128::MAX as u128) + 1,
    ensures
        1 <= spec_abs_digits(mag as nat) <= 39,
{
    lemma_pow10_i128_thresholds();
    lemma_abs_digits_le_pow10(mag as nat, 39);
}

/// Compute the decimal digit count (`1..=39`) of a signed `i128` mantissa.
#[expect(
    clippy::as_conversions,
    clippy::cast_sign_loss,
    clippy::arithmetic_side_effects,
    reason = "Verus verifies sign handling, lossless widening to u128, and digit count <= 39 < u8::MAX"
)]
#[inline]
#[must_use]
pub const fn mantissa_digits(mantissa: i128) -> (digits: u8)
    ensures
        digits as nat == spec_mantissa_digits(mantissa as int),
        1 <= digits <= 39,
{
    let mag: u128 = if mantissa >= 0 {
        mantissa as u128
    } else if mantissa == i128::MIN {
        (i128::MAX as u128) + 1
    } else {
        (-mantissa) as u128
    };
    proof {
        lemma_i128_abs_digits_bound(mag);
    }
    let mut cur = mag;
    let mut digits: u8 = 1;
    while cur >= 10
        invariant
            cur <= mag,
            1 <= digits <= 39,
            (digits as nat) - 1 + spec_abs_digits(cur as nat) == spec_abs_digits(mag as nat),
            spec_abs_digits(mag as nat) <= 39,
        decreases cur,
    {
        proof {
            assert(spec_abs_digits((cur / 10) as nat) >= 1);
        }
        cur /= 10;
        digits += 1;
    }
    digits
}

/// Exact scaled-integer decimal value `mantissa * 10^(-scale)` (`ARC-L1-06`).
///
/// Retains the original `scale` explicitly so scale and precision checks remain
/// observable alongside overflow-free cross-scale rational ordering via
/// [`Self::cmp_value`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ScaledDecimal {
    /// Signed unscaled mantissa.
    pub mantissa: i128,
    /// Base-10 fractional scale (`value = mantissa * 10^(-scale)`).
    pub scale: u32,
}

impl Model for ScaledDecimal {
    type M = (int, nat);

    open spec fn model(&self) -> (int, nat) {
        (self.mantissa as int, self.scale as nat)
    }
}

impl StableModel for ScaledDecimal {

}

impl VerifiedClone for ScaledDecimal {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for ScaledDecimal {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.mantissa == other.mantissa && self.scale == other.scale
    }
}

/// Compare two scaled decimals with `lhs.scale <= rhs.scale`, both non-zero and
/// sharing the same sign, without overflow.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus proves lhs.scale <= rhs.scale and verifies overflow-free comparison branches"
)]
const fn cmp_same_sign_lhs_smaller_scale(lhs: ScaledDecimal, rhs: ScaledDecimal) -> (ord: Ordering)
    requires
        lhs.scale <= rhs.scale,
        (lhs.mantissa > 0 && rhs.mantissa > 0) || (lhs.mantissa < 0 && rhs.mantissa < 0),
    ensures
        (ord == Ordering::Less) <==> spec_decimal_lt(lhs.model(), rhs.model()),
        (ord == Ordering::Equal) <==> spec_decimal_eq(lhs.model(), rhs.model()),
        (ord == Ordering::Greater) <==> spec_decimal_lt(rhs.model(), lhs.model()),
{
    let diff = rhs.scale - lhs.scale;
    proof {
        lemma_scale_up_equiv(
            lhs.mantissa as int,
            lhs.scale as nat,
            rhs.mantissa as int,
            rhs.scale as nat,
        );
    }
    if diff > MAX_I128_POW10_EXP {
        proof {
            lemma_pow10_i128_thresholds();
            lemma_pow10_mono(39, diff as nat);
            let pd = spec_pow10(diff as nat);
            if lhs.mantissa > 0 {
                assert((lhs.mantissa as int) * pd > rhs.mantissa as int) by (nonlinear_arith)
                    requires
                        lhs.mantissa >= 1,
                        pd > -(i128::MIN as int),
                        rhs.mantissa <= i128::MAX,
                ;
            } else {
                assert((lhs.mantissa as int) * pd < rhs.mantissa as int) by (nonlinear_arith)
                    requires
                        lhs.mantissa <= -1,
                        pd > -(i128::MIN as int),
                        rhs.mantissa >= i128::MIN,
                ;
            }
        }
        if lhs.mantissa > 0 {
            Ordering::Greater
        } else {
            Ordering::Less
        }
    } else {
        let p10 = pow10_i128(diff);
        if let Some(scaled) = checked_mul_pos_i128(lhs.mantissa, p10) {
            if scaled < rhs.mantissa {
                Ordering::Less
            } else if scaled > rhs.mantissa {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        } else {
            proof {
                if lhs.mantissa > 0 {
                    assert((lhs.mantissa as int) * (p10 as int) > i128::MAX as int)
                        by (nonlinear_arith)
                        requires
                            lhs.mantissa > 0,
                            p10 > 0,
                            (lhs.mantissa as int) * (p10 as int) > i128::MAX as int || (
                            lhs.mantissa as int) * (p10 as int) < i128::MIN as int,
                    ;
                } else {
                    assert((lhs.mantissa as int) * (p10 as int) < i128::MIN as int)
                        by (nonlinear_arith)
                        requires
                            lhs.mantissa < 0,
                            p10 > 0,
                            (lhs.mantissa as int) * (p10 as int) > i128::MAX as int || (
                            lhs.mantissa as int) * (p10 as int) < i128::MIN as int,
                    ;
                }
            }
            if lhs.mantissa > 0 {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        }
    }
}

/// Flip an [`Ordering`] (`Less <-> Greater`, `Equal -> Equal`).
#[inline]
const fn reverse_ordering(ord: Ordering) -> (rev: Ordering)
    ensures
        (rev == Ordering::Less) <==> (ord == Ordering::Greater),
        (rev == Ordering::Equal) <==> (ord == Ordering::Equal),
        (rev == Ordering::Greater) <==> (ord == Ordering::Less),
{
    match ord {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

impl ScaledDecimal {
    /// Construct a [`ScaledDecimal`] from `(mantissa, scale)`.
    #[inline]
    #[must_use]
    pub const fn new(mantissa: i128, scale: u32) -> (out: Self)
        ensures
            out.mantissa == mantissa,
            out.scale == scale,
    {
        Self { mantissa, scale }
    }

    /// Return `true` iff this decimal is strictly positive (`> 0`).
    #[inline]
    #[must_use]
    pub const fn is_positive(self) -> (ok: bool)
        ensures
            ok <==> spec_decimal_lt((0, 0), self.model()),
    {
        proof {
            lemma_pow10_pos(self.scale as nat);
            assert(spec_pow10(0) == 1) by (compute_only);
        }
        self.mantissa > 0
    }

    /// Return the decimal digit count (`1..=39`) of `self.mantissa`.
    #[inline]
    #[must_use]
    pub const fn precision_digits(self) -> (digits: u8)
        ensures
            digits as nat == spec_mantissa_digits(self.mantissa as int),
            1 <= digits <= 39,
    {
        mantissa_digits(self.mantissa)
    }

    /// Overflow-free exact rational comparison between `self` and `other`
    /// across arbitrary `i128` mantissas and arbitrary `u32` scales.
    #[inline]
    #[must_use]
    pub const fn cmp_value(self, other: Self) -> (ord: Ordering)
        ensures
            (ord == Ordering::Less) <==> spec_decimal_lt(self.model(), other.model()),
            (ord == Ordering::Equal) <==> spec_decimal_eq(self.model(), other.model()),
            (ord == Ordering::Greater) <==> spec_decimal_lt(other.model(), self.model()),
    {
        proof {
            lemma_pow10_pos(self.scale as nat);
            lemma_pow10_pos(other.scale as nat);
        }
        if self.mantissa == 0 && other.mantissa == 0 {
            proof {
                let pa = spec_pow10(self.scale as nat);
                let pb = spec_pow10(other.scale as nat);
                assert(0 * pb == 0 && 0 * pa == 0) by (nonlinear_arith);
            }
            Ordering::Equal
        } else if self.mantissa <= 0 && other.mantissa >= 0 {
            proof {
                let pa = spec_pow10(self.scale as nat);
                let pb = spec_pow10(other.scale as nat);
                assert((self.mantissa as int) * pb < (other.mantissa as int) * pa)
                    by (nonlinear_arith)
                    requires
                        pa >= 1,
                        pb >= 1,
                        self.mantissa <= 0,
                        other.mantissa >= 0,
                        !(self.mantissa == 0 && other.mantissa == 0),
                ;
            }
            Ordering::Less
        } else if self.mantissa >= 0 && other.mantissa <= 0 {
            proof {
                let pa = spec_pow10(self.scale as nat);
                let pb = spec_pow10(other.scale as nat);
                assert((other.mantissa as int) * pa < (self.mantissa as int) * pb)
                    by (nonlinear_arith)
                    requires
                        pa >= 1,
                        pb >= 1,
                        self.mantissa >= 0,
                        other.mantissa <= 0,
                        !(self.mantissa == 0 && other.mantissa == 0),
                ;
            }
            Ordering::Greater
        } else if self.scale <= other.scale {
            cmp_same_sign_lhs_smaller_scale(self, other)
        } else {
            reverse_ordering(cmp_same_sign_lhs_smaller_scale(other, self))
        }
    }
}

/// Structured rejection for decimal scale or precision limits (`VS-PRIM-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DecimalLimitError {
    /// Fractional scale exceeded `max_scale`.
    ScaleExceeded {
        /// Observed fractional scale.
        scale: u32,
        /// Maximum permitted scale.
        max_scale: u32,
    },
    /// Mantissa digit count exceeded `max_precision`.
    PrecisionExceeded {
        /// Observed decimal digit count.
        digits: u8,
        /// Maximum permitted precision digits.
        max_precision: u8,
    },
}

impl Model for DecimalLimitError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for DecimalLimitError {

}

impl VerifiedClone for DecimalLimitError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DecimalLimitError {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (
                Self::ScaleExceeded { scale: a1, max_scale: m1 },
                Self::ScaleExceeded { scale: a2, max_scale: m2 },
            ) => *a1 == *a2 && *m1 == *m2,
            (
                Self::PrecisionExceeded { digits: a1, max_precision: m1 },
                Self::PrecisionExceeded { digits: a2, max_precision: m2 },
            ) => *a1 == *a2 && *m1 == *m2,
            (Self::ScaleExceeded { .. }, Self::PrecisionExceeded { .. })
            | (Self::PrecisionExceeded { .. }, Self::ScaleExceeded { .. }) => false,
        }
    }
}

/// Check that `value.scale <= max_scale`.
///
/// # Errors
///
/// Returns [`DecimalLimitError::ScaleExceeded`] when `value.scale > max_scale`.
#[inline]
pub const fn check_decimal_scale(value: ScaledDecimal, max_scale: u32) -> (res: Result<
    (),
    DecimalLimitError,
>)
    ensures
        res.is_ok() <==> value.scale <= max_scale,
        match res {
            Ok(()) => true,
            Err(DecimalLimitError::ScaleExceeded { scale, max_scale: m }) => scale == value.scale
                && m == max_scale && scale > m,
            Err(DecimalLimitError::PrecisionExceeded { digits: _, max_precision: _ }) => false,
        },
{
    if value.scale > max_scale {
        Err(DecimalLimitError::ScaleExceeded { scale: value.scale, max_scale })
    } else {
        Ok(())
    }
}

/// Check that `value.precision_digits() <= max_precision`.
///
/// # Errors
///
/// Returns [`DecimalLimitError::PrecisionExceeded`] when the mantissa digit
/// count exceeds `max_precision`.
#[inline]
pub const fn check_decimal_precision(value: ScaledDecimal, max_precision: u8) -> (res: Result<
    (),
    DecimalLimitError,
>)
    ensures
        res.is_ok() <==> spec_mantissa_digits(value.mantissa as int) <= max_precision as nat,
        match res {
            Ok(()) => true,
            Err(DecimalLimitError::PrecisionExceeded { digits, max_precision: m }) => digits as nat
                == spec_mantissa_digits(value.mantissa as int) && m == max_precision && digits > m,
            Err(DecimalLimitError::ScaleExceeded { scale: _, max_scale: _ }) => false,
        },
{
    let digits = value.precision_digits();
    if digits > max_precision {
        Err(DecimalLimitError::PrecisionExceeded { digits, max_precision })
    } else {
        Ok(())
    }
}

/// Pure verified closed decimal range bound engine (`ARC-L1-06`, `VS-PRIM-02`).
///
/// Enforces `lo <= hi` under exact cross-scale rational order
/// (`!spec_decimal_lt(hi, lo)`), supporting both same-scale bounds
/// (`DecimalInRange<LO, HI, SCALE>`) and arbitrary cross-scale bounds without
/// overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct DecimalRangeBound {
    lo: ScaledDecimal,
    hi: ScaledDecimal,
}

impl Model for DecimalRangeBound {
    type M = ((int, nat), (int, nat));

    closed spec fn model(&self) -> ((int, nat), (int, nat)) {
        (self.lo.model(), self.hi.model())
    }
}

impl StableModel for DecimalRangeBound {

}

impl VerifiedClone for DecimalRangeBound {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DecimalRangeBound {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.lo.verified_eq(&other.lo) && self.hi.verified_eq(&other.hi)
    }
}

impl DecimalRangeBound {
    /// Inclusive lower bound model `(mantissa, scale)`.
    pub closed spec fn spec_lo(self) -> (int, nat) {
        self.lo.model()
    }

    /// Inclusive upper bound model `(mantissa, scale)`.
    pub closed spec fn spec_hi(self) -> (int, nat) {
        self.hi.model()
    }

    /// Cross-scale rational membership predicate `lo <= value <= hi`.
    pub open spec fn spec_contains(self, value: (int, nat)) -> bool {
        !spec_decimal_lt(value, self.spec_lo()) && !spec_decimal_lt(self.spec_hi(), value)
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        !spec_decimal_lt(self.hi.model(), self.lo.model())
    }

    /// Construct a closed cross-scale decimal range `[lo, hi]`.
    ///
    /// # Errors
    ///
    /// Returns [`BoundOrderError`] when `lo > hi` under exact rational order.
    #[inline]
    pub const fn try_new(lo: ScaledDecimal, hi: ScaledDecimal) -> (res: Result<
        Self,
        BoundOrderError,
    >)
        ensures
            res.is_ok() <==> !spec_decimal_lt(hi.model(), lo.model()),
            match res {
                Ok(b) => b.spec_lo() == lo.model() && b.spec_hi() == hi.model(),
                Err(_) => spec_decimal_lt(hi.model(), lo.model()),
            },
    {
        match lo.cmp_value(hi) {
            Ordering::Greater => Err(BoundOrderError),
            Ordering::Less | Ordering::Equal => Ok(Self { lo, hi }),
        }
    }

    /// Construct a closed same-scale decimal range `[lo_mantissa * 10^-scale, hi_mantissa * 10^-scale]`.
    ///
    /// # Errors
    ///
    /// Returns [`BoundOrderError`] when `lo_mantissa > hi_mantissa`.
    #[inline]
    pub const fn try_new_same_scale(lo_mantissa: i128, hi_mantissa: i128, scale: u32) -> (res:
        Result<Self, BoundOrderError>)
        ensures
            res.is_ok() <==> lo_mantissa <= hi_mantissa,
            match res {
                Ok(b) => b.spec_lo() == (lo_mantissa as int, scale as nat) && b.spec_hi() == (
                    hi_mantissa as int,
                    scale as nat,
                ),
                Err(_) => lo_mantissa > hi_mantissa,
            },
    {
        proof {
            lemma_pow10_pos(scale as nat);
            let ps = spec_pow10(scale as nat);
            assert(((hi_mantissa as int) * ps < (lo_mantissa as int) * ps) <==> (hi_mantissa
                < lo_mantissa)) by (nonlinear_arith)
                requires
                    ps >= 1,
            ;
        }
        Self::try_new(
            ScaledDecimal::new(lo_mantissa, scale),
            ScaledDecimal::new(hi_mantissa, scale),
        )
    }

    /// Inclusive lower bound.
    #[inline]
    #[must_use]
    pub const fn lo(self) -> (lo: ScaledDecimal)
        ensures
            lo.model() == self.spec_lo(),
            !spec_decimal_lt(self.spec_hi(), lo.model()),
    {
        proof {
            use_type_invariant(&self);
        }
        self.lo
    }

    /// Inclusive upper bound.
    #[inline]
    #[must_use]
    pub const fn hi(self) -> (hi: ScaledDecimal)
        ensures
            hi.model() == self.spec_hi(),
            !spec_decimal_lt(hi.model(), self.spec_lo()),
    {
        proof {
            use_type_invariant(&self);
        }
        self.hi
    }

    /// Return `true` iff `value` lies within `[self.lo(), self.hi()]` under
    /// exact cross-scale rational order.
    #[inline]
    #[must_use]
    pub const fn contains(self, value: ScaledDecimal) -> (ok: bool)
        ensures
            ok <==> self.spec_contains(value.model()),
    {
        !matches!(value.cmp_value(self.lo), Ordering::Less)
            && !matches!(value.cmp_value(self.hi), Ordering::Greater)
    }

    /// Validate `value` against `[self.lo(), self.hi()]` under exact
    /// cross-scale rational order.
    ///
    /// # Errors
    ///
    /// Returns [`RangeBoundError::TooLow`] when `value < self.lo()` or
    /// [`RangeBoundError::TooHigh`] when `value > self.hi()`.
    #[inline]
    pub const fn check(self, value: ScaledDecimal) -> (res: Result<
        (),
        RangeBoundError<ScaledDecimal>,
    >)
        ensures
            res.is_ok() <==> self.spec_contains(value.model()),
            match res {
                Ok(()) => true,
                Err(RangeBoundError::TooLow { actual, min }) => actual == value && min.model()
                    == self.spec_lo() && spec_decimal_lt(value.model(), min.model()),
                Err(RangeBoundError::TooHigh { actual, max }) => actual == value && max.model()
                    == self.spec_hi() && spec_decimal_lt(max.model(), value.model()),
            },
    {
        if matches!(value.cmp_value(self.lo), Ordering::Less) {
            Err(RangeBoundError::TooLow { actual: value, min: self.lo })
        } else if matches!(value.cmp_value(self.hi), Ordering::Greater) {
            Err(RangeBoundError::TooHigh { actual: value, max: self.hi })
        } else {
            Ok(())
        }
    }
}

} // verus!

impl Display for BoundOrderError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("lower bound must not exceed upper bound")
    }
}

impl Error for BoundOrderError {}

impl<T: Display> Display for RangeBoundError<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLow { actual, min } => {
                write!(f, "value {actual} is below minimum bound {min}")
            }
            Self::TooHigh { actual, max } => {
                write!(f, "value {actual} exceeds maximum bound {max}")
            }
        }
    }
}

impl<T: Display + fmt::Debug> Error for RangeBoundError<T> {}

impl Display for StreamBoundError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooShort { actual, min } => {
                write!(f, "expected at least {min} entries, observed {actual}")
            }
            Self::TooLong { actual, max } => {
                write!(f, "expected at most {max} entries, observed {actual}")
            }
            Self::WireCapExceeded { max_wire_entries } => {
                write!(
                    f,
                    "wire map entries exceeded streaming cap of {max_wire_entries} entries"
                )
            }
        }
    }
}

impl Error for StreamBoundError {}

impl Display for HttpUrlLenError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("HTTP(S) URL must not be empty"),
            Self::TooLong { actual } => write!(
                f,
                "HTTP(S) URL byte length {actual} exceeds maximum {}",
                HttpUrlLenGuard::MAX_LEN
            ),
        }
    }
}

impl Error for HttpUrlLenError {}

impl Display for InvalidNanosError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "timestamp nanoseconds {} must be less than {}",
            self.nanos, MAX_SUBSEC_NANOS_EXCLUSIVE
        )
    }
}

impl Error for InvalidNanosError {}

impl Display for DateTimeCheckError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidNanos { nanos } => write!(
                f,
                "timestamp nanoseconds {nanos} must be less than {MAX_SUBSEC_NANOS_EXCLUSIVE}"
            ),
            Self::OutOfRange(err) => Display::fmt(err, f),
        }
    }
}

impl Error for DateTimeCheckError {}

impl Display for ScaledDecimal {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}e-{}", self.mantissa, self.scale)
    }
}

impl Display for DecimalLimitError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::ScaleExceeded { scale, max_scale } => {
                write!(f, "decimal scale {scale} exceeds maximum {max_scale}")
            }
            Self::PrecisionExceeded {
                digits,
                max_precision,
            } => write!(
                f,
                "decimal precision {digits} exceeds maximum {max_precision}"
            ),
        }
    }
}

impl Error for DecimalLimitError {}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use core::cmp::Ordering;

    use super::{
        BoundOrderError, DateDaysBound, DateTimeCheckError, DateTimeTicksBound, DecimalLimitError,
        DecimalRangeBound, HttpUrlLenError, HttpUrlLenGuard, InvalidNanosError,
        MAX_SUBSEC_NANOS_EXCLUSIVE, MapStreamStep, RangeBoundError, ScaledDecimal, SeqStreamStep,
        StreamBoundError, StreamingMapBound, StreamingSeqBound, TICKS_PER_SECOND,
        check_decimal_precision, check_decimal_scale, mantissa_digits, max_map_wire_entries,
        timestamp_to_ticks, whole_second_ticks,
    };
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Check, Filter, VerifiedClone, VerifiedEq};

    #[test]
    fn shared_error_types_and_formatting() {
        let bo = BoundOrderError;
        assert_eq!(bo.verified_clone(), bo);
        assert!(bo.verified_eq(&bo));
        assert_eq!(format!("{bo}"), "lower bound must not exceed upper bound");

        let lo: RangeBoundError<i32> = RangeBoundError::TooLow { actual: 1, min: 5 };
        let hi: RangeBoundError<i32> = RangeBoundError::TooHigh { actual: 9, max: 5 };
        assert_eq!(lo.verified_clone(), lo);
        assert_eq!(hi.verified_clone(), hi);
        assert!(lo.verified_eq(&lo));
        assert!(!lo.verified_eq(&RangeBoundError::TooLow { actual: 2, min: 5 }));
        assert!(!lo.verified_eq(&RangeBoundError::TooLow { actual: 1, min: 6 }));
        assert!(hi.verified_eq(&hi));
        assert!(!hi.verified_eq(&RangeBoundError::TooHigh { actual: 8, max: 5 }));
        assert!(!hi.verified_eq(&RangeBoundError::TooHigh { actual: 9, max: 4 }));
        assert!(!lo.verified_eq(&hi));
        assert!(!hi.verified_eq(&lo));
        assert_eq!(format!("{lo}"), "value 1 is below minimum bound 5");
        assert_eq!(format!("{hi}"), "value 9 exceeds maximum bound 5");
    }

    #[test]
    fn stream_bound_error_equality_and_formatting() {
        let short = StreamBoundError::TooShort { actual: 0, min: 1 };
        let long = StreamBoundError::TooLong { actual: 3, max: 2 };
        let wire = StreamBoundError::WireCapExceeded {
            max_wire_entries: 4,
        };
        assert_eq!(short.verified_clone(), short);
        assert_eq!(long.verified_clone(), long);
        assert_eq!(wire.verified_clone(), wire);
        assert!(short.verified_eq(&short));
        assert!(!short.verified_eq(&StreamBoundError::TooShort { actual: 1, min: 1 }));
        assert!(!short.verified_eq(&StreamBoundError::TooShort { actual: 0, min: 2 }));
        assert!(long.verified_eq(&long));
        assert!(!long.verified_eq(&StreamBoundError::TooLong { actual: 4, max: 2 }));
        assert!(!long.verified_eq(&StreamBoundError::TooLong { actual: 3, max: 1 }));
        assert!(wire.verified_eq(&wire));
        assert!(!wire.verified_eq(&StreamBoundError::WireCapExceeded {
            max_wire_entries: 6,
        }));
        assert!(!short.verified_eq(&long));
        assert!(!short.verified_eq(&wire));
        assert!(!long.verified_eq(&short));
        assert!(!long.verified_eq(&wire));
        assert!(!wire.verified_eq(&short));
        assert!(!wire.verified_eq(&long));
        assert_eq!(
            format!("{short}"),
            "expected at least 1 entries, observed 0"
        );
        assert_eq!(format!("{long}"), "expected at most 2 entries, observed 3");
        assert_eq!(
            format!("{wire}"),
            "wire map entries exceeded streaming cap of 4 entries"
        );
    }

    #[test]
    fn streaming_seq_bound_enforces_bounds_and_monotonic_draining() {
        // Too short on finish.
        let mut s_short = StreamingSeqBound::<2, 3>::new();
        assert_eq!(s_short.buffered_count(), 0);
        assert!(!s_short.is_draining());
        assert_eq!(s_short.step_item(), SeqStreamStep::Accept);
        assert_eq!(s_short.buffered_count(), 1);
        assert_eq!(
            s_short.finish(),
            Err(StreamBoundError::TooShort { actual: 1, min: 2 })
        );

        // Exact acceptance at MIN and MAX (also exercises Default::default).
        let mut s_ok = StreamingSeqBound::<1, 2>::default();
        assert_eq!(s_ok.step_item(), SeqStreamStep::Accept);
        assert_eq!(s_ok.step_item(), SeqStreamStep::Accept);
        assert_eq!(s_ok.buffered_count(), 2);
        assert!(!s_ok.is_draining());
        assert_eq!(s_ok.finish(), Ok(2));

        // Transition to Draining and monotonic staying in Draining.
        let mut s_drain = StreamingSeqBound::<0, 1>::new();
        assert_eq!(s_drain.step_item(), SeqStreamStep::Accept);
        assert_eq!(s_drain.step_item(), SeqStreamStep::Drain);
        assert!(s_drain.is_draining());
        assert_eq!(s_drain.buffered_count(), 1);
        assert_eq!(s_drain.step_item(), SeqStreamStep::Drain);
        assert!(s_drain.is_draining());
        assert_eq!(s_drain.buffered_count(), 1);
        assert_eq!(
            s_drain.finish(),
            Err(StreamBoundError::TooLong { actual: 3, max: 1 })
        );

        // Zero-cap sequence drains immediately on first item.
        let mut s_zero = StreamingSeqBound::<0, 0>::new();
        assert_eq!(s_zero.step_item(), SeqStreamStep::Drain);
        assert_eq!(
            s_zero.finish(),
            Err(StreamBoundError::TooLong { actual: 1, max: 0 })
        );

        // Saturating increment at usize::MAX boundary.
        let mut s_max = StreamingSeqBound::<0, { usize::MAX }>::new();
        assert_eq!(s_max.step_item(), SeqStreamStep::Accept);
        assert_eq!(s_max.finish(), Ok(1));
        assert_eq!(super::saturating_inc_usize(usize::MAX), usize::MAX);
    }

    #[test]
    fn streaming_map_bound_accepts_distinct_key_last_wins() {
        // Distinct-key last-wins: duplicates overwrite without inflating count even at MAX.
        let mut m = StreamingMapBound::<i32, 2, 3>::default();
        assert_eq!(m.buffered_count(), 0);
        assert!(!m.is_draining());
        assert_eq!(m.step_key(20), MapStreamStep::Insert);
        assert_eq!(m.step_key(10), MapStreamStep::Insert);
        assert_eq!(m.step_key(30), MapStreamStep::Insert);
        assert_eq!(m.buffered_count(), 3);
        // Overwrite existing keys across left, middle, and right of sorted array.
        assert_eq!(m.step_key(10), MapStreamStep::Overwrite);
        assert_eq!(m.step_key(20), MapStreamStep::Overwrite);
        assert_eq!(m.step_key(30), MapStreamStep::Overwrite);
        assert_eq!(m.buffered_count(), 3);
        assert!(!m.is_draining());
        assert_eq!(m.finish(), Ok(3));
    }

    #[test]
    fn streaming_map_bound_rejects_too_short_and_drains_monotonically() {
        // Too short on finish even after duplicates of a single key.
        let mut m_short = StreamingMapBound::<i32, 2, 3>::new();
        assert_eq!(m_short.step_key(5), MapStreamStep::Insert);
        assert_eq!(m_short.step_key(5), MapStreamStep::Overwrite);
        assert_eq!(
            m_short.finish(),
            Err(StreamBoundError::TooShort { actual: 1, min: 2 })
        );

        // Transition to Draining on (MAX + 1)-th distinct key; monotonic thereafter.
        let mut m_drain = StreamingMapBound::<i32, 0, 2>::new();
        assert_eq!(m_drain.step_key(10), MapStreamStep::Insert);
        assert_eq!(m_drain.step_key(5), MapStreamStep::Insert);
        assert_eq!(m_drain.step_key(7), MapStreamStep::Drain);
        assert!(m_drain.is_draining());
        assert_eq!(m_drain.buffered_count(), 2);
        assert_eq!(m_drain.step_key(10), MapStreamStep::Drain);
        assert_eq!(m_drain.step_key(99), MapStreamStep::Drain);
        assert!(m_drain.is_draining());
        assert_eq!(
            m_drain.finish(),
            Err(StreamBoundError::TooLong { actual: 3, max: 2 })
        );

        // Zero-cap map drains immediately on first key (distinct overflow, not wire cap).
        let mut m_zero = StreamingMapBound::<i32, 0, 0>::new();
        assert!(!m_zero.is_wire_cap_exceeded());
        assert_eq!(m_zero.step_key(1), MapStreamStep::Drain);
        assert!(m_zero.is_draining());
        assert!(!m_zero.is_wire_cap_exceeded());
        assert_eq!(
            m_zero.finish(),
            Err(StreamBoundError::TooLong { actual: 1, max: 0 })
        );
    }

    #[test]
    fn max_map_wire_entries_doubles_and_saturates() {
        const HALF_MAX: usize = usize::MAX >> 1;
        assert_eq!(max_map_wire_entries(0), 0);
        assert_eq!(max_map_wire_entries(1), 2);
        assert_eq!(max_map_wire_entries(3), 6);
        assert_eq!(max_map_wire_entries(HALF_MAX), HALF_MAX * 2);
        assert_eq!(max_map_wire_entries(HALF_MAX + 1), usize::MAX);
        assert_eq!(max_map_wire_entries(usize::MAX), usize::MAX);
    }

    #[test]
    fn streaming_map_bound_enforces_monotone_wire_entry_cap() {
        // Duplicate-key flood hits WireCapExceeded on the (2 * MAX + 1)-th wire entry.
        let mut m_dup = StreamingMapBound::<i32, 0, 2>::new();
        assert!(!m_dup.is_wire_cap_exceeded());
        assert_eq!(m_dup.step_key(1), MapStreamStep::Insert);
        for _ in 0..3 {
            assert_eq!(m_dup.step_key(1), MapStreamStep::Overwrite);
        }
        assert!(!m_dup.is_wire_cap_exceeded());
        assert_eq!(m_dup.step_key(1), MapStreamStep::WireCapExceeded);
        assert!(m_dup.is_wire_cap_exceeded());
        assert!(!m_dup.is_draining());
        assert_eq!(m_dup.buffered_count(), 1);
        // Monotone: stays WireCapExceeded on further duplicate or distinct keys.
        assert_eq!(m_dup.step_key(1), MapStreamStep::WireCapExceeded);
        assert_eq!(m_dup.step_key(2), MapStreamStep::WireCapExceeded);
        assert_eq!(m_dup.buffered_count(), 1);
        assert_eq!(
            m_dup.finish(),
            Err(StreamBoundError::WireCapExceeded {
                max_wire_entries: 4,
            })
        );

        // New distinct key arriving after wire_entries == max_wire also triggers WireCapExceeded.
        let mut m_new_after_dups = StreamingMapBound::<i32, 0, 2>::new();
        assert_eq!(m_new_after_dups.step_key(1), MapStreamStep::Insert);
        for _ in 0..3 {
            assert_eq!(m_new_after_dups.step_key(1), MapStreamStep::Overwrite);
        }
        assert_eq!(m_new_after_dups.step_key(2), MapStreamStep::WireCapExceeded);
        assert!(m_new_after_dups.is_wire_cap_exceeded());
        assert_eq!(m_new_after_dups.buffered_count(), 1);
        assert_eq!(
            m_new_after_dups.finish(),
            Err(StreamBoundError::WireCapExceeded {
                max_wire_entries: 4,
            })
        );
    }

    #[test]
    fn http_url_len_guard_checks_exact_1_to_2048_boundaries() {
        assert_eq!(HttpUrlLenGuard::check_len(0), Err(HttpUrlLenError::Empty));
        assert_eq!(HttpUrlLenGuard::check_len(1), Ok(()));
        assert_eq!(HttpUrlLenGuard::check_len(2_048), Ok(()));
        assert_eq!(
            HttpUrlLenGuard::check_len(2_049),
            Err(HttpUrlLenError::TooLong { actual: 2_049 })
        );

        assert_eq!(HttpUrlLenGuard::check_str(""), Err(HttpUrlLenError::Empty));
        assert_eq!(HttpUrlLenGuard::check_str("https://example.com"), Ok(()));
        let exact_max = String::from("a").repeat(2_048);
        assert_eq!(HttpUrlLenGuard::check_str(&exact_max), Ok(()));
        let over_max = String::from("a").repeat(2_049);
        assert_eq!(
            HttpUrlLenGuard::check_str(&over_max),
            Err(HttpUrlLenError::TooLong { actual: 2_049 })
        );

        // Check<usize> / Filter<HttpUrlLenGuard> integration.
        assert_eq!(HttpUrlLenGuard::check(&100), Ok(()));
        let refined = Refined::<usize, Filter<HttpUrlLenGuard>>::try_new(2_048).expect("valid");
        assert_eq!(*refined.as_inner(), 2_048);
        assert_eq!(
            Refined::<usize, Filter<HttpUrlLenGuard>>::try_new(0),
            Err(HttpUrlLenError::Empty)
        );

        let e1 = HttpUrlLenError::Empty;
        let e2 = HttpUrlLenError::TooLong { actual: 3_000 };
        assert_eq!(e1.verified_clone(), e1);
        assert_eq!(e2.verified_clone(), e2);
        assert!(e1.verified_eq(&e1));
        assert!(e2.verified_eq(&e2));
        assert!(!e1.verified_eq(&e2));
        assert!(!e2.verified_eq(&e1));
        assert_eq!(format!("{e1}"), "HTTP(S) URL must not be empty");
        assert_eq!(
            format!("{e2}"),
            "HTTP(S) URL byte length 3000 exceeds maximum 2048"
        );
    }

    #[test]
    fn date_days_bound_handles_closed_and_open_ended_ranges() {
        assert_eq!(DateDaysBound::try_new(10, 5), Err(BoundOrderError));

        let closed = DateDaysBound::try_new(-10, 10).expect("-10 <= 10");
        assert_eq!(closed.lo(), -10);
        assert_eq!(closed.hi(), 10);
        assert_eq!(closed.verified_clone(), closed);
        assert!(closed.verified_eq(&closed));
        assert!(closed.contains(-10));
        assert!(closed.contains(0));
        assert!(closed.contains(10));
        assert!(!closed.contains(-11));
        assert!(!closed.contains(11));
        assert_eq!(closed.check(0), Ok(()));
        assert_eq!(
            closed.check(-11),
            Err(RangeBoundError::TooLow {
                actual: -11,
                min: -10
            })
        );
        assert_eq!(
            closed.check(11),
            Err(RangeBoundError::TooHigh {
                actual: 11,
                max: 10
            })
        );

        let min_only = DateDaysBound::at_least(100);
        assert_eq!(min_only.lo(), 100);
        assert_eq!(min_only.hi(), i32::MAX);
        assert!(!min_only.verified_eq(&closed));
        assert!(min_only.contains(i32::MAX));
        assert!(!min_only.contains(99));

        let max_only = DateDaysBound::at_most(100);
        assert_eq!(max_only.lo(), i32::MIN);
        assert_eq!(max_only.hi(), 100);
        assert!(max_only.contains(i32::MIN));
        assert!(!max_only.contains(101));
    }

    #[test]
    fn datetime_ticks_bound_preserves_subsecond_and_leap_second_order() {
        assert_eq!(DateTimeTicksBound::try_new(2, 1), Err(BoundOrderError));
        assert_eq!(
            DateTimeTicksBound::try_from_whole_seconds(200, 100),
            Err(BoundOrderError)
        );
        assert_eq!(
            timestamp_to_ticks(0, MAX_SUBSEC_NANOS_EXCLUSIVE),
            Err(InvalidNanosError {
                nanos: MAX_SUBSEC_NANOS_EXCLUSIVE
            })
        );

        let t0 = timestamp_to_ticks(100, 0).expect("valid");
        let t_sub = timestamp_to_ticks(100, 999_999_999).expect("valid");
        let t_leap_start = timestamp_to_ticks(100, 1_000_000_000).expect("valid");
        let t_leap_end = timestamp_to_ticks(100, 1_999_999_999).expect("valid");
        let t_next = timestamp_to_ticks(101, 0).expect("valid");
        assert!(t0 < t_sub);
        assert!(t_sub < t_leap_start);
        assert!(t_leap_start < t_leap_end);
        assert!(t_leap_end < t_next);
        assert_eq!(t_next - t0, TICKS_PER_SECOND);

        let bound = DateTimeTicksBound::try_from_whole_seconds(100, 101).expect("100 <= 101");
        assert_eq!(bound.lo(), whole_second_ticks(100));
        assert_eq!(bound.hi(), whole_second_ticks(101));
        assert_eq!(bound.verified_clone(), bound);
        assert!(bound.verified_eq(&bound));
        assert!(!bound.verified_eq(
            &DateTimeTicksBound::try_from_whole_seconds(100, 102).expect("100 <= 102")
        ));
        assert!(bound.contains(t_leap_end));
        assert!(!bound.contains(t0 - 1));
        assert!(!bound.contains(t_next + 1));
    }

    #[test]
    fn datetime_ticks_bound_checks_timestamps() {
        let bound = DateTimeTicksBound::try_from_whole_seconds(100, 101).expect("100 <= 101");
        assert_eq!(bound.check_timestamp(100, 0), Ok(()));
        assert_eq!(bound.check_timestamp(100, 1_999_999_999), Ok(()));
        assert_eq!(bound.check_timestamp(101, 0), Ok(()));
        assert_eq!(
            bound.check_timestamp(99, 1_999_999_999),
            Err(DateTimeCheckError::OutOfRange(RangeBoundError::TooLow {
                actual: whole_second_ticks(99) + 1_999_999_999,
                min: whole_second_ticks(100),
            }))
        );
        assert_eq!(
            bound.check_timestamp(101, 1),
            Err(DateTimeCheckError::OutOfRange(RangeBoundError::TooHigh {
                actual: whole_second_ticks(101) + 1,
                max: whole_second_ticks(101),
            }))
        );
        assert_eq!(
            bound.check_timestamp(100, 2_000_000_000),
            Err(DateTimeCheckError::InvalidNanos {
                nanos: 2_000_000_000
            })
        );

        let lo_only = DateTimeTicksBound::at_least_secs(i64::MIN);
        let hi_only = DateTimeTicksBound::at_most_secs(i64::MAX);
        assert!(!lo_only.verified_eq(&hi_only));
        assert!(lo_only.contains(whole_second_ticks(i64::MAX)));
        assert!(hi_only.contains(whole_second_ticks(i64::MIN)));
    }

    #[test]
    fn datetime_error_equality_and_formatting() {
        let inv = InvalidNanosError {
            nanos: 2_000_000_000,
        };
        assert_eq!(inv.verified_clone(), inv);
        assert!(inv.verified_eq(&inv));
        assert_eq!(
            format!("{inv}"),
            "timestamp nanoseconds 2000000000 must be less than 2000000000"
        );

        let e_inv = DateTimeCheckError::InvalidNanos {
            nanos: 2_000_000_000,
        };
        let e_rng = DateTimeCheckError::OutOfRange(RangeBoundError::TooLow { actual: 0, min: 1 });
        let e_hi = DateTimeCheckError::OutOfRange(RangeBoundError::TooHigh { actual: 5, max: 1 });
        assert_eq!(e_inv.verified_clone(), e_inv);
        assert_eq!(e_rng.verified_clone(), e_rng);
        assert!(e_inv.verified_eq(&e_inv));
        assert!(e_rng.verified_eq(&e_rng));
        assert!(e_hi.verified_eq(&e_hi));
        assert!(!e_rng.verified_eq(&e_hi));
        assert!(!e_hi.verified_eq(&e_rng));
        assert!(
            !e_rng.verified_eq(&DateTimeCheckError::OutOfRange(RangeBoundError::TooLow {
                actual: 2,
                min: 1,
            }))
        );
        assert!(!e_inv.verified_eq(&e_rng));
        assert!(!e_rng.verified_eq(&e_inv));
        assert_eq!(
            format!("{e_inv}"),
            "timestamp nanoseconds 2000000000 must be less than 2000000000"
        );
        assert_eq!(format!("{e_rng}"), "value 0 is below minimum bound 1");
        assert_eq!(format!("{e_hi}"), "value 5 exceeds maximum bound 1");
    }

    #[test]
    fn decimal_cross_scale_overflow_free_ordering() {
        assert_eq!(
            ScaledDecimal::new(0, 0).cmp_value(ScaledDecimal::new(0, 28)),
            Ordering::Equal
        );
        assert_eq!(
            ScaledDecimal::new(150, 2).cmp_value(ScaledDecimal::new(15, 1)),
            Ordering::Equal
        );
        assert_eq!(
            ScaledDecimal::new(-1, 0).cmp_value(ScaledDecimal::new(0, 5)),
            Ordering::Less
        );
        assert_eq!(
            ScaledDecimal::new(0, 5).cmp_value(ScaledDecimal::new(-1, 0)),
            Ordering::Greater
        );
        assert_eq!(
            ScaledDecimal::new(1, 2).cmp_value(ScaledDecimal::new(2, 2)),
            Ordering::Less
        );
        assert_eq!(
            ScaledDecimal::new(2, 2).cmp_value(ScaledDecimal::new(1, 2)),
            Ordering::Greater
        );

        // Extreme cross-scale differences (diff > 38) for both positive and negative signs.
        assert_eq!(
            ScaledDecimal::new(1, 0).cmp_value(ScaledDecimal::new(i128::MAX, 39)),
            Ordering::Greater
        );
        assert_eq!(
            ScaledDecimal::new(-1, 0).cmp_value(ScaledDecimal::new(i128::MIN, 39)),
            Ordering::Less
        );
        assert_eq!(
            ScaledDecimal::new(i128::MAX, 39).cmp_value(ScaledDecimal::new(1, 0)),
            Ordering::Less
        );

        // Overflow inside checked_mul_pos_i128 for diff <= 38, both positive and negative (including i128::MIN).
        assert_eq!(
            ScaledDecimal::new(2, 0).cmp_value(ScaledDecimal::new(i128::MAX, 38)),
            Ordering::Greater
        );
        assert_eq!(
            ScaledDecimal::new(-2, 0).cmp_value(ScaledDecimal::new(i128::MIN, 38)),
            Ordering::Less
        );
        assert_eq!(
            ScaledDecimal::new(-1, 0).cmp_value(ScaledDecimal::new(i128::MIN, 38)),
            Ordering::Greater
        );
        assert_eq!(
            ScaledDecimal::new(i128::MIN, 0).cmp_value(ScaledDecimal::new(-1, 1)),
            Ordering::Less
        );
        // Larger scale on lhs with lhs > rhs exercises reverse_ordering(Ordering::Less).
        assert_eq!(
            ScaledDecimal::new(500, 2).cmp_value(ScaledDecimal::new(1, 0)),
            Ordering::Greater
        );
    }

    #[test]
    fn decimal_scale_and_precision_checks() {
        assert!(ScaledDecimal::new(1, 28).is_positive());
        assert!(!ScaledDecimal::new(0, 0).is_positive());
        assert!(!ScaledDecimal::new(-5, 1).is_positive());

        assert_eq!(mantissa_digits(0), 1);
        assert_eq!(mantissa_digits(9), 1);
        assert_eq!(mantissa_digits(-42), 2);
        assert_eq!(mantissa_digits(i128::MAX), 39);
        assert_eq!(mantissa_digits(i128::MIN), 39);
        assert_eq!(ScaledDecimal::new(12345, 2).precision_digits(), 5);

        assert_eq!(check_decimal_scale(ScaledDecimal::new(10, 2), 2), Ok(()));
        assert_eq!(
            check_decimal_scale(ScaledDecimal::new(10, 3), 2),
            Err(DecimalLimitError::ScaleExceeded {
                scale: 3,
                max_scale: 2
            })
        );
        assert_eq!(
            check_decimal_precision(ScaledDecimal::new(999, 1), 3),
            Ok(())
        );
        assert_eq!(
            check_decimal_precision(ScaledDecimal::new(1000, 1), 3),
            Err(DecimalLimitError::PrecisionExceeded {
                digits: 4,
                max_precision: 3
            })
        );
    }

    #[test]
    fn decimal_limit_error_equality_and_formatting() {
        let scale_err = DecimalLimitError::ScaleExceeded {
            scale: 5,
            max_scale: 2,
        };
        let scale_other_val = DecimalLimitError::ScaleExceeded {
            scale: 4,
            max_scale: 2,
        };
        let scale_other_cap = DecimalLimitError::ScaleExceeded {
            scale: 5,
            max_scale: 3,
        };
        let prec_err = DecimalLimitError::PrecisionExceeded {
            digits: 10,
            max_precision: 8,
        };
        let prec_other_val = DecimalLimitError::PrecisionExceeded {
            digits: 9,
            max_precision: 8,
        };
        let prec_other_cap = DecimalLimitError::PrecisionExceeded {
            digits: 10,
            max_precision: 7,
        };
        assert_eq!(scale_err.verified_clone(), scale_err);
        assert_eq!(prec_err.verified_clone(), prec_err);
        assert!(scale_err.verified_eq(&scale_err));
        assert!(!scale_err.verified_eq(&scale_other_val));
        assert!(!scale_err.verified_eq(&scale_other_cap));
        assert!(prec_err.verified_eq(&prec_err));
        assert!(!prec_err.verified_eq(&prec_other_val));
        assert!(!prec_err.verified_eq(&prec_other_cap));
        assert!(!scale_err.verified_eq(&prec_err));
        assert!(!prec_err.verified_eq(&scale_err));
        assert_eq!(format!("{scale_err}"), "decimal scale 5 exceeds maximum 2");
        assert_eq!(
            format!("{prec_err}"),
            "decimal precision 10 exceeds maximum 8"
        );
    }

    #[test]
    fn decimal_range_bound_construction_and_checks() {
        assert_eq!(
            DecimalRangeBound::try_new(ScaledDecimal::new(15, 1), ScaledDecimal::new(125, 2)),
            Err(BoundOrderError)
        );
        assert_eq!(
            DecimalRangeBound::try_new_same_scale(100, 50, 2),
            Err(BoundOrderError)
        );

        let same_scale =
            DecimalRangeBound::try_new_same_scale(1, 99_999, 2).expect("0.01 <= 999.99");
        assert_eq!(same_scale.lo(), ScaledDecimal::new(1, 2));
        assert_eq!(same_scale.hi(), ScaledDecimal::new(99_999, 2));
        assert_eq!(same_scale.verified_clone(), same_scale);
        assert!(same_scale.verified_eq(&same_scale));

        assert!(same_scale.contains(ScaledDecimal::new(10, 3)));
        assert!(same_scale.contains(ScaledDecimal::new(500, 0)));
        assert!(!same_scale.contains(ScaledDecimal::new(9, 3)));
        assert!(!same_scale.contains(ScaledDecimal::new(1000, 0)));

        assert_eq!(same_scale.check(ScaledDecimal::new(10, 3)), Ok(()));
        assert_eq!(
            same_scale.check(ScaledDecimal::new(9, 3)),
            Err(RangeBoundError::TooLow {
                actual: ScaledDecimal::new(9, 3),
                min: ScaledDecimal::new(1, 2),
            })
        );
        assert_eq!(
            same_scale.check(ScaledDecimal::new(1000, 0)),
            Err(RangeBoundError::TooHigh {
                actual: ScaledDecimal::new(1000, 0),
                max: ScaledDecimal::new(99_999, 2),
            })
        );

        let eq_bound =
            DecimalRangeBound::try_new(ScaledDecimal::new(10, 1), ScaledDecimal::new(100, 2))
                .expect("1.0 == 1.00");
        assert!(!eq_bound.verified_eq(&same_scale));
        assert!(eq_bound.contains(ScaledDecimal::new(1, 0)));

        let d = ScaledDecimal::new(123, 2);
        assert_eq!(d.verified_clone(), d);
        assert!(d.verified_eq(&d));
        assert!(!d.verified_eq(&ScaledDecimal::new(123, 3)));
        assert!(!d.verified_eq(&ScaledDecimal::new(124, 2)));
        assert_eq!(format!("{d}"), "123e-2");
    }
}
