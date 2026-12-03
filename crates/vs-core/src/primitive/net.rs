//! Layer 1 `core::net::{IpAddr, SocketAddr}` comparison laws and address rules
//! (`ARC-L1-04`, `VS-PRIM-05`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Provides:
//!
//! - Model-faithful [`VerifiedEq`] and strict total [`VerifiedOrd`] for
//!   [`core::net::IpAddr`] and [`core::net::SocketAddr`], built purely above
//!   [`crate::trusted_std`]'s octet and port projections with zero additional
//!   TCB bridges. (`SocketAddr::model` projects `(IpOctets, u16)`, comparing
//!   addresses lexicographically by `(ip, port)` and ignoring IPv6
//!   `flowinfo`/`scope_id`.)
//! - Pure-filter IP rules [`NonLoopback`], [`NonUnspecified`], and
//!   [`NonMulticast`], plus [`HostPort<R>`] lifting any `R: PureFilter<IpAddr>`
//!   onto [`SocketAddr`] without mutating ports, IPv6 flow info, or scope IDs.

use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::trusted_std::{IpOctets, RuleMarker, ip_to_octets, socket_addr_ip, socket_addr_port};
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use core::net::{IpAddr, SocketAddr};
use vstd::prelude::*;

verus! {

// ─── Lexicographical byte-array ordering over IpOctets ───────────────────────
/// Strict lexicographical ordering over equal-length byte sequences starting
/// at index `idx`.
pub open spec fn spec_bytes_lt_from(a: Seq<u8>, b: Seq<u8>, idx: int) -> bool
    decreases a.len() - idx,
{
    if idx < 0 || idx >= a.len() || idx >= b.len() {
        false
    } else if a[idx] < b[idx] {
        true
    } else if a[idx] > b[idx] {
        false
    } else {
        spec_bytes_lt_from(a, b, idx + 1)
    }
}

/// Strict total ordering on [`IpOctets`] matching `core::net::IpAddr::Ord`
/// (`V4 < V6`, lexicographical on octets within the same family).
pub open spec fn spec_ip_octets_lt(a: IpOctets, b: IpOctets) -> bool {
    match (a, b) {
        (IpOctets::V4(_), IpOctets::V6(_)) => true,
        (IpOctets::V6(_), IpOctets::V4(_)) => false,
        (IpOctets::V4(x), IpOctets::V4(y)) => spec_bytes_lt_from(x@, y@, 0),
        (IpOctets::V6(x), IpOctets::V6(y)) => spec_bytes_lt_from(x@, y@, 0),
    }
}

proof fn lemma_bytes_lt_irreflexive(a: Seq<u8>, idx: int)
    requires
        0 <= idx <= a.len(),
    ensures
        !spec_bytes_lt_from(a, a, idx),
    decreases a.len() - idx,
{
    if idx < a.len() {
        lemma_bytes_lt_irreflexive(a, idx + 1);
    }
}

proof fn lemma_bytes_lt_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, idx: int)
    requires
        a.len() == b.len(),
        b.len() == c.len(),
        0 <= idx <= a.len(),
        spec_bytes_lt_from(a, b, idx),
        spec_bytes_lt_from(b, c, idx),
    ensures
        spec_bytes_lt_from(a, c, idx),
    decreases a.len() - idx,
{
    if idx < a.len() {
        if a[idx] == b[idx] && b[idx] == c[idx] {
            lemma_bytes_lt_transitive(a, b, c, idx + 1);
        }
    }
}

proof fn lemma_bytes_lt_total(a: Seq<u8>, b: Seq<u8>, idx: int)
    requires
        a.len() == b.len(),
        0 <= idx <= a.len(),
    ensures
        spec_bytes_lt_from(a, b, idx) || spec_bytes_lt_from(b, a, idx) || (forall|j: int|
            idx <= j < a.len() ==> a[j] == b[j]),
    decreases a.len() - idx,
{
    if idx < a.len() {
        if a[idx] == b[idx] {
            lemma_bytes_lt_total(a, b, idx + 1);
        }
    }
}

proof fn lemma_bytes_prefix_eq_shift(a: Seq<u8>, b: Seq<u8>, idx: int)
    requires
        a.len() == b.len(),
        0 <= idx <= a.len(),
        forall|j: int| 0 <= j < idx ==> a[j] == b[j],
    ensures
        spec_bytes_lt_from(a, b, 0) == spec_bytes_lt_from(a, b, idx),
        spec_bytes_lt_from(b, a, 0) == spec_bytes_lt_from(b, a, idx),
    decreases idx,
{
    if idx > 0 {
        lemma_bytes_prefix_eq_shift(a, b, idx - 1);
    }
}

proof fn lemma_array_eq_from_view<const N: usize>(a: [u8; N], b: [u8; N])
    requires
        a@ == b@,
    ensures
        a == b,
{
    assert(a@ =~= b@);
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "Verus loop invariant proves 0 <= idx < N on every iteration"
)]
fn bytes_eq<const N: usize>(a: &[u8; N], b: &[u8; N]) -> (eq: bool)
    ensures
        eq <==> (*a == *b),
{
    let mut idx: usize = 0;
    while idx < N
        invariant
            0 <= idx <= N,
            forall|j: int| 0 <= j < idx ==> a@[j] == b@[j],
        decreases N - idx,
    {
        if a[idx] != b[idx] {
            return false;
        }
        idx += 1;
    }
    proof {
        assert(a@ =~= b@);
        lemma_array_eq_from_view(*a, *b);
    }
    true
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "Verus loop invariant proves 0 <= idx < N on every iteration"
)]
fn bytes_cmp<const N: usize>(a: &[u8; N], b: &[u8; N]) -> (ord: Ordering)
    ensures
        (ord == Ordering::Less) <==> spec_bytes_lt_from(a@, b@, 0),
        (ord == Ordering::Equal) <==> (*a == *b),
        (ord == Ordering::Greater) <==> spec_bytes_lt_from(b@, a@, 0),
{
    let mut idx: usize = 0;
    while idx < N
        invariant
            0 <= idx <= N,
            forall|j: int| 0 <= j < idx ==> a@[j] == b@[j],
        decreases N - idx,
    {
        match a[idx].verified_cmp(&b[idx]) {
            Ordering::Less => {
                proof {
                    lemma_bytes_prefix_eq_shift(a@, b@, idx as int);
                }
                return Ordering::Less;
            },
            Ordering::Greater => {
                proof {
                    lemma_bytes_prefix_eq_shift(a@, b@, idx as int);
                }
                return Ordering::Greater;
            },
            Ordering::Equal => {
                idx += 1;
            },
        }
    }
    proof {
        lemma_bytes_prefix_eq_shift(a@, b@, N as int);
        assert(a@ =~= b@);
        lemma_array_eq_from_view(*a, *b);
    }
    Ordering::Equal
}

// ─── IpAddr & SocketAddr VerifiedEq / VerifiedOrd laws ───────────────────────
impl VerifiedEq for IpAddr {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (ip_to_octets(*self), ip_to_octets(*other)) {
            (IpOctets::V4(a), IpOctets::V4(b)) => bytes_eq(&a, &b),
            (IpOctets::V6(a), IpOctets::V6(b)) => bytes_eq(&a, &b),
            (IpOctets::V4(_), IpOctets::V6(_)) | (IpOctets::V6(_), IpOctets::V4(_)) => false,
        }
    }
}

impl VerifiedOrd for IpAddr {
    open spec fn spec_lt(a: IpOctets, b: IpOctets) -> bool {
        spec_ip_octets_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: IpOctets) {
        match a {
            IpOctets::V4(x) => lemma_bytes_lt_irreflexive(x@, 0),
            IpOctets::V6(x) => lemma_bytes_lt_irreflexive(x@, 0),
        }
    }

    proof fn lemma_ord_transitive(a: IpOctets, b: IpOctets, c: IpOctets) {
        match (a, b, c) {
            (IpOctets::V4(x), IpOctets::V4(y), IpOctets::V4(z)) => {
                lemma_bytes_lt_transitive(x@, y@, z@, 0);
            },
            (IpOctets::V6(x), IpOctets::V6(y), IpOctets::V6(z)) => {
                lemma_bytes_lt_transitive(x@, y@, z@, 0);
            },
            _ => {},
        }
    }

    proof fn lemma_ord_total(a: IpOctets, b: IpOctets) {
        match (a, b) {
            (IpOctets::V4(x), IpOctets::V4(y)) => {
                lemma_bytes_lt_total(x@, y@, 0);
                if !spec_bytes_lt_from(x@, y@, 0) && !spec_bytes_lt_from(y@, x@, 0) {
                    assert(x@ =~= y@);
                    lemma_array_eq_from_view(x, y);
                }
            },
            (IpOctets::V6(x), IpOctets::V6(y)) => {
                lemma_bytes_lt_total(x@, y@, 0);
                if !spec_bytes_lt_from(x@, y@, 0) && !spec_bytes_lt_from(y@, x@, 0) {
                    assert(x@ =~= y@);
                    lemma_array_eq_from_view(x, y);
                }
            },
            _ => {},
        }
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        match (ip_to_octets(*self), ip_to_octets(*other)) {
            (IpOctets::V4(a), IpOctets::V4(b)) => bytes_cmp(&a, &b),
            (IpOctets::V6(a), IpOctets::V6(b)) => bytes_cmp(&a, &b),
            (IpOctets::V4(_), IpOctets::V6(_)) => Ordering::Less,
            (IpOctets::V6(_), IpOctets::V4(_)) => Ordering::Greater,
        }
    }
}

impl VerifiedEq for SocketAddr {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let ip1 = socket_addr_ip(*self);
        let ip2 = socket_addr_ip(*other);
        ip1.verified_eq(&ip2) && socket_addr_port(*self) == socket_addr_port(*other)
    }
}

impl VerifiedOrd for SocketAddr {
    open spec fn spec_lt(a: (IpOctets, u16), b: (IpOctets, u16)) -> bool {
        spec_ip_octets_lt(a.0, b.0) || (a.0 == b.0 && a.1 < b.1)
    }

    proof fn lemma_ord_irreflexive(a: (IpOctets, u16)) {
        <IpAddr as VerifiedOrd>::lemma_ord_irreflexive(a.0);
    }

    proof fn lemma_ord_transitive(a: (IpOctets, u16), b: (IpOctets, u16), c: (IpOctets, u16)) {
        if spec_ip_octets_lt(a.0, b.0) && spec_ip_octets_lt(b.0, c.0) {
            <IpAddr as VerifiedOrd>::lemma_ord_transitive(a.0, b.0, c.0);
        }
    }

    proof fn lemma_ord_total(a: (IpOctets, u16), b: (IpOctets, u16)) {
        <IpAddr as VerifiedOrd>::lemma_ord_total(a.0, b.0);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let ip1 = socket_addr_ip(*self);
        let ip2 = socket_addr_ip(*other);
        match ip1.verified_cmp(&ip2) {
            Ordering::Equal => {
                let p1 = socket_addr_port(*self);
                let p2 = socket_addr_port(*other);
                p1.verified_cmp(&p2)
            },
            Ordering::Less => Ordering::Less,
            Ordering::Greater => Ordering::Greater,
        }
    }
}

// ─── Octet classification specifications and verified exec helpers ───────────
/// Specification predicate: `o` is a loopback address (`127.0.0.0/8` or `::1`).
pub open spec fn spec_is_loopback_octets(o: IpOctets) -> bool {
    match o {
        IpOctets::V4(b) => b@[0] == 127,
        IpOctets::V6(b) => (forall|i: int| 0 <= i < 15 ==> b@[i] == 0) && b@[15] == 1,
    }
}

/// Specification predicate: `o` is the unspecified address (`0.0.0.0` or `::`).
pub open spec fn spec_is_unspecified_octets(o: IpOctets) -> bool {
    match o {
        IpOctets::V4(b) => forall|i: int| 0 <= i < 4 ==> b@[i] == 0,
        IpOctets::V6(b) => forall|i: int| 0 <= i < 16 ==> b@[i] == 0,
    }
}

/// Specification predicate: `o` is a multicast address (`224.0.0.0/4` or `ff00::/8`).
pub open spec fn spec_is_multicast_octets(o: IpOctets) -> bool {
    match o {
        IpOctets::V4(b) => 224 <= b@[0] && b@[0] <= 239,
        IpOctets::V6(b) => b@[0] == 0xFF,
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "Verus requires len <= N and proves 0 <= idx < len <= N"
)]
fn all_zero_prefix<const N: usize>(bytes: &[u8; N], len: usize) -> (ok: bool)
    requires
        len <= N,
    ensures
        ok <==> (forall|i: int| 0 <= i < len ==> bytes@[i] == 0),
{
    let mut idx: usize = 0;
    while idx < len
        invariant
            0 <= idx <= len <= N,
            forall|j: int| 0 <= j < idx ==> bytes@[j] == 0,
        decreases len - idx,
    {
        if bytes[idx] != 0 {
            return false;
        }
        idx += 1;
    }
    true
}

fn is_loopback_octets(o: IpOctets) -> (ok: bool)
    ensures
        ok == spec_is_loopback_octets(o),
{
    match o {
        IpOctets::V4(b) => b[0] == 127,
        IpOctets::V6(b) => all_zero_prefix(&b, 15) && b[15] == 1,
    }
}

fn is_unspecified_octets(o: IpOctets) -> (ok: bool)
    ensures
        ok == spec_is_unspecified_octets(o),
{
    match o {
        IpOctets::V4(b) => all_zero_prefix(&b, 4),
        IpOctets::V6(b) => all_zero_prefix(&b, 16),
    }
}

const fn is_multicast_octets(o: IpOctets) -> (ok: bool)
    ensures
        ok == spec_is_multicast_octets(o),
{
    match o {
        IpOctets::V4(b) => b[0] >= 224 && b[0] <= 239,
        IpOctets::V6(b) => b[0] == 0xFF,
    }
}

// ─── Injective error model & flat domain error ───────────────────────────────
/// Logical specification model of [`NetError`] (`VS-CORE-05`, `VS-VERUS-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NetErrorModel {
    /// Address is a loopback address (`127.0.0.0/8` or `::1`).
    Loopback {
        /// Exact octets of the rejected address.
        addr: IpOctets,
    },
    /// Address is the unspecified address (`0.0.0.0` or `::`).
    Unspecified {
        /// Exact octets of the rejected address.
        addr: IpOctets,
    },
    /// Address is a multicast address (`224.0.0.0/4` or `ff00::/8`).
    Multicast {
        /// Exact octets of the rejected address.
        addr: IpOctets,
    },
}

/// Flat domain error for IP address primitives (`VS-CORE-05`, `VS-PRIM-05`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum NetError {
    /// Address is a loopback address (`127.0.0.0/8` or `::1`).
    Loopback {
        /// The rejected address.
        addr: IpAddr,
    },
    /// Address is the unspecified address (`0.0.0.0` or `::`).
    Unspecified {
        /// The rejected address.
        addr: IpAddr,
    },
    /// Address is a multicast address (`224.0.0.0/4` or `ff00::/8`).
    Multicast {
        /// The rejected address.
        addr: IpAddr,
    },
}

impl Model for NetError {
    type M = NetErrorModel;

    open spec fn model(&self) -> NetErrorModel {
        match *self {
            Self::Loopback { addr } => NetErrorModel::Loopback { addr: addr.model() },
            Self::Unspecified { addr } => NetErrorModel::Unspecified { addr: addr.model() },
            Self::Multicast { addr } => NetErrorModel::Multicast { addr: addr.model() },
        }
    }
}

impl StableModel for NetError {

}

impl VerifiedClone for NetError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for NetError {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::Loopback { addr: a }, Self::Loopback { addr: b })
            | (Self::Unspecified { addr: a }, Self::Unspecified { addr: b })
            | (Self::Multicast { addr: a }, Self::Multicast { addr: b }) => a.verified_eq(b),
            (Self::Loopback { .. }, Self::Unspecified { .. } | Self::Multicast { .. })
            | (Self::Unspecified { .. }, Self::Loopback { .. } | Self::Multicast { .. })
            | (Self::Multicast { .. }, Self::Loopback { .. } | Self::Unspecified { .. }) => false,
        }
    }
}

// ─── NonLoopback ─────────────────────────────────────────────────────────────
/// IP address is not a loopback address (`127.0.0.0/8` or `::1`).
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
/// use vs_core::{NetError, NonLoopback, Refined};
///
/// let ok = Refined::<IpAddr, NonLoopback>::try_new(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)))
///     .unwrap();
/// assert_eq!(*ok.as_inner(), IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)));
///
/// let err = Refined::<IpAddr, NonLoopback>::try_new(IpAddr::V4(Ipv4Addr::LOCALHOST)).unwrap_err();
/// assert_eq!(err, NetError::Loopback { addr: IpAddr::V4(Ipv4Addr::LOCALHOST) });
///
/// let err = Refined::<IpAddr, NonLoopback>::try_new(IpAddr::V6(Ipv6Addr::LOCALHOST)).unwrap_err();
/// assert_eq!(err, NetError::Loopback { addr: IpAddr::V6(Ipv6Addr::LOCALHOST) });
/// ```
pub struct NonLoopback;

impl SpecRule<IpAddr> for NonLoopback {
    type Error = NetError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: IpOctets) -> bool {
        !spec_is_loopback_octets(raw)
    }

    open spec fn spec_canon(raw: IpOctets) -> IpOctets {
        raw
    }

    open spec fn spec_carried(val: IpOctets) -> bool {
        !spec_is_loopback_octets(val)
    }

    open spec fn spec_error(raw: IpOctets) -> NetErrorModel {
        NetErrorModel::Loopback { addr: raw }
    }

    proof fn lemma_canon_carried(raw: IpOctets) {
    }

    proof fn lemma_carried_admits(val: IpOctets) {
    }

    proof fn lemma_carried_idempotent(val: IpOctets) {
    }
}

impl Rule<IpAddr> for NonLoopback {
    #[inline]
    fn refine(raw: IpAddr) -> (res: Result<IpAddr, NetError>) {
        if is_loopback_octets(ip_to_octets(raw)) {
            Err(NetError::Loopback { addr: raw })
        } else {
            Ok(raw)
        }
    }
}

impl PureSealed<IpAddr> for NonLoopback {

}

impl PureFilter<IpAddr> for NonLoopback {
    proof fn lemma_pure_filter(x: IpOctets) {
    }
}

// ─── NonUnspecified ──────────────────────────────────────────────────────────
/// IP address is not the unspecified wildcard address (`0.0.0.0` or `::`).
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
/// use vs_core::{NetError, NonUnspecified, Refined};
///
/// let ok = Refined::<IpAddr, NonUnspecified>::try_new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)))
///     .unwrap();
/// assert_eq!(*ok.as_inner(), IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)));
///
/// let err = Refined::<IpAddr, NonUnspecified>::try_new(IpAddr::V4(Ipv4Addr::UNSPECIFIED))
///     .unwrap_err();
/// assert_eq!(err, NetError::Unspecified { addr: IpAddr::V4(Ipv4Addr::UNSPECIFIED) });
///
/// let err = Refined::<IpAddr, NonUnspecified>::try_new(IpAddr::V6(Ipv6Addr::UNSPECIFIED))
///     .unwrap_err();
/// assert_eq!(err, NetError::Unspecified { addr: IpAddr::V6(Ipv6Addr::UNSPECIFIED) });
/// ```
pub struct NonUnspecified;

impl SpecRule<IpAddr> for NonUnspecified {
    type Error = NetError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: IpOctets) -> bool {
        !spec_is_unspecified_octets(raw)
    }

    open spec fn spec_canon(raw: IpOctets) -> IpOctets {
        raw
    }

    open spec fn spec_carried(val: IpOctets) -> bool {
        !spec_is_unspecified_octets(val)
    }

    open spec fn spec_error(raw: IpOctets) -> NetErrorModel {
        NetErrorModel::Unspecified { addr: raw }
    }

    proof fn lemma_canon_carried(raw: IpOctets) {
    }

    proof fn lemma_carried_admits(val: IpOctets) {
    }

    proof fn lemma_carried_idempotent(val: IpOctets) {
    }
}

impl Rule<IpAddr> for NonUnspecified {
    #[inline]
    fn refine(raw: IpAddr) -> (res: Result<IpAddr, NetError>) {
        if is_unspecified_octets(ip_to_octets(raw)) {
            Err(NetError::Unspecified { addr: raw })
        } else {
            Ok(raw)
        }
    }
}

impl PureSealed<IpAddr> for NonUnspecified {

}

impl PureFilter<IpAddr> for NonUnspecified {
    proof fn lemma_pure_filter(x: IpOctets) {
    }
}

// ─── NonMulticast ────────────────────────────────────────────────────────────
/// IP address is not a multicast address (`224.0.0.0/4` or `ff00::/8`).
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
/// use vs_core::{NetError, NonMulticast, Refined};
///
/// let ok = Refined::<IpAddr, NonMulticast>::try_new(IpAddr::V4(Ipv4Addr::new(203, 0, 113, 7)))
///     .unwrap();
/// assert_eq!(*ok.as_inner(), IpAddr::V4(Ipv4Addr::new(203, 0, 113, 7)));
///
/// let group = IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1));
/// let err = Refined::<IpAddr, NonMulticast>::try_new(group).unwrap_err();
/// assert_eq!(err, NetError::Multicast { addr: group });
///
/// let group6 = IpAddr::V6(Ipv6Addr::new(0xFF02, 0, 0, 0, 0, 0, 0, 1));
/// let err = Refined::<IpAddr, NonMulticast>::try_new(group6).unwrap_err();
/// assert_eq!(err, NetError::Multicast { addr: group6 });
/// ```
pub struct NonMulticast;

impl SpecRule<IpAddr> for NonMulticast {
    type Error = NetError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: IpOctets) -> bool {
        !spec_is_multicast_octets(raw)
    }

    open spec fn spec_canon(raw: IpOctets) -> IpOctets {
        raw
    }

    open spec fn spec_carried(val: IpOctets) -> bool {
        !spec_is_multicast_octets(val)
    }

    open spec fn spec_error(raw: IpOctets) -> NetErrorModel {
        NetErrorModel::Multicast { addr: raw }
    }

    proof fn lemma_canon_carried(raw: IpOctets) {
    }

    proof fn lemma_carried_admits(val: IpOctets) {
    }

    proof fn lemma_carried_idempotent(val: IpOctets) {
    }
}

impl Rule<IpAddr> for NonMulticast {
    #[inline]
    fn refine(raw: IpAddr) -> (res: Result<IpAddr, NetError>) {
        if is_multicast_octets(ip_to_octets(raw)) {
            Err(NetError::Multicast { addr: raw })
        } else {
            Ok(raw)
        }
    }
}

impl PureSealed<IpAddr> for NonMulticast {

}

impl PureFilter<IpAddr> for NonMulticast {
    proof fn lemma_pure_filter(x: IpOctets) {
    }
}

// ─── HostPort<R> ─────────────────────────────────────────────────────────────
/// Socket address whose IP part satisfies the pure-filter rule `R: PureFilter<IpAddr>`.
///
/// Lifts `R` onto [`SocketAddr`] while leaving the port, IPv6 flow info, and
/// scope ID completely untouched and forwarding `R::Error` unchanged:
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, SocketAddr};
/// use vs_core::{HostPort, NetError, NonLoopback, Refined};
///
/// let ok = Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(SocketAddr::new(
///     IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)),
///     8080,
/// ))
/// .unwrap();
/// assert_eq!(ok.as_inner().port(), 8080);
///
/// let err = Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(SocketAddr::new(
///     IpAddr::V4(Ipv4Addr::LOCALHOST),
///     8080,
/// ))
/// .unwrap_err();
/// assert_eq!(err, NetError::Loopback { addr: IpAddr::V4(Ipv4Addr::LOCALHOST) });
/// ```
#[verifier::reject_recursive_types(R)]
pub struct HostPort<R>(RuleMarker<R>);

impl<R: PureFilter<IpAddr>> SpecRule<SocketAddr> for HostPort<R> {
    type Error = R::Error;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: (IpOctets, u16)) -> bool {
        R::spec_admits(raw.0)
    }

    open spec fn spec_canon(raw: (IpOctets, u16)) -> (IpOctets, u16) {
        raw
    }

    open spec fn spec_carried(val: (IpOctets, u16)) -> bool {
        R::spec_admits(val.0)
    }

    open spec fn spec_error(raw: (IpOctets, u16)) -> <R::Error as Model>::M {
        R::spec_error(raw.0)
    }

    proof fn lemma_canon_carried(raw: (IpOctets, u16)) {
    }

    proof fn lemma_carried_admits(val: (IpOctets, u16)) {
    }

    proof fn lemma_carried_idempotent(val: (IpOctets, u16)) {
    }
}

impl<R: PureFilter<IpAddr>> Rule<SocketAddr> for HostPort<R> {
    #[inline]
    fn refine(raw: SocketAddr) -> (res: Result<SocketAddr, R::Error>) {
        let ip = socket_addr_ip(raw);
        match R::refine(ip) {
            Ok(_) => Ok(raw),
            Err(err) => Err(err),
        }
    }
}

impl<R: PureFilter<IpAddr>> PureSealed<SocketAddr> for HostPort<R> {

}

impl<R: PureFilter<IpAddr>> PureFilter<SocketAddr> for HostPort<R> {
    proof fn lemma_pure_filter(x: (IpOctets, u16)) {
    }
}

} // verus!

impl Display for NetError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Loopback { addr } => write!(f, "ip address {addr} is a loopback address"),
            Self::Unspecified { addr } => {
                write!(f, "ip address {addr} is the unspecified address")
            }
            Self::Multicast { addr } => write!(f, "ip address {addr} is a multicast address"),
        }
    }
}

impl Error for NetError {}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::ToString as _;
    use core::cmp::Ordering;
    use core::error::Error as _;
    use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV6};

    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule as _, VerifiedClone as _, VerifiedEq as _, VerifiedOrd as _};

    use super::{HostPort, NetError, NonLoopback, NonMulticast, NonUnspecified};

    #[test]
    fn ip_addr_verified_eq_and_ord_cover_all_branches() {
        let v4_lo = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
        let v4_hi = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));
        let v6_lo = IpAddr::V6(Ipv6Addr::new(0x2001, 0xDB8, 0, 0, 0, 0, 0, 1));
        let v6_hi = IpAddr::V6(Ipv6Addr::new(0x2001, 0xDB8, 0, 0, 0, 0, 0, 2));

        assert!(v4_lo.verified_eq(&v4_lo));
        assert!(!v4_lo.verified_eq(&v4_hi));
        assert!(v6_lo.verified_eq(&v6_lo));
        assert!(!v6_lo.verified_eq(&v6_hi));
        assert!(!v4_lo.verified_eq(&v6_lo));
        assert!(!v6_lo.verified_eq(&v4_lo));

        assert_eq!(v4_lo.verified_cmp(&v4_lo), Ordering::Equal);
        assert_eq!(v4_lo.verified_cmp(&v4_hi), Ordering::Less);
        assert_eq!(v4_hi.verified_cmp(&v4_lo), Ordering::Greater);
        assert_eq!(v6_lo.verified_cmp(&v6_lo), Ordering::Equal);
        assert_eq!(v6_lo.verified_cmp(&v6_hi), Ordering::Less);
        assert_eq!(v6_hi.verified_cmp(&v6_lo), Ordering::Greater);
        assert_eq!(v4_hi.verified_cmp(&v6_lo), Ordering::Less);
        assert_eq!(v6_lo.verified_cmp(&v4_hi), Ordering::Greater);
    }

    #[test]
    fn socket_addr_verified_eq_and_ord_cover_all_branches() {
        let s1 = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 80);
        let s2 = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 443);
        let s3 = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 80);

        assert!(s1.verified_eq(&s1));
        assert!(!s1.verified_eq(&s2));
        assert!(!s1.verified_eq(&s3));

        assert_eq!(s1.verified_cmp(&s1), Ordering::Equal);
        assert_eq!(s1.verified_cmp(&s2), Ordering::Less);
        assert_eq!(s2.verified_cmp(&s1), Ordering::Greater);
        assert_eq!(s1.verified_cmp(&s3), Ordering::Less);
        assert_eq!(s3.verified_cmp(&s1), Ordering::Greater);
    }

    #[test]
    fn non_loopback_boundary_checks() {
        let routable_v4 = IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10));
        let routable_v6 = IpAddr::V6(Ipv6Addr::new(0x2001, 0xDB8, 0, 0, 0, 0, 0, 1));
        let v6_zero_prefix_non_one = IpAddr::V6(Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 2));
        assert_eq!(
            *Refined::<IpAddr, NonLoopback>::try_new(routable_v4)
                .unwrap()
                .as_inner(),
            routable_v4
        );
        assert_eq!(
            *Refined::<IpAddr, NonLoopback>::try_new(routable_v6)
                .unwrap()
                .as_inner(),
            routable_v6
        );
        assert_eq!(
            *Refined::<IpAddr, NonLoopback>::try_new(v6_zero_prefix_non_one)
                .unwrap()
                .as_inner(),
            v6_zero_prefix_non_one
        );

        let v4_lo = IpAddr::V4(Ipv4Addr::LOCALHOST);
        let v4_hi = IpAddr::V4(Ipv4Addr::new(127, 255, 255, 255));
        let v6_lo = IpAddr::V6(Ipv6Addr::LOCALHOST);
        assert_eq!(
            Refined::<IpAddr, NonLoopback>::try_new(v4_lo).unwrap_err(),
            NetError::Loopback { addr: v4_lo }
        );
        assert_eq!(
            Refined::<IpAddr, NonLoopback>::try_new(v4_hi).unwrap_err(),
            NetError::Loopback { addr: v4_hi }
        );
        assert_eq!(
            Refined::<IpAddr, NonLoopback>::try_new(v6_lo).unwrap_err(),
            NetError::Loopback { addr: v6_lo }
        );
    }

    #[test]
    fn non_unspecified_boundary_checks() {
        let v4_ok = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
        let v6_ok = IpAddr::V6(Ipv6Addr::LOCALHOST);
        assert_eq!(
            *Refined::<IpAddr, NonUnspecified>::try_new(v4_ok)
                .unwrap()
                .as_inner(),
            v4_ok
        );
        assert_eq!(
            *Refined::<IpAddr, NonUnspecified>::try_new(v6_ok)
                .unwrap()
                .as_inner(),
            v6_ok
        );

        let v4_zero = IpAddr::V4(Ipv4Addr::UNSPECIFIED);
        let v6_zero = IpAddr::V6(Ipv6Addr::UNSPECIFIED);
        assert_eq!(
            Refined::<IpAddr, NonUnspecified>::try_new(v4_zero).unwrap_err(),
            NetError::Unspecified { addr: v4_zero }
        );
        assert_eq!(
            Refined::<IpAddr, NonUnspecified>::try_new(v6_zero).unwrap_err(),
            NetError::Unspecified { addr: v6_zero }
        );
    }

    #[test]
    fn non_multicast_boundary_checks() {
        let v4_below = IpAddr::V4(Ipv4Addr::new(223, 255, 255, 255));
        let v4_above = IpAddr::V4(Ipv4Addr::new(240, 0, 0, 0));
        let v6_unicast = IpAddr::V6(Ipv6Addr::new(0x2001, 0xDB8, 0, 0, 0, 0, 0, 7));
        assert_eq!(
            *Refined::<IpAddr, NonMulticast>::try_new(v4_below)
                .unwrap()
                .as_inner(),
            v4_below
        );
        assert_eq!(
            *Refined::<IpAddr, NonMulticast>::try_new(v4_above)
                .unwrap()
                .as_inner(),
            v4_above
        );
        assert_eq!(
            *Refined::<IpAddr, NonMulticast>::try_new(v6_unicast)
                .unwrap()
                .as_inner(),
            v6_unicast
        );

        let v4_start = IpAddr::V4(Ipv4Addr::new(224, 0, 0, 0));
        let v4_end = IpAddr::V4(Ipv4Addr::new(239, 255, 255, 255));
        let v6_mc = IpAddr::V6(Ipv6Addr::new(0xFF02, 0, 0, 0, 0, 0, 0, 1));
        assert_eq!(
            Refined::<IpAddr, NonMulticast>::try_new(v4_start).unwrap_err(),
            NetError::Multicast { addr: v4_start }
        );
        assert_eq!(
            Refined::<IpAddr, NonMulticast>::try_new(v4_end).unwrap_err(),
            NetError::Multicast { addr: v4_end }
        );
        assert_eq!(
            Refined::<IpAddr, NonMulticast>::try_new(v6_mc).unwrap_err(),
            NetError::Multicast { addr: v6_mc }
        );
    }

    #[test]
    fn host_port_lifts_pure_filters_and_preserves_socket_metadata() {
        type PeerIp = And<NonLoopback, NonUnspecified>;
        let addr4 = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)), 8080);
        let r4 = Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(addr4).unwrap();
        assert_eq!(*r4.as_inner(), addr4);

        // Preserves IPv6 flowinfo and scope_id untouched.
        let addr6 = SocketAddr::V6(SocketAddrV6::new(
            Ipv6Addr::new(0xFE80, 0, 0, 0, 0, 0, 0, 1),
            443,
            7,
            9,
        ));
        let r6 = Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(addr6).unwrap();
        assert_eq!(*r6.as_inner(), addr6);

        // Composes with `And` over IP rules and forwards errors unchanged.
        let ok_peer = Refined::<SocketAddr, HostPort<PeerIp>>::try_new(addr4).unwrap();
        assert_eq!(*ok_peer.as_inner(), addr4);
        let loopback_sock = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 80);
        assert_eq!(
            Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(loopback_sock).unwrap_err(),
            NetError::Loopback {
                addr: IpAddr::V4(Ipv4Addr::LOCALHOST),
            }
        );
        assert_eq!(
            Refined::<SocketAddr, HostPort<PeerIp>>::try_new(loopback_sock).unwrap_err(),
            NetError::Loopback {
                addr: IpAddr::V4(Ipv4Addr::LOCALHOST),
            }
        );
        let unspec_sock = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 80);
        assert_eq!(
            Refined::<SocketAddr, HostPort<PeerIp>>::try_new(unspec_sock).unwrap_err(),
            NetError::Unspecified {
                addr: IpAddr::V4(Ipv4Addr::UNSPECIFIED),
            }
        );

        let ok = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
        assert!(NonLoopback::accepts(ok));
        assert!(NonUnspecified::accepts(ok));
        assert!(NonMulticast::accepts(ok));
        assert!(HostPort::<NonLoopback>::accepts(SocketAddr::new(ok, 0)));
    }

    #[test]
    fn net_error_traits_and_display() {
        let e_lo = NetError::Loopback {
            addr: IpAddr::V4(Ipv4Addr::LOCALHOST),
        };
        let e_un = NetError::Unspecified {
            addr: IpAddr::V6(Ipv6Addr::UNSPECIFIED),
        };
        let e_mc = NetError::Multicast {
            addr: IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1)),
        };

        assert_eq!(e_lo.verified_clone(), e_lo);
        assert!(e_lo.verified_eq(&e_lo));
        assert!(e_un.verified_eq(&e_un));
        assert!(e_mc.verified_eq(&e_mc));
        assert!(!e_lo.verified_eq(&e_un));
        assert!(!e_lo.verified_eq(&e_mc));
        assert!(!e_un.verified_eq(&e_lo));
        assert!(!e_un.verified_eq(&e_mc));
        assert!(!e_mc.verified_eq(&e_lo));
        assert!(!e_mc.verified_eq(&e_un));

        assert_eq!(
            e_lo.to_string(),
            "ip address 127.0.0.1 is a loopback address"
        );
        assert_eq!(e_un.to_string(), "ip address :: is the unspecified address");
        assert_eq!(
            e_mc.to_string(),
            "ip address 224.0.0.1 is a multicast address"
        );
        assert!(e_lo.source().is_none());
    }
}
