//! Foundation TCB (`ARC-L0-01`): minimal audited Verus/stdlib bridges.
//!
//! Every `#[verifier::external_body]`, `uninterp`, and
//! `#[verifier::external_type_specification]` item in this module is
//! explicitly enumerated in `docs/verification.md` (`VS-TCB-01`).
//! No other Layer 0–3 module may use those directives (enforced by the
//! `verus_syn` AST audit in `scripts/verify`).
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, TryReserveError};
use alloc::vec::Vec;
#[cfg(verus_only)]
use core::cmp::Ordering;
#[cfg(verus_only)]
use core::convert::Infallible;
use core::marker::PhantomData;
use core::net::{IpAddr, SocketAddr};
#[cfg(verus_only)]
use core::net::{Ipv4Addr, Ipv6Addr, SocketAddrV4, SocketAddrV6};
use core::time::Duration;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::cmp::OrdSpec;

verus! {

pub(crate) mod sealed {
    pub trait GateSealed {

    }

}

/// Zero-sized, variance-neutral rule marker (`VS-CORE-03`).
///
/// Wraps `PhantomData<fn() -> R>` behind `#[repr(transparent)]` so
/// `Refined<T, R>` inherits `T`'s exact layout, alignment, niches,
/// drop-check, and auto-traits (`Send`/`Sync`/`Unpin`) without asking Verus
/// to encode `fn() -> R` directly in a datatype.
#[verifier::external_body]
#[verifier::reject_recursive_types(R)]
#[repr(transparent)]
pub(crate) struct RuleMarker<R>(PhantomData<fn () -> R>);

impl<R> RuleMarker<R> {
    /// Construct the zero-sized marker.
    #[verifier::external_body]
    #[inline]
    pub(crate) const fn new() -> Self {
        Self(PhantomData)
    }
}

impl<R> Clone for RuleMarker<R> {
    #[verifier::external_body]
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<R> Copy for RuleMarker<R> {

}

/// Unit-type uniqueness for `RuleMarker<R>`: `RuleMarker<R>` wraps only
/// `PhantomData<fn() -> R>` (a single-inhabitant zero-sized type), so all
/// instances are equal (`ARC-L0-01`, `ARC-L1-03`).
///
/// Restores the singleton property that `vstd::std_specs::core::ExPhantomData`
/// has natively, which is hidden from Verus only because `RuleMarker<R>` must
/// be `#[verifier::external_body]` to encapsulate `fn() -> R`.
#[verifier::external_body]
pub(crate) proof fn lemma_rule_marker_unique<R>(a: RuleMarker<R>, b: RuleMarker<R>)
    ensures
        a == b,
{
}

/// Sealed compile-time validation gate bridging `const { G::VALID }`
/// (enforced at monomorphisation in ordinary Rust) to `G::gate_wf()`
/// (verified by Z3 under Verus).
///
/// Sealed via `sealed::GateSealed` so no downstream crate can forge a gate
/// with `VALID = ()` and `gate_wf() = false`.
pub trait Gate: sealed::GateSealed {
    /// Compile-time assertion forced at monomorphisation.
    const VALID: ();

    /// Logical condition guaranteed when `VALID` succeeds.
    spec fn gate_wf() -> bool;
}

/// Trivial library-owned gate for unconditional edges (`gate_wf() == true`).
pub struct AlwaysValidGate;

impl sealed::GateSealed for AlwaysValidGate {

}

impl Gate for AlwaysValidGate {
    #[verifier::external_body]
    const VALID: () = ();

    open spec fn gate_wf() -> bool {
        true
    }
}

/// Force `G::VALID` at compile time and expose `G::gate_wf()` to Verus.
#[verifier::external_body]
#[inline]
pub(crate) const fn force_gate<G: Gate>()
    ensures
        G::gate_wf(),
{
    const { G::VALID }
}

/// Uninterpreted logical capacity of a `Vec<T>`, used solely by
/// [`vec_try_reserve`] and [`vec_push_within_capacity`].
pub uninterp spec fn spec_capacity<T>(v: &Vec<T>) -> nat;

/// Fallible, unwind-safe capacity reservation preserving `v@` on both `Ok`
/// and `Err`, and establishing spare capacity on `Ok`.
#[verifier::external_body]
pub(crate) fn vec_try_reserve<T>(v: &mut Vec<T>, additional: usize) -> (res: Result<
    (),
    TryReserveError,
>)
    ensures
        final(v)@ == old(v)@,
        res.is_ok() ==> spec_capacity(final(v)) >= old(v)@.len() + additional,
    no_unwind
{
    v.try_reserve(additional)
}

/// Unwind-safe push into pre-reserved spare capacity, preserving
/// `spec_capacity` across loops.
#[verifier::external_body]
pub(crate) fn vec_push_within_capacity<T>(v: &mut Vec<T>, item: T)
    requires
        spec_capacity(old(v)) >= old(v)@.len() + 1,
    ensures
        final(v)@ == old(v)@.push(item),
        spec_capacity(final(v)) >= spec_capacity(old(v)),
    no_unwind
{
    v.push(item);
}

// ─── Duration projections (vstd already supplies ExDuration) ─────────
/// Uninterpreted whole-second projection of `core::time::Duration`.
pub uninterp spec fn spec_duration_secs(d: Duration) -> u64;

/// Uninterpreted sub-second nanosecond projection of `core::time::Duration`.
pub uninterp spec fn spec_duration_subsec_nanos(d: Duration) -> u32;

/// Total nanoseconds of a `Duration` in mathematical integers.
pub open spec fn spec_duration_nanos(d: Duration) -> int {
    (spec_duration_secs(d) as int) * 1_000_000_000 + (spec_duration_subsec_nanos(d) as int)
}

/// Read whole seconds from a `Duration`.
#[verifier::external_body]
#[inline]
pub(crate) const fn duration_as_secs(d: Duration) -> (secs: u64)
    ensures
        secs == spec_duration_secs(d),
{
    d.as_secs()
}

/// Read sub-second nanoseconds (`< 1_000_000_000`) from a `Duration`.
#[verifier::external_body]
#[inline]
pub(crate) const fn duration_subsec_nanos(d: Duration) -> (nanos: u32)
    ensures
        nanos == spec_duration_subsec_nanos(d),
        nanos < 1_000_000_000,
{
    d.subsec_nanos()
}

/// Construct a `Duration` from whole seconds and normalized sub-second nanoseconds.
#[verifier::external_body]
#[inline]
pub(crate) const fn duration_new(secs: u64, nanos: u32) -> (out: Duration)
    requires
        nanos < 1_000_000_000,
    ensures
        spec_duration_secs(out) == secs,
        spec_duration_subsec_nanos(out) == nanos,
{
    Duration::new(secs, nanos)
}

// ─── Network type specifications and octet/port projections ─────────
/// Verus external type specification for `core::net::Ipv4Addr`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIpv4Addr(Ipv4Addr);

/// Verus external type specification for `core::net::Ipv6Addr`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIpv6Addr(Ipv6Addr);

/// Verus external type specification for `core::net::IpAddr`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIpAddr(IpAddr);

/// Verus external type specification for `core::net::SocketAddrV4`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSocketAddrV4(SocketAddrV4);

/// Verus external type specification for `core::net::SocketAddrV6`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSocketAddrV6(SocketAddrV6);

/// Verus external type specification for `core::net::SocketAddr`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSocketAddr(SocketAddr);

/// Logical octet representation of an IP address (IPv4 or IPv6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IpOctets {
    /// Four IPv4 octets.
    V4([u8; 4]),
    /// Sixteen IPv6 octets.
    V6([u8; 16]),
}

/// Exact logical model of a `core::net::SocketAddr` (IPv4 or IPv6).
///
/// Mirrors `core::net::SocketAddr` 1:1 (`V4(ip, port)` and
/// `V6(ip, port, flowinfo, scope_id)`) so IPv4 addresses cannot carry
/// spurious `flowinfo`/`scope_id` fields in specification state and
/// `VerifiedEq`/`VerifiedOrd` agree exactly with Rust's `PartialEq`/`Ord`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SocketAddrModel {
    /// An IPv4 socket address (`ipv4`, `port`).
    V4 {
        /// Four IPv4 octets.
        ipv4: [u8; 4],
        /// 16-bit port number.
        port: u16,
    },
    /// An IPv6 socket address (`ipv6`, `port`, `flowinfo`, `scope_id`).
    V6 {
        /// Sixteen IPv6 octets.
        ipv6: [u8; 16],
        /// 16-bit port number.
        port: u16,
        /// IPv6 flow information (traffic class and flow label).
        flowinfo: u32,
        /// IPv6 scope identifier.
        scope_id: u32,
    },
}

impl SocketAddrModel {
    /// Extract the IP address octets from a [`SocketAddrModel`].
    pub open spec fn ip_octets(self) -> IpOctets {
        match self {
            Self::V4 { ipv4, port: _ } => IpOctets::V4(ipv4),
            Self::V6 { ipv6, port: _, flowinfo: _, scope_id: _ } => IpOctets::V6(ipv6),
        }
    }
}

/// Uninterpreted logical projection of an `IpAddr` to its octets.
pub uninterp spec fn spec_ip_octets(addr: IpAddr) -> IpOctets;

/// Uninterpreted IP projection of a `SocketAddr`.
pub uninterp spec fn spec_socket_ip(addr: SocketAddr) -> IpAddr;

/// Uninterpreted port projection of a `SocketAddr`.
pub uninterp spec fn spec_socket_port(addr: SocketAddr) -> u16;

/// Uninterpreted IPv6 flow information projection of a `SocketAddr`
/// (`0` for `SocketAddr::V4`, `v6.flowinfo()` for `SocketAddr::V6`).
pub uninterp spec fn spec_socket_flowinfo(addr: SocketAddr) -> u32;

/// Uninterpreted IPv6 scope identifier projection of a `SocketAddr`
/// (`0` for `SocketAddr::V4`, `v6.scope_id()` for `SocketAddr::V6`).
pub uninterp spec fn spec_socket_scope_id(addr: SocketAddr) -> u32;

/// Extract the exact IPv4 or IPv6 octets from an `IpAddr`.
#[verifier::external_body]
#[inline]
pub(crate) const fn ip_to_octets(addr: IpAddr) -> (octets: IpOctets)
    ensures
        octets == spec_ip_octets(addr),
{
    match addr {
        IpAddr::V4(v4) => IpOctets::V4(v4.octets()),
        IpAddr::V6(v6) => IpOctets::V6(v6.octets()),
    }
}

/// Extract the IP address from a `SocketAddr`.
#[verifier::external_body]
#[inline]
pub(crate) const fn socket_addr_ip(addr: SocketAddr) -> (ip: IpAddr)
    ensures
        ip == spec_socket_ip(addr),
{
    addr.ip()
}

/// Extract the port number from a `SocketAddr`.
#[verifier::external_body]
#[inline]
pub(crate) const fn socket_addr_port(addr: SocketAddr) -> (port: u16)
    ensures
        port == spec_socket_port(addr),
{
    addr.port()
}

/// Extract the IPv6 flow information from a `SocketAddr` (`0` for IPv4).
#[verifier::external_body]
#[inline]
pub(crate) const fn socket_addr_flowinfo(addr: SocketAddr) -> (flowinfo: u32)
    ensures
        flowinfo == spec_socket_flowinfo(addr),
{
    match addr {
        SocketAddr::V4(_) => 0,
        SocketAddr::V6(v6) => v6.flowinfo(),
    }
}

/// Extract the IPv6 scope identifier from a `SocketAddr` (`0` for IPv4).
#[verifier::external_body]
#[inline]
pub(crate) const fn socket_addr_scope_id(addr: SocketAddr) -> (scope_id: u32)
    ensures
        scope_id == spec_socket_scope_id(addr),
{
    match addr {
        SocketAddr::V4(_) => 0,
        SocketAddr::V6(v6) => v6.scope_id(),
    }
}

// ─── Bit-level f64 projections (linked to vstd::prelude::f64_to_bits) ─
/// Reinterpret an `f64` as its IEEE-754 `u64` bit pattern.
#[verifier::external_body]
#[inline]
pub(crate) const fn f64_to_bits_exec(value: f64) -> (bits: u64)
    ensures
        bits == vstd::prelude::f64_to_bits(value),
{
    value.to_bits()
}

/// Reconstruct an `f64` from its IEEE-754 `u64` bit pattern.
#[verifier::external_body]
#[inline]
pub(crate) const fn f64_from_bits_exec(bits: u64) -> (value: f64)
    ensures
        vstd::prelude::f64_to_bits(value) == bits,
{
    f64::from_bits(bits)
}

/// Clone a `Box<str>` while preserving its character sequence view (`L0-04`).
///
/// `vstd`'s `Box<T>::clone` spec requires `T: Sized`, so `Box<str>` cloning
/// needs this minimal audited bridge.
#[expect(
    clippy::borrowed_box,
    reason = "Verus preserves Box<str>@ directly without needing Deref<Target = str>"
)]
#[verifier::external_body]
#[inline]
pub(crate) fn box_str_clone(value: &Box<str>) -> (out: Box<str>)
    ensures
        out@ == value@,
{
    value.clone()
}

/// Borrow a `Box<str>` as `&str` while preserving its character sequence view
/// (`L1-02`).
///
/// `vstd` does not provide a `Deref<Target = str>` specification for
/// `Box<str>`, so borrowing `&Box<str>` as `&str` uses this minimal audited
/// bridge.
#[expect(
    clippy::borrowed_box,
    reason = "Verus preserves Box<str>@ directly without needing Deref<Target = str>"
)]
#[verifier::external_body]
#[inline]
pub(crate) fn box_str_as_str(value: &Box<str>) -> (out: &str)
    ensures
        out@ == value@,
{
    value.as_ref()
}

/// Convert an owned `String` into `Box<str>` while preserving its character
/// sequence view (`L1-02`).
///
/// `vstd` does not provide a specification for `String::into_boxed_str`, so
/// constructing canonicalised `Box<str>` values uses this minimal audited
/// bridge.
#[verifier::external_body]
#[inline]
pub(crate) fn string_into_boxed_str(value: alloc::string::String) -> (out: Box<str>)
    ensures
        out@ == value@,
{
    value.into_boxed_str()
}

/// Convert a `u32` code point into a Unicode scalar `char` (`ARC-L0-01`, `ARC-L2-01`).
///
/// `vstd = 0.0.0-2026-11-01-0251` provides no `assume_specification` for
/// `char::from_u32` (nor `char::try_from` or safe `core::str::from_utf8`), and
/// `vs-core` forbids `unsafe` (`str::from_utf8_unchecked`). Keeping this bridge
/// total (`Option<char>`) forces every caller to discharge
/// `vstd::utf8::is_scalar(code)` outside the TCB.
#[verifier::external_body]
#[inline]
pub(crate) const fn char_from_u32(code: u32) -> (out: Option<char>)
    ensures
        match out {
            Some(c) => vstd::utf8::is_scalar(code) && (c as u32) == code,
            None => !vstd::utf8::is_scalar(code),
        },
{
    char::from_u32(code)
}

/// Remove and return the entry with the smallest key from a `BTreeMap<K, V>`
/// without requiring `K: Clone` or `V: Clone` (`SPIKE-04`, `ARC-L1-03`).
///
/// Pinned `vstd` (`0.0.0-2026-11-01-0251`) omits specifications for
/// `BTreeMap::into_iter` and `BTreeMap::pop_first`, while its `CursorMut`
/// specs target unstable `btree_cursors`. This 1-line bridge delegates to
/// stable `BTreeMap::pop_first` (Rust `1.66.0`) with zero auxiliary allocation
/// and conditions its postcondition on `vstd::laws_cmp::obeys_cmp::<K>()`
/// identically to `vstd::std_specs::btree`.
#[verifier::external_body]
#[inline]
pub(crate) fn btree_map_pop_first<K: Ord, V>(map: &mut BTreeMap<K, V>) -> (res: Option<(K, V)>)
    ensures
        vstd::laws_cmp::obeys_cmp::<K>() ==> match res {
            None => {
                &&& old(map)@ == Map::<K, V>::empty()
                &&& final(map)@ == Map::<K, V>::empty()
            },
            Some((k, v)) => {
                &&& old(map)@.contains_key(k)
                &&& old(map)@[k] == v
                &&& final(map)@ == old(map)@.remove(k)
                &&& forall|other: K| #[trigger]
                    final(map)@.contains_key(other) ==> k.cmp_spec(&other) == Ordering::Less
            },
        },
{
    map.pop_first()
}

/// Empty-type elimination for Rust's uninhabited `core::convert::Infallible`
/// (`ARC-L1-05`).
///
/// `vstd::std_specs::control_flow::ExInfallible` declares `Infallible` as
/// `#[verifier::external_body]`, hiding its zero-variant enum definition from
/// Verus. This ghost-only lemma restores `Infallible`'s uninhabitedness with
/// zero runtime code.
#[verifier::external_body]
pub(crate) proof fn lemma_infallible_absurd(_never: core::convert::Infallible)
    ensures
        false,
{
}

/// Extensionality for `BTreeMap<K, V>` in Verus's abstract model (`ARC-L1-03`).
///
/// `vstd::std_specs::btree::ExBTreeMap` is `#[verifier::external_body]` with
/// no observer beyond `m@` (unlike `Vec`, `BTreeMap` exposes no `capacity()`
/// or raw-buffer API). When `K` obeys `obeys_cmp` and `obeys_concrete_eq`,
/// two maps with identical logical views `a@ == b@` are observationally
/// indistinguishable across every safe Rust and `vstd` operation.
#[verifier::external_body]
pub(crate) proof fn lemma_btree_map_ext_eq<K: Ord, V>(a: BTreeMap<K, V>, b: BTreeMap<K, V>)
    requires
        vstd::laws_cmp::obeys_cmp::<K>(),
        vstd::laws_eq::obeys_concrete_eq::<K>(),
        a@ == b@,
    ensures
        a == b,
{
}

/// Eliminate an uninhabited [`core::convert::Infallible`] value (`ARC-L1-05`).
///
/// `vstd` models `Infallible` as an opaque `external_body` type and Verus does
/// not currently support zero-arm `match` expressions, so error-lift markers
/// such as `CollectionLenLift` route uninhabited arms through this single
/// audited bridge under `cfg(verus_only)`.
#[cfg(verus_only)]
#[verifier::external_body]
#[inline]
pub(crate) const fn absurd_infallible<T>(never: Infallible) -> (out: T)
    ensures
        false,
    no_unwind
{
    elim_infallible(never)
}

} // verus!

#[cfg(verus_only)]
#[inline]
const fn elim_infallible<T>(never: core::convert::Infallible) -> T {
    match never {}
}
#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;
    use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
    use core::time::Duration;

    use super::{
        AlwaysValidGate, IpOctets, RuleMarker, box_str_as_str, btree_map_pop_first, char_from_u32,
        duration_as_secs, duration_new, duration_subsec_nanos, f64_from_bits_exec,
        f64_to_bits_exec, force_gate, ip_to_octets, socket_addr_flowinfo, socket_addr_ip,
        socket_addr_port, socket_addr_scope_id, string_into_boxed_str, vec_push_within_capacity,
        vec_try_reserve,
    };

    #[test]
    fn rule_marker_is_zero_sized_and_copy() {
        let marker: RuleMarker<u8> = RuleMarker::new();
        let copied = marker;
        #[expect(
            clippy::clone_on_copy,
            reason = "explicitly testing Clone impl on Copy RuleMarker"
        )]
        let cloned = Clone::clone(&copied);
        assert_eq!(core::mem::size_of_val(&cloned), 0);
    }

    #[test]
    fn force_gate_accepts_always_valid_gate() {
        force_gate::<AlwaysValidGate>();
    }

    #[test]
    fn vec_bridges_reserve_push_and_report_oom() {
        let mut items: Vec<u32> = Vec::new();
        vec_try_reserve(&mut items, 2).expect("reserving 2 elements succeeds");
        vec_push_within_capacity(&mut items, 10);
        vec_push_within_capacity(&mut items, 20);
        assert_eq!(items, alloc::vec![10, 20]);

        let _err: alloc::collections::TryReserveError = vec_try_reserve(&mut items, usize::MAX)
            .expect_err("reserving usize::MAX elements must fail");
        assert_eq!(items, alloc::vec![10, 20]);
    }

    #[test]
    fn duration_bridges_round_trip() {
        let dur = duration_new(42, 123_456_789);
        assert_eq!(dur, Duration::new(42, 123_456_789));
        assert_eq!(duration_as_secs(dur), 42);
        assert_eq!(duration_subsec_nanos(dur), 123_456_789);
    }

    #[test]
    fn net_bridges_project_v4_v6_and_sockets() {
        let v4 = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
        let v6 = IpAddr::V6(Ipv6Addr::LOCALHOST);
        assert_eq!(ip_to_octets(v4), IpOctets::V4([10, 0, 0, 1]));
        assert_eq!(
            ip_to_octets(v6),
            IpOctets::V6([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
        );

        let sock4 = SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::new(192, 168, 1, 2), 8080));
        assert_eq!(
            socket_addr_ip(sock4),
            IpAddr::V4(Ipv4Addr::new(192, 168, 1, 2))
        );
        assert_eq!(socket_addr_port(sock4), 8080);
        assert_eq!(socket_addr_flowinfo(sock4), 0);
        assert_eq!(socket_addr_scope_id(sock4), 0);

        let sock6 = SocketAddr::V6(SocketAddrV6::new(Ipv6Addr::LOCALHOST, 443, 7, 9));
        assert_eq!(socket_addr_ip(sock6), v6);
        assert_eq!(socket_addr_port(sock6), 443);
        assert_eq!(socket_addr_flowinfo(sock6), 7);
        assert_eq!(socket_addr_scope_id(sock6), 9);
    }

    #[test]
    fn f64_bit_bridges_preserve_exact_bits() {
        let bits = f64_to_bits_exec(-0.0_f64);
        assert_eq!(bits, 0x8000_0000_0000_0000);
        let restored = f64_from_bits_exec(bits);
        assert_eq!(restored.to_bits(), bits);
    }

    #[test]
    fn char_from_u32_bridge_handles_scalars_surrogates_and_overflow() {
        assert_eq!(char_from_u32(0), Some('\0'));
        assert_eq!(char_from_u32(0x0041), Some('A'));
        assert_eq!(char_from_u32(0xD7FF), Some('\u{D7FF}'));
        assert_eq!(char_from_u32(0xD800), None);
        assert_eq!(char_from_u32(0xDFFF), None);
        assert_eq!(char_from_u32(0xE000), Some('\u{E000}'));
        assert_eq!(char_from_u32(0x10_FFFF), Some('\u{10FFFF}'));
        assert_eq!(char_from_u32(0x11_0000), None);
    }

    #[test]
    fn btree_map_pop_first_pops_smallest_entry_in_order_until_empty() {
        let mut map = BTreeMap::new();
        assert_eq!(btree_map_pop_first(&mut map), None);

        assert!(map.insert(30_i32, "c").is_none());
        assert!(map.insert(10_i32, "a").is_none());
        assert!(map.insert(20_i32, "b").is_none());

        assert_eq!(btree_map_pop_first(&mut map), Some((10, "a")));
        assert_eq!(btree_map_pop_first(&mut map), Some((20, "b")));
        assert_eq!(btree_map_pop_first(&mut map), Some((30, "c")));
        assert_eq!(btree_map_pop_first(&mut map), None);
    }

    #[test]
    fn box_str_bridges_preserve_contents() {
        let boxed = string_into_boxed_str(alloc::string::String::from("vs-box"));
        assert_eq!(box_str_as_str(&boxed), "vs-box");
    }
}
