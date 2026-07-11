//! IP and socket address primitive rules.
//!
//! Refinement rules over the parsed [`core::net::IpAddr`] and
//! [`core::net::SocketAddr`] carriers. Both carriers are already
//! constructive — parsing from text happened upstream (`FromStr`, a
//! deserializer, or the operating system) — so the rules here narrow
//! the address space further instead of re-validating string shape.
//!
//! Classification uses only stable `core::net` predicates
//! ([`IpAddr::is_loopback`], [`IpAddr::is_unspecified`],
//! [`IpAddr::is_multicast`]). Nightly-only classifiers such as
//! `is_global` and `is_documentation` are out of scope until they
//! stabilise.
//!
//! No [`SchemaRule`](crate::SchemaRule) impls are provided: the
//! schema vocabulary (scalar intervals, lengths, closed sets) cannot
//! express "not a loopback address" over the IP address universe,
//! and absence is the honest representation of that gap — a partial
//! or lossy schema would overstate what reflection can check.
//!
//! `core::net` is free in `no_std`, so this module is always
//! compiled and adds no dependency or Cargo feature.

use core::marker::PhantomData;
use core::net::{IpAddr, SocketAddr};

#[cfg(feature = "proptest")]
use core::net::{Ipv4Addr, Ipv6Addr};

#[cfg(feature = "proptest")]
use crate::rule::ArbitraryRule;
use crate::rule::Rule;

/// IP address is not a loopback address.
///
/// Rejects the IPv4 loopback block `127.0.0.0/8` and the IPv6
/// loopback address `::1`, via [`IpAddr::is_loopback`]. Everything
/// else — including other special-purpose ranges such as multicast
/// or link-local — is admissible; compose with the other rules in
/// this module to exclude more ranges.
///
/// # Examples
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{NetError, NonLoopback};
///
/// // Admit: a routable IPv4 address.
/// let ok: Refined<IpAddr, NonLoopback> =
///     Refined::try_new(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10))).unwrap();
/// assert_eq!(*ok.as_inner(), IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)));
///
/// // Reject: any address in `127.0.0.0/8`.
/// let err = Refined::<IpAddr, NonLoopback>::try_new(
///     IpAddr::V4(Ipv4Addr::LOCALHOST),
/// ).unwrap_err();
/// assert_eq!(err, NetError::Loopback { addr: IpAddr::V4(Ipv4Addr::LOCALHOST) });
///
/// // Reject: the IPv6 loopback `::1`.
/// let err = Refined::<IpAddr, NonLoopback>::try_new(
///     IpAddr::V6(Ipv6Addr::LOCALHOST),
/// ).unwrap_err();
/// assert_eq!(err, NetError::Loopback { addr: IpAddr::V6(Ipv6Addr::LOCALHOST) });
/// ```
pub struct NonLoopback;

/// IP address is not the unspecified ("any") address.
///
/// Rejects the IPv4 `0.0.0.0` and the IPv6 `::`, via
/// [`IpAddr::is_unspecified`]. The unspecified address is a bind
/// wildcard, not a peer you can talk to, so configuration fields
/// naming a *destination* usually want this rule.
///
/// # Examples
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{NetError, NonUnspecified};
///
/// // Admit: a concrete address.
/// let ok: Refined<IpAddr, NonUnspecified> =
///     Refined::try_new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1))).unwrap();
/// assert_eq!(*ok.as_inner(), IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)));
///
/// // Reject: the IPv4 wildcard `0.0.0.0`.
/// let err = Refined::<IpAddr, NonUnspecified>::try_new(
///     IpAddr::V4(Ipv4Addr::UNSPECIFIED),
/// ).unwrap_err();
/// assert_eq!(
///     err,
///     NetError::Unspecified { addr: IpAddr::V4(Ipv4Addr::UNSPECIFIED) },
/// );
///
/// // Reject: the IPv6 wildcard `::`.
/// let err = Refined::<IpAddr, NonUnspecified>::try_new(
///     IpAddr::V6(Ipv6Addr::UNSPECIFIED),
/// ).unwrap_err();
/// assert_eq!(
///     err,
///     NetError::Unspecified { addr: IpAddr::V6(Ipv6Addr::UNSPECIFIED) },
/// );
/// ```
pub struct NonUnspecified;

/// IP address is not a multicast address.
///
/// Rejects the IPv4 multicast block `224.0.0.0/4` and the IPv6
/// multicast block `ff00::/8`, via [`IpAddr::is_multicast`].
/// Unicast-only fields (peer addresses, upstream servers) want this
/// rule; a multicast group address would be silently meaningless
/// there.
///
/// # Examples
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{NetError, NonMulticast};
///
/// // Admit: a unicast address.
/// let ok: Refined<IpAddr, NonMulticast> =
///     Refined::try_new(IpAddr::V4(Ipv4Addr::new(203, 0, 113, 7))).unwrap();
/// assert_eq!(*ok.as_inner(), IpAddr::V4(Ipv4Addr::new(203, 0, 113, 7)));
///
/// // Reject: an IPv4 multicast group in `224.0.0.0/4`.
/// let group = IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1));
/// let err = Refined::<IpAddr, NonMulticast>::try_new(group).unwrap_err();
/// assert_eq!(err, NetError::Multicast { addr: group });
///
/// // Reject: an IPv6 multicast group in `ff00::/8`.
/// let group = IpAddr::V6(Ipv6Addr::new(0xFF02, 0, 0, 0, 0, 0, 0, 1));
/// let err = Refined::<IpAddr, NonMulticast>::try_new(group).unwrap_err();
/// assert_eq!(err, NetError::Multicast { addr: group });
/// ```
pub struct NonMulticast;

/// Socket address whose IP part satisfies the inner rule `R`.
///
/// `HostPort<R>` lifts a [`Rule<IpAddr>`] to a
/// [`Rule<SocketAddr>`]: the address part is refined by `R`, the
/// port is unconstrained, and `R`'s error is forwarded unchanged.
/// Port bounds are a separate concern — compose them via a future
/// port rule or a `record!` product over (address, port) when a
/// bounded port is part of the invariant.
///
/// The refined address is re-installed with
/// [`SocketAddr::set_ip`], which preserves the port, and preserves
/// the IPv6 flow info and scope ID whenever the address family is
/// unchanged.
///
/// # Examples
///
/// ```
/// use core::net::{IpAddr, Ipv4Addr, SocketAddr};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{HostPort, NetError, NonLoopback};
///
/// // Admit: the inner rule sees only the address; any port passes.
/// let ok: Refined<SocketAddr, HostPort<NonLoopback>> = Refined::try_new(
///     SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)), 8080),
/// ).unwrap();
/// assert_eq!(ok.as_inner().port(), 8080);
///
/// // Reject: the inner rule's error surfaces unchanged.
/// let err = Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(
///     SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 8080),
/// ).unwrap_err();
/// assert_eq!(err, NetError::Loopback { addr: IpAddr::V4(Ipv4Addr::LOCALHOST) });
/// ```
pub struct HostPort<R>(PhantomData<R>);

/// Errors common to every IP address primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

impl core::fmt::Display for NetError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::Loopback { addr } => {
                write!(f, "ip address {addr} is a loopback address")
            }
            Self::Unspecified { addr } => {
                write!(f, "ip address {addr} is the unspecified address")
            }
            Self::Multicast { addr } => {
                write!(f, "ip address {addr} is a multicast address")
            }
        }
    }
}

impl core::error::Error for NetError {}

impl Rule<IpAddr> for NonLoopback {
    type Error = NetError;

    #[inline]
    fn refine(raw: IpAddr) -> Result<IpAddr, Self::Error> {
        if raw.is_loopback() {
            return Err(NetError::Loopback { addr: raw });
        }
        Ok(raw)
    }
}

impl Rule<IpAddr> for NonUnspecified {
    type Error = NetError;

    #[inline]
    fn refine(raw: IpAddr) -> Result<IpAddr, Self::Error> {
        if raw.is_unspecified() {
            return Err(NetError::Unspecified { addr: raw });
        }
        Ok(raw)
    }
}

impl Rule<IpAddr> for NonMulticast {
    type Error = NetError;

    #[inline]
    fn refine(raw: IpAddr) -> Result<IpAddr, Self::Error> {
        if raw.is_multicast() {
            return Err(NetError::Multicast { addr: raw });
        }
        Ok(raw)
    }
}

impl<R> Rule<SocketAddr> for HostPort<R>
where
    R: Rule<IpAddr>,
{
    type Error = R::Error;

    #[inline]
    fn refine(raw: SocketAddr) -> Result<SocketAddr, Self::Error> {
        let ip = R::refine(raw.ip())?;
        // `set_ip` keeps the port, and keeps the IPv6 flow info and
        // scope ID whenever the address family is unchanged — a
        // rebuild via `SocketAddr::new` would drop both.
        let mut out = raw;
        out.set_ip(ip);
        Ok(out)
    }
}

// ─── `PureFilter` impls. ──────────────────────────────────────────

// SOUNDNESS: each rule classifies the address with a stable
// `core::net` predicate and returns the input `IpAddr` unchanged on
// acceptance — no canonicalisation.
impl crate::rule::PureFilter for NonLoopback {}
impl crate::rule::PureFilter for NonUnspecified {}
impl crate::rule::PureFilter for NonMulticast {}

// SOUNDNESS: `HostPort<R>` re-installs `R::refine`'s output address
// via `SocketAddr::set_ip` and never touches the port, so it is the
// identity exactly when `R` is — the marker propagates through the
// operand bound.
impl<R: crate::rule::PureFilter> crate::rule::PureFilter for HostPort<R> {}

// ─── Serde `DeserializeRule` impls: default parse-then-refine. ────
//
// serde's `Deserialize` impls for the `core::net` address types are
// compiled whenever the toolchain provides `core::net` — they do not
// need serde's `std` feature — so the stamps below sit behind
// whittle's own `serde` feature, the same gate every other primitive
// module uses.

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[] DeserializeRule<IpAddr> for NonLoopback
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[] DeserializeRule<IpAddr> for NonUnspecified
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[] DeserializeRule<IpAddr> for NonMulticast
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[R] DeserializeRule<SocketAddr> for HostPort<R>
    where [R: Rule<IpAddr>]
}

// ─── `ArbitraryRule` impls. ───────────────────────────────────────
//
// Every strategy is constructive: arbitrary raw octets/segments are
// remapped OUT of the rejected set instead of filtered, so no
// generated case is discarded and the density of the admissible
// space is unaffected.

#[cfg(feature = "proptest")]
fn ip_strategy(
    fixup_v4: fn([u8; 4]) -> Ipv4Addr,
    fixup_v6: fn([u16; 8]) -> Ipv6Addr,
) -> proptest::strategy::BoxedStrategy<IpAddr> {
    use proptest::strategy::Strategy as _;

    proptest::prop_oneof![
        proptest::arbitrary::any::<[u8; 4]>().prop_map(move |octets| IpAddr::V4(fixup_v4(octets))),
        proptest::arbitrary::any::<[u16; 8]>()
            .prop_map(move |segments| IpAddr::V6(fixup_v6(segments))),
    ]
    .boxed()
}

#[cfg(feature = "proptest")]
const fn non_loopback_v4(octets: [u8; 4]) -> Ipv4Addr {
    // `127.0.0.0/8` is the loopback block: remap first octet 127 to
    // 128 so the whole block is unrepresentable.
    let [a, b, c, d] = octets;
    let a = if a == 127 { 128 } else { a };
    Ipv4Addr::new(a, b, c, d)
}

#[cfg(feature = "proptest")]
fn non_loopback_v6(segments: [u16; 8]) -> Ipv6Addr {
    // `::1` is the ONLY IPv6 loopback address: nudge its last
    // segment to 2 (`::2`) when the exact loopback pattern is drawn.
    let [s0, s1, s2, s3, s4, s5, s6, s7] = segments;
    let s7 = if segments == [0, 0, 0, 0, 0, 0, 0, 1] {
        2
    } else {
        s7
    };
    Ipv6Addr::new(s0, s1, s2, s3, s4, s5, s6, s7)
}

#[cfg(feature = "proptest")]
fn non_unspecified_v4(octets: [u8; 4]) -> Ipv4Addr {
    // `0.0.0.0` is the only unspecified IPv4 address: nudge its last
    // octet to 1 (`0.0.0.1`) when the all-zero pattern is drawn.
    let [a, b, c, d] = octets;
    let d = if octets == [0, 0, 0, 0] { 1 } else { d };
    Ipv4Addr::new(a, b, c, d)
}

#[cfg(feature = "proptest")]
fn non_unspecified_v6(segments: [u16; 8]) -> Ipv6Addr {
    // `::` is the only unspecified IPv6 address: nudge its last
    // segment to 1 (`::1`) when the all-zero pattern is drawn.
    let [s0, s1, s2, s3, s4, s5, s6, s7] = segments;
    let s7 = if segments == [0, 0, 0, 0, 0, 0, 0, 0] {
        1
    } else {
        s7
    };
    Ipv6Addr::new(s0, s1, s2, s3, s4, s5, s6, s7)
}

#[cfg(feature = "proptest")]
const fn non_multicast_v4(octets: [u8; 4]) -> Ipv4Addr {
    // `224.0.0.0/4` (first octet `0b1110_xxxx`) is the multicast
    // block: clear the top bit, remapping 224..=239 to the unicast
    // range 96..=111.
    let [a, b, c, d] = octets;
    let a = if a & 0xF0 == 0xE0 { a & 0x7F } else { a };
    Ipv4Addr::new(a, b, c, d)
}

#[cfg(feature = "proptest")]
const fn non_multicast_v6(segments: [u16; 8]) -> Ipv6Addr {
    // `ff00::/8` (first octet `0xFF`) is the multicast block: clear
    // the top bit of the first segment, remapping `0xFFxx` to the
    // unicast `0x7Fxx`.
    let [s0, s1, s2, s3, s4, s5, s6, s7] = segments;
    let s0 = if s0 & 0xFF00 == 0xFF00 {
        s0 & 0x7FFF
    } else {
        s0
    };
    Ipv6Addr::new(s0, s1, s2, s3, s4, s5, s6, s7)
}

#[cfg(feature = "proptest")]
impl ArbitraryRule<IpAddr> for NonLoopback {
    type Strategy = proptest::strategy::BoxedStrategy<IpAddr>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        ip_strategy(non_loopback_v4, non_loopback_v6)
    }
}

#[cfg(feature = "proptest")]
impl ArbitraryRule<IpAddr> for NonUnspecified {
    type Strategy = proptest::strategy::BoxedStrategy<IpAddr>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        ip_strategy(non_unspecified_v4, non_unspecified_v6)
    }
}

#[cfg(feature = "proptest")]
impl ArbitraryRule<IpAddr> for NonMulticast {
    type Strategy = proptest::strategy::BoxedStrategy<IpAddr>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        ip_strategy(non_multicast_v4, non_multicast_v6)
    }
}

#[cfg(feature = "proptest")]
impl<R> ArbitraryRule<SocketAddr> for HostPort<R>
where
    R: ArbitraryRule<IpAddr>,
{
    type Strategy = proptest::strategy::BoxedStrategy<SocketAddr>;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        use proptest::strategy::Strategy as _;

        (R::arbitrary_strategy(), proptest::arbitrary::any::<u16>())
            .prop_map(|(ip, port)| SocketAddr::new(ip, port))
            .boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::ToString as _;
    use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV6};

    use super::{HostPort, NetError, NonLoopback, NonMulticast, NonUnspecified};
    use crate::rule::{Refined, Rule as _};

    // ─── `NonLoopback`. ───────────────────────────────────────────

    #[test]
    fn non_loopback_admits_routable_v4() {
        let addr = IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10));
        let r: Refined<IpAddr, NonLoopback> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn non_loopback_admits_routable_v6() {
        let addr = IpAddr::V6(Ipv6Addr::new(0x2001, 0xDB8, 0, 0, 0, 0, 0, 1));
        let r: Refined<IpAddr, NonLoopback> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn non_loopback_rejects_v4_localhost() {
        let addr = IpAddr::V4(Ipv4Addr::LOCALHOST);
        let error = Refined::<IpAddr, NonLoopback>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Loopback { addr });
    }

    #[test]
    fn non_loopback_rejects_whole_v4_block() {
        // Not just `127.0.0.1`: the entire `127.0.0.0/8` block.
        let addr = IpAddr::V4(Ipv4Addr::new(127, 255, 255, 255));
        let error = Refined::<IpAddr, NonLoopback>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Loopback { addr });
    }

    #[test]
    fn non_loopback_rejects_v6_localhost() {
        let addr = IpAddr::V6(Ipv6Addr::LOCALHOST);
        let error = Refined::<IpAddr, NonLoopback>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Loopback { addr });
    }

    // ─── `NonUnspecified`. ────────────────────────────────────────

    #[test]
    fn non_unspecified_admits_concrete_v4() {
        let addr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
        let r: Refined<IpAddr, NonUnspecified> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn non_unspecified_admits_concrete_v6() {
        // Loopback is unspecified-adjacent but concrete: admissible.
        let addr = IpAddr::V6(Ipv6Addr::LOCALHOST);
        let r: Refined<IpAddr, NonUnspecified> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn non_unspecified_rejects_v4_wildcard() {
        let addr = IpAddr::V4(Ipv4Addr::UNSPECIFIED);
        let error = Refined::<IpAddr, NonUnspecified>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Unspecified { addr });
    }

    #[test]
    fn non_unspecified_rejects_v6_wildcard() {
        let addr = IpAddr::V6(Ipv6Addr::UNSPECIFIED);
        let error = Refined::<IpAddr, NonUnspecified>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Unspecified { addr });
    }

    // ─── `NonMulticast`. ──────────────────────────────────────────

    #[test]
    fn non_multicast_admits_unicast_v4() {
        let addr = IpAddr::V4(Ipv4Addr::new(203, 0, 113, 7));
        let r: Refined<IpAddr, NonMulticast> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn non_multicast_admits_unicast_v6() {
        let addr = IpAddr::V6(Ipv6Addr::new(0x2001, 0xDB8, 0, 0, 0, 0, 0, 7));
        let r: Refined<IpAddr, NonMulticast> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn non_multicast_rejects_v4_group_at_block_start() {
        let addr = IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1));
        let error = Refined::<IpAddr, NonMulticast>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Multicast { addr });
    }

    #[test]
    fn non_multicast_rejects_v4_group_at_block_end() {
        let addr = IpAddr::V4(Ipv4Addr::new(239, 255, 255, 255));
        let error = Refined::<IpAddr, NonMulticast>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Multicast { addr });
    }

    #[test]
    fn non_multicast_rejects_v6_group() {
        let addr = IpAddr::V6(Ipv6Addr::new(0xFF02, 0, 0, 0, 0, 0, 0, 1));
        let error = Refined::<IpAddr, NonMulticast>::try_new(addr).unwrap_err();
        assert_eq!(error, NetError::Multicast { addr });
    }

    // ─── `HostPort`. ──────────────────────────────────────────────

    #[test]
    fn host_port_admits_and_preserves_port() {
        let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)), 8080);
        let r: Refined<SocketAddr, HostPort<NonLoopback>> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
        assert_eq!(r.as_inner().port(), 8080);
    }

    #[test]
    fn host_port_preserves_v6_flowinfo_and_scope_id() {
        // `set_ip` on an unchanged family keeps flow info and scope
        // ID; a `SocketAddr::new` rebuild would zero both.
        let addr = SocketAddr::V6(SocketAddrV6::new(
            Ipv6Addr::new(0xFE80, 0, 0, 0, 0, 0, 0, 1),
            443,
            7,
            9,
        ));
        let r: Refined<SocketAddr, HostPort<NonLoopback>> = Refined::try_new(addr).unwrap();
        assert_eq!(*r.as_inner(), addr);
    }

    #[test]
    fn host_port_forwards_inner_rule_error() {
        let error = Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(SocketAddr::new(
            IpAddr::V4(Ipv4Addr::LOCALHOST),
            8080,
        ))
        .unwrap_err();
        assert_eq!(
            error,
            NetError::Loopback {
                addr: IpAddr::V4(Ipv4Addr::LOCALHOST),
            },
        );
    }

    #[test]
    fn host_port_composes_with_each_ip_rule() {
        let unspecified = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 80);
        let error =
            Refined::<SocketAddr, HostPort<NonUnspecified>>::try_new(unspecified).unwrap_err();
        assert_eq!(
            error,
            NetError::Unspecified {
                addr: IpAddr::V4(Ipv4Addr::UNSPECIFIED),
            },
        );

        let multicast = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1)), 80);
        let error = Refined::<SocketAddr, HostPort<NonMulticast>>::try_new(multicast).unwrap_err();
        assert_eq!(
            error,
            NetError::Multicast {
                addr: IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1)),
            },
        );
    }

    // ─── `accepts` projections. ───────────────────────────────────

    #[test]
    fn accepts_is_true_only_for_admissible_addresses() {
        let ok = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));

        assert!(NonLoopback::accepts(ok));
        assert!(!NonLoopback::accepts(IpAddr::V4(Ipv4Addr::LOCALHOST)));

        assert!(NonUnspecified::accepts(ok));
        assert!(!NonUnspecified::accepts(IpAddr::V6(Ipv6Addr::UNSPECIFIED)));

        assert!(NonMulticast::accepts(ok));
        assert!(!NonMulticast::accepts(IpAddr::V4(Ipv4Addr::new(
            230, 1, 2, 3
        ))));

        assert!(HostPort::<NonLoopback>::accepts(SocketAddr::new(ok, 80)));
        assert!(!HostPort::<NonLoopback>::accepts(SocketAddr::new(
            IpAddr::V4(Ipv4Addr::LOCALHOST),
            80,
        )));
    }

    // ─── `Display` / `Error`. ─────────────────────────────────────

    #[test]
    fn display_formats_every_variant() {
        let addr = IpAddr::V4(Ipv4Addr::LOCALHOST);
        assert_eq!(
            NetError::Loopback { addr }.to_string(),
            "ip address 127.0.0.1 is a loopback address",
        );
        assert_eq!(
            NetError::Unspecified {
                addr: IpAddr::V6(Ipv6Addr::UNSPECIFIED),
            }
            .to_string(),
            "ip address :: is the unspecified address",
        );
        assert_eq!(
            NetError::Multicast {
                addr: IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1)),
            }
            .to_string(),
            "ip address 224.0.0.1 is a multicast address",
        );
        let dyn_err: &dyn core::error::Error = &NetError::Loopback { addr };
        assert!(dyn_err.source().is_none());
    }

    // ─── Serde: default parse-then-refine hooks. ──────────────────

    #[cfg(feature = "serde")]
    mod serde_hooks {
        use alloc::string::ToString as _;
        use core::net::{IpAddr, Ipv4Addr, SocketAddr};

        use super::super::{HostPort, NonLoopback, NonMulticast, NonUnspecified};
        use crate::rule::Refined;

        #[test]
        fn serde_admits_non_loopback_address() {
            let r: Refined<IpAddr, NonLoopback> = serde_json::from_str("\"192.168.1.10\"").unwrap();
            assert_eq!(*r.as_inner(), IpAddr::V4(Ipv4Addr::new(192, 168, 1, 10)));
        }

        #[test]
        fn serde_rejects_loopback_with_rule_error_text() {
            let direct = Refined::<IpAddr, NonLoopback>::try_new(IpAddr::V4(Ipv4Addr::LOCALHOST))
                .unwrap_err()
                .to_string();
            let message = serde_json::from_str::<Refined<IpAddr, NonLoopback>>("\"127.0.0.1\"")
                .unwrap_err()
                .to_string();
            assert!(
                message.contains(&direct),
                "serde error {message:?} must embed the rule error {direct:?}",
            );
        }

        #[test]
        fn serde_rejects_unspecified_and_multicast() {
            let unspecified = serde_json::from_str::<Refined<IpAddr, NonUnspecified>>("\"::\"")
                .unwrap_err()
                .to_string();
            assert!(unspecified.contains("is the unspecified address"));

            let multicast = serde_json::from_str::<Refined<IpAddr, NonMulticast>>("\"ff02::1\"")
                .unwrap_err()
                .to_string();
            assert!(multicast.contains("is a multicast address"));
        }

        #[test]
        fn serde_admits_host_port_socket_addr() {
            let r: Refined<SocketAddr, HostPort<NonLoopback>> =
                serde_json::from_str("\"10.0.0.1:8080\"").unwrap();
            assert_eq!(
                *r.as_inner(),
                SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 8080),
            );
        }

        #[test]
        fn serde_rejects_host_port_with_forwarded_error_text() {
            let message = serde_json::from_str::<Refined<SocketAddr, HostPort<NonLoopback>>>(
                "\"127.0.0.1:8080\"",
            )
            .unwrap_err()
            .to_string();
            assert!(message.contains("is a loopback address"));
        }
    }

    // ─── Strategy fixups: deterministic branch coverage. ──────────
    //
    // The proptests below also reach these branches, but only when
    // the RNG draws the triggering pattern (e.g. the exact `::1`
    // segment vector), which would make the 100%-coverage gate
    // flaky. Each pair of tests drives one fixup's pass-through and
    // remap branches with crafted inputs.

    #[cfg(feature = "proptest")]
    mod strategy_fixups {
        use core::net::{Ipv4Addr, Ipv6Addr};

        #[test]
        fn non_loopback_v4_passes_through_non_loopback() {
            let out = super::super::non_loopback_v4([10, 1, 2, 3]);
            assert_eq!(out, Ipv4Addr::new(10, 1, 2, 3));
        }

        #[test]
        fn non_loopback_v4_remaps_loopback_block() {
            let out = super::super::non_loopback_v4([127, 1, 2, 3]);
            assert_eq!(out, Ipv4Addr::new(128, 1, 2, 3));
        }

        #[test]
        fn non_loopback_v6_passes_through_non_loopback() {
            let out = super::super::non_loopback_v6([0, 0, 0, 0, 0, 0, 0, 2]);
            assert_eq!(out, Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 2));
        }

        #[test]
        fn non_loopback_v6_remaps_exact_loopback() {
            let out = super::super::non_loopback_v6([0, 0, 0, 0, 0, 0, 0, 1]);
            assert_eq!(out, Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 2));
        }

        #[test]
        fn non_unspecified_v4_passes_through_concrete() {
            let out = super::super::non_unspecified_v4([0, 0, 0, 9]);
            assert_eq!(out, Ipv4Addr::new(0, 0, 0, 9));
        }

        #[test]
        fn non_unspecified_v4_remaps_all_zero() {
            let out = super::super::non_unspecified_v4([0, 0, 0, 0]);
            assert_eq!(out, Ipv4Addr::new(0, 0, 0, 1));
        }

        #[test]
        fn non_unspecified_v6_passes_through_concrete() {
            let out = super::super::non_unspecified_v6([0, 0, 0, 0, 0, 0, 0, 9]);
            assert_eq!(out, Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 9));
        }

        #[test]
        fn non_unspecified_v6_remaps_all_zero() {
            let out = super::super::non_unspecified_v6([0, 0, 0, 0, 0, 0, 0, 0]);
            assert_eq!(out, Ipv6Addr::LOCALHOST);
        }

        #[test]
        fn non_multicast_v4_passes_through_unicast() {
            let out = super::super::non_multicast_v4([203, 0, 113, 7]);
            assert_eq!(out, Ipv4Addr::new(203, 0, 113, 7));
        }

        #[test]
        fn non_multicast_v4_remaps_multicast_block() {
            // Top bit cleared: 224 -> 96, 239 -> 111.
            let low = super::super::non_multicast_v4([224, 0, 0, 1]);
            assert_eq!(low, Ipv4Addr::new(96, 0, 0, 1));
            let high = super::super::non_multicast_v4([239, 255, 255, 255]);
            assert_eq!(high, Ipv4Addr::new(111, 255, 255, 255));
        }

        #[test]
        fn non_multicast_v6_passes_through_unicast() {
            let out = super::super::non_multicast_v6([0xFE80, 0, 0, 0, 0, 0, 0, 1]);
            assert_eq!(out, Ipv6Addr::new(0xFE80, 0, 0, 0, 0, 0, 0, 1));
        }

        #[test]
        fn non_multicast_v6_remaps_multicast_block() {
            // Top bit cleared: 0xFF02 -> 0x7F02.
            let out = super::super::non_multicast_v6([0xFF02, 0, 0, 0, 0, 0, 0, 1]);
            assert_eq!(out, Ipv6Addr::new(0x7F02, 0, 0, 0, 0, 0, 0, 1));
        }
    }

    proptest::proptest! {
        // ─── `ArbitraryRule` strategies emit admissible values by
        //     construction (no `prop_filter` discards). ────────────

        #[cfg(feature = "proptest")]
        #[test]
        fn arbitrary_non_loopback_is_admissible(
            r in proptest::arbitrary::any::<Refined<IpAddr, NonLoopback>>()
        ) {
            proptest::prop_assert!(!r.as_inner().is_loopback());
        }

        #[cfg(feature = "proptest")]
        #[test]
        fn arbitrary_non_unspecified_is_admissible(
            r in proptest::arbitrary::any::<Refined<IpAddr, NonUnspecified>>()
        ) {
            proptest::prop_assert!(!r.as_inner().is_unspecified());
        }

        #[cfg(feature = "proptest")]
        #[test]
        fn arbitrary_non_multicast_is_admissible(
            r in proptest::arbitrary::any::<Refined<IpAddr, NonMulticast>>()
        ) {
            proptest::prop_assert!(!r.as_inner().is_multicast());
        }

        #[cfg(feature = "proptest")]
        #[test]
        fn arbitrary_host_port_is_admissible(
            r in proptest::arbitrary::any::<
                Refined<SocketAddr, HostPort<NonLoopback>>,
            >()
        ) {
            proptest::prop_assert!(!r.as_inner().ip().is_loopback());
        }
    }
}
