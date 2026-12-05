//! Layer 0 core carrier `Model`, `StableModel`, `VerifiedClone`, and scalar
//! `VerifiedEq` / `VerifiedOrd` implementations (`ARC-L0-01`, `VS-CORE-02`,
//! `VS-CORE-04`, `VS-VERUS-02`).
//!
//! Raw `f32` and `f64` intentionally omit `VerifiedEq` and `VerifiedOrd`
//! because IEEE-754 `NaN != NaN` and no total `Ord` exists; total float
//! ordering uses Layer 1 `NonNanCanonicalF64`.

use crate::kernel::traits::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
use crate::trusted_std::{IpOctets, SocketAddrModel, box_str_clone};
#[cfg(verus_only)]
use crate::trusted_std::{
    spec_duration_nanos, spec_ip_octets, spec_socket_flowinfo, spec_socket_ip, spec_socket_port,
    spec_socket_scope_id,
};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::net::{IpAddr, SocketAddr};
use core::num::NonZeroUsize;
use core::time::Duration;
use vstd::prelude::*;

macro_rules! impl_int_carrier {
    ($($ty:ty),+ $(,)?) => {
        verus! {
        $(
            impl Model for $ty {
                type M = int;

                open spec fn model(&self) -> int {
                    *self as int
                }
            }

            impl StableModel for $ty {}

            impl VerifiedClone for $ty {
                #[inline]
                fn verified_clone(&self) -> (out: Self) {
                    *self
                }
            }

            impl VerifiedEq for $ty {
                #[inline]
                fn verified_eq(&self, other: &Self) -> (eq: bool) {
                    *self == *other
                }
            }

            impl VerifiedOrd for $ty {
                open spec fn spec_lt(a: int, b: int) -> bool {
                    a < b
                }

                proof fn lemma_ord_irreflexive(a: int) {}

                proof fn lemma_ord_transitive(a: int, b: int, c: int) {}

                proof fn lemma_ord_total(a: int, b: int) {}

                #[inline]
                fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
                    if *self < *other {
                        Ordering::Less
                    } else if *self > *other {
                        Ordering::Greater
                    } else {
                        Ordering::Equal
                    }
                }
            }
        )+
        }
    };
}

impl_int_carrier!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, usize);

verus! {

// ─── NonZeroUsize ────────────────────────────────────────────────────────────
impl Model for NonZeroUsize {
    type M = int;

    open spec fn model(&self) -> int {
        self@ as int
    }
}

impl StableModel for NonZeroUsize {

}

impl VerifiedClone for NonZeroUsize {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for NonZeroUsize {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.get() == other.get()
    }
}

impl VerifiedOrd for NonZeroUsize {
    open spec fn spec_lt(a: int, b: int) -> bool {
        a < b
    }

    proof fn lemma_ord_irreflexive(a: int) {
    }

    proof fn lemma_ord_transitive(a: int, b: int, c: int) {
    }

    proof fn lemma_ord_total(a: int, b: int) {
    }

    #[expect(
        clippy::comparison_chain,
        reason = "Verus verifies explicit primitive `<` and `>` branches directly"
    )]
    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let lhs = self.get();
        let rhs = other.get();
        if lhs < rhs {
            Ordering::Less
        } else if lhs > rhs {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

// ─── Floats (Model + StableModel + VerifiedClone ONLY; no VerifiedEq/Ord) ───
impl Model for f32 {
    type M = u32;

    open spec fn model(&self) -> u32 {
        vstd::prelude::f32_to_bits(*self)
    }
}

impl StableModel for f32 {

}

impl VerifiedClone for f32 {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl Model for f64 {
    type M = u64;

    open spec fn model(&self) -> u64 {
        vstd::prelude::f64_to_bits(*self)
    }
}

impl StableModel for f64 {

}

impl VerifiedClone for f64 {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

// ─── char & bool ─────────────────────────────────────────────────────────────
impl Model for char {
    type M = Self;

    open spec fn model(&self) -> char {
        *self
    }
}

impl StableModel for char {

}

impl VerifiedClone for char {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for char {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        *self == *other
    }
}

impl VerifiedOrd for char {
    open spec fn spec_lt(a: char, b: char) -> bool {
        (a as u32) < (b as u32)
    }

    proof fn lemma_ord_irreflexive(a: char) {
    }

    proof fn lemma_ord_transitive(a: char, b: char, c: char) {
    }

    proof fn lemma_ord_total(a: char, b: char) {
    }

    #[expect(
        clippy::comparison_chain,
        reason = "Verus verifies explicit primitive `<` and `>` branches directly"
    )]
    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        if *self < *other {
            Ordering::Less
        } else if *self > *other {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

impl Model for bool {
    type M = Self;

    open spec fn model(&self) -> bool {
        *self
    }
}

impl StableModel for bool {

}

impl VerifiedClone for bool {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for bool {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        *self == *other
    }
}

impl VerifiedOrd for bool {
    open spec fn spec_lt(a: bool, b: bool) -> bool {
        !a && b
    }

    proof fn lemma_ord_irreflexive(a: bool) {
    }

    proof fn lemma_ord_transitive(a: bool, b: bool, c: bool) {
    }

    proof fn lemma_ord_total(a: bool, b: bool) {
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        match (*self, *other) {
            (false, true) => Ordering::Less,
            (true, false) => Ordering::Greater,
            (false, false) | (true, true) => Ordering::Equal,
        }
    }
}

// ─── String carriers (ordering laws land in L1-02) ──────────────────────────
impl Model for String {
    type M = Seq<char>;

    open spec fn model(&self) -> Seq<char> {
        self@
    }
}

impl StableModel for String {

}

impl VerifiedClone for String {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        self.clone()
    }
}

impl Model for &str {
    type M = Seq<char>;

    open spec fn model(&self) -> Seq<char> {
        self@
    }
}

impl StableModel for &str {

}

impl VerifiedClone for &str {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        self
    }
}

impl Model for Box<str> {
    type M = Seq<char>;

    open spec fn model(&self) -> Seq<char> {
        self@
    }
}

impl StableModel for Box<str> {

}

impl VerifiedClone for Box<str> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        box_str_clone(self)
    }
}

impl Model for Cow<'_, str> {
    type M = Seq<char>;

    open spec fn model(&self) -> Seq<char> {
        self@
    }
}

impl StableModel for Cow<'_, str> {

}

impl VerifiedClone for Cow<'_, str> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        match self {
            Cow::Borrowed(s) => Cow::Borrowed(*s),
            Cow::Owned(s) => Cow::Owned(s.verified_clone()),
        }
    }
}

// ─── Duration & Net carriers (comparison laws land in L1-04b) ───────────────
impl Model for Duration {
    type M = int;

    open spec fn model(&self) -> int {
        spec_duration_nanos(*self)
    }
}

impl StableModel for Duration {

}

impl VerifiedClone for Duration {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl Model for IpAddr {
    type M = IpOctets;

    open spec fn model(&self) -> IpOctets {
        spec_ip_octets(*self)
    }
}

impl StableModel for IpAddr {

}

impl VerifiedClone for IpAddr {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl Model for SocketAddr {
    type M = SocketAddrModel;

    open spec fn model(&self) -> SocketAddrModel {
        match spec_ip_octets(spec_socket_ip(*self)) {
            IpOctets::V4(ipv4) => SocketAddrModel::V4 { ipv4, port: spec_socket_port(*self) },
            IpOctets::V6(ipv6) => SocketAddrModel::V6 {
                ipv6,
                port: spec_socket_port(*self),
                flowinfo: spec_socket_flowinfo(*self),
                scope_id: spec_socket_scope_id(*self),
            },
        }
    }
}

impl StableModel for SocketAddr {

}

impl VerifiedClone for SocketAddr {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

// ─── Vec<T> (deep elementwise Seq<T::M>; ordering laws land in L1-03a) ──────
impl<T: Model> Model for Vec<T> {
    type M = Seq<T::M>;

    open spec fn model(&self) -> Seq<T::M> {
        Seq::new(self@.len(), |i: int| self@[i].model())
    }
}

impl<T: StableModel> StableModel for Vec<T> {

}

impl<T: VerifiedClone> VerifiedClone for Vec<T> {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariant proves 0 <= idx < self.len() on every iteration"
    )]
    fn verified_clone(&self) -> (out: Self) {
        let len = self.len();
        let mut out: Self = Self::with_capacity(len);
        let mut idx: usize = 0;
        while idx < len
            invariant
                len == self@.len(),
                0 <= idx <= len,
                out@.len() == idx,
                forall|j: int| 0 <= j < idx ==> (#[trigger] out@[j]).model() == self@[j].model(),
            decreases len - idx,
        {
            out.push(self[idx].verified_clone());
            idx += 1;
        }
        proof {
            assert(out.model() =~= self.model());
        }
        out
    }
}

// ─── BTreeMap<K, V> (deep Map<K::M, V::M>; ordering laws land in L1-03b) ────
/// Opaque deep model projection for `BTreeMap<K, V>`, mirroring
/// `vstd::std_specs::btree::btree_map_deep_view_impl`.
#[verifier::opaque]
pub open spec fn btree_map_model<K: Model, V: Model>(m: BTreeMap<K, V>) -> Map<K::M, V::M> {
    Map::new(
        m@.dom().map(|k: K| k.model()),
        |mk: K::M|
            {
                let k = choose|k: K| m@.contains_key(k) && #[trigger] k.model() == mk;
                m@[k].model()
            },
    )
}

/// Congruence lemma: equal `vstd` map views produce equal deep `Model` maps.
pub proof fn lemma_btree_map_model_eq_view<K: Model, V: Model>(
    m1: BTreeMap<K, V>,
    m2: BTreeMap<K, V>,
)
    requires
        m1@ == m2@,
    ensures
        btree_map_model(m1) == btree_map_model(m2),
{
    reveal(btree_map_model);
    assert(btree_map_model(m1) =~= btree_map_model(m2));
}

impl<K: Model, V: Model> Model for BTreeMap<K, V> {
    type M = Map<K::M, V::M>;

    open spec fn model(&self) -> Map<K::M, V::M> {
        btree_map_model(*self)
    }
}

impl<K: StableModel, V: StableModel> StableModel for BTreeMap<K, V> {

}

impl<K: VerifiedClone + Clone, V: VerifiedClone + Clone> VerifiedClone for BTreeMap<K, V> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        let out = self.clone();
        proof {
            lemma_btree_map_model_eq_view(*self, out);
        }
        out
    }
}

// ─── Option<T> ───────────────────────────────────────────────────────────────
impl<T: Model> Model for Option<T> {
    type M = Option<T::M>;

    open spec fn model(&self) -> Option<T::M> {
        match self {
            None => None,
            Some(v) => Some(v.model()),
        }
    }
}

impl<T: StableModel> StableModel for Option<T> {

}

impl<T: VerifiedClone> VerifiedClone for Option<T> {
    #[expect(
        clippy::manual_map,
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Option match directly without closure spec plumbing"
    )]
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        match self {
            None => None,
            Some(v) => Some(v.verified_clone()),
        }
    }
}

impl<T: VerifiedEq> VerifiedEq for Option<T> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (None, None) => true,
            (Some(a), Some(b)) => a.verified_eq(b),
            (None, Some(_)) | (Some(_), None) => false,
        }
    }
}

impl<T: VerifiedOrd> VerifiedOrd for Option<T> {
    open spec fn spec_lt(a: Option<T::M>, b: Option<T::M>) -> bool {
        match (a, b) {
            (None, Some(_)) => true,
            (Some(x), Some(y)) => T::spec_lt(x, y),
            _ => false,
        }
    }

    proof fn lemma_ord_irreflexive(a: Option<T::M>) {
        if let Some(x) = a {
            T::lemma_ord_irreflexive(x);
        }
    }

    proof fn lemma_ord_transitive(a: Option<T::M>, b: Option<T::M>, c: Option<T::M>) {
        match (a, b, c) {
            (Some(x), Some(y), Some(z)) => T::lemma_ord_transitive(x, y, z),
            _ => {},
        }
    }

    proof fn lemma_ord_total(a: Option<T::M>, b: Option<T::M>) {
        match (a, b) {
            (Some(x), Some(y)) => T::lemma_ord_total(x, y),
            _ => {},
        }
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        match (self, other) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(a), Some(b)) => a.verified_cmp(b),
        }
    }
}

} // verus!

// ─── Tuples (arity 2..=8) with lexicographical VerifiedOrd ───────────────────
#[cfg(verus_only)]
#[allow(
    unused_macros,
    reason = "expanded inside spec fn bodies erased in Verus's rustc pass"
)]
macro_rules! tuple_spec_lt {
    ($a:ident, $b:ident; ($T:ident : $idx:tt)) => {
        $T::spec_lt($a.$idx, $b.$idx)
    };
    ($a:ident, $b:ident; ($T:ident : $idx:tt), $(($Rest:ident : $ridx:tt)),+) => {
        $T::spec_lt($a.$idx, $b.$idx)
            || (vstd::prelude::equal($a.$idx, $b.$idx)
                && tuple_spec_lt!($a, $b; $(($Rest : $ridx)),+))
    };
}

macro_rules! tuple_cmp_exec {
    ($self:ident, $other:ident; ($idx:tt)) => {
        $self.$idx.verified_cmp(&$other.$idx)
    };
    ($self:ident, $other:ident; ($idx:tt), $(($ridx:tt)),+) => {
        match $self.$idx.verified_cmp(&$other.$idx) {
            Ordering::Equal => tuple_cmp_exec!($self, $other; $(($ridx)),+),
            non_eq => non_eq,
        }
    };
}

macro_rules! tuple_eq_exec {
    ($self:ident, $other:ident; ($idx:tt)) => {
        $self.$idx.verified_eq(&$other.$idx)
    };
    ($self:ident, $other:ident; ($idx:tt), $(($ridx:tt)),+) => {
        $self.$idx.verified_eq(&$other.$idx) && tuple_eq_exec!($self, $other; $(($ridx)),+)
    };
}

macro_rules! impl_tuple_carrier {
    ($(($T:ident : $idx:tt)),+ $(,)?) => {
        verus! {
        impl<$($T: Model),+> Model for ($($T,)+) {
            type M = ($($T::M,)+);

            open spec fn model(&self) -> Self::M {
                ($(self.$idx.model(),)+)
            }
        }

        impl<$($T: StableModel),+> StableModel for ($($T,)+) {}

        impl<$($T: VerifiedClone),+> VerifiedClone for ($($T,)+) {
            #[inline]
            fn verified_clone(&self) -> (out: Self) {
                ($(self.$idx.verified_clone(),)+)
            }
        }

        impl<$($T: VerifiedEq),+> VerifiedEq for ($($T,)+) {
            #[inline]
            fn verified_eq(&self, other: &Self) -> (eq: bool) {
                tuple_eq_exec!(self, other; $(($idx)),+)
            }
        }

        impl<$($T: VerifiedOrd),+> VerifiedOrd for ($($T,)+) {
            open spec fn spec_lt(a: Self::M, b: Self::M) -> bool {
                tuple_spec_lt!(a, b; $(($T : $idx)),+)
            }

            proof fn lemma_ord_irreflexive(a: Self::M) {
                $(
                    $T::lemma_ord_irreflexive(a.$idx);
                )+
            }

            proof fn lemma_ord_transitive(a: Self::M, b: Self::M, c: Self::M) {
                $(
                    if $T::spec_lt(a.$idx, b.$idx) && $T::spec_lt(b.$idx, c.$idx) {
                        $T::lemma_ord_transitive(a.$idx, b.$idx, c.$idx);
                    }
                )+
            }

            proof fn lemma_ord_total(a: Self::M, b: Self::M) {
                $(
                    $T::lemma_ord_total(a.$idx, b.$idx);
                )+
            }

            #[inline]
            fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
                tuple_cmp_exec!(self, other; $(($idx)),+)
            }
        }
        }
    };
}

impl_tuple_carrier!((T0: 0), (T1: 1));
impl_tuple_carrier!((T0: 0), (T1: 1), (T2: 2));
impl_tuple_carrier!((T0: 0), (T1: 1), (T2: 2), (T3: 3));
impl_tuple_carrier!((T0: 0), (T1: 1), (T2: 2), (T3: 3), (T4: 4));
impl_tuple_carrier!((T0: 0), (T1: 1), (T2: 2), (T3: 3), (T4: 4), (T5: 5));
impl_tuple_carrier!((T0: 0), (T1: 1), (T2: 2), (T3: 3), (T4: 4), (T5: 5), (T6: 6));
impl_tuple_carrier!((T0: 0), (T1: 1), (T2: 2), (T3: 3), (T4: 4), (T5: 5), (T6: 6), (T7: 7));
#[cfg(test)]
mod tests {
    use alloc::borrow::Cow;
    use alloc::boxed::Box;
    use alloc::collections::BTreeMap;
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::cmp::Ordering;
    use core::net::{IpAddr, Ipv4Addr, SocketAddr, SocketAddrV4};
    use core::num::NonZeroUsize;
    use core::time::Duration;

    use crate::kernel::traits::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn assert_model_stable_clone<T: Model + StableModel + VerifiedClone>() {}

    fn check_ordered_pair<T: VerifiedClone + VerifiedOrd + core::fmt::Debug + PartialEq>(
        lo: &T,
        hi: &T,
    ) {
        assert_eq!(&lo.verified_clone(), lo);
        assert!(lo.verified_eq(lo));
        assert!(!lo.verified_eq(hi));
        assert_eq!(lo.verified_cmp(hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(lo), Ordering::Greater);
        assert_eq!(lo.verified_cmp(lo), Ordering::Equal);
    }

    fn check_tuple_variants<T: VerifiedClone + VerifiedOrd + core::fmt::Debug + PartialEq>(
        base: &T,
        greater_variants: &[T],
    ) {
        assert_eq!(&base.verified_clone(), base);
        assert!(base.verified_eq(base));
        assert_eq!(base.verified_cmp(base), Ordering::Equal);
        for other in greater_variants {
            assert!(!base.verified_eq(other));
            assert_eq!(base.verified_cmp(other), Ordering::Less);
        }
    }

    #[test]
    fn signed_and_unsigned_integer_carriers() {
        check_ordered_pair(&(-1_i8), &1_i8);
        check_ordered_pair(&(-2_i16), &2_i16);
        check_ordered_pair(&(-3_i32), &3_i32);
        check_ordered_pair(&(-4_i64), &4_i64);
        check_ordered_pair(&(-5_i128), &5_i128);
        check_ordered_pair(&(-6_isize), &6_isize);
        check_ordered_pair(&1_u8, &2_u8);
        check_ordered_pair(&1_u16, &2_u16);
        check_ordered_pair(&1_u32, &2_u32);
        check_ordered_pair(&1_u64, &2_u64);
        check_ordered_pair(&1_usize, &2_usize);

        let nz1 = NonZeroUsize::new(1).expect("1 is nonzero");
        let nz2 = NonZeroUsize::new(2).expect("2 is nonzero");
        check_ordered_pair(&nz1, &nz2);
    }

    #[test]
    fn float_char_and_bool_carriers() {
        assert_model_stable_clone::<f32>();
        assert_model_stable_clone::<f64>();
        assert_eq!(1.5_f32.verified_clone().to_bits(), 1.5_f32.to_bits());
        assert_eq!((-0.0_f64).verified_clone().to_bits(), (-0.0_f64).to_bits());

        check_ordered_pair(&'a', &'b');
        check_ordered_pair(&false, &true);
        assert_eq!(true.verified_cmp(&true), Ordering::Equal);
    }

    #[test]
    fn string_duration_net_and_container_carriers() {
        let owned = String::from("hello");
        assert_eq!(owned.verified_clone(), "hello");
        let borrowed: &str = "world";
        assert_eq!(borrowed.verified_clone(), "world");
        let boxed: Box<str> = Box::from("boxed");
        assert_eq!(boxed.verified_clone(), boxed);
        let cow_b: Cow<'_, str> = Cow::Borrowed("borrowed");
        assert_eq!(cow_b.verified_clone(), Cow::Borrowed("borrowed"));
        let cow_o: Cow<'_, str> = Cow::Owned(String::from("owned"));
        assert_eq!(
            cow_o.verified_clone(),
            Cow::<str>::Owned(String::from("owned"))
        );

        let dur = Duration::new(3, 500);
        assert_eq!(dur.verified_clone(), dur);
        let ip = IpAddr::V4(Ipv4Addr::LOCALHOST);
        assert_eq!(ip.verified_clone(), ip);
        let sock = SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 8080));
        assert_eq!(sock.verified_clone(), sock);

        let items: Vec<u32> = vec![1, 2, 3];
        assert_eq!(items.verified_clone(), items);
        let empty: Vec<u32> = Vec::new();
        assert_eq!(empty.verified_clone(), empty);

        let mut map = BTreeMap::new();
        map.insert(1_u32, String::from("one"));
        assert_eq!(map.verified_clone(), map);
    }

    #[test]
    fn option_carrier_clone_eq_and_ord() {
        let none: Option<u32> = None;
        let one: Option<u32> = Some(1);
        let two: Option<u32> = Some(2);

        assert_eq!(none.verified_clone(), None);
        assert_eq!(one.verified_clone(), Some(1));

        assert!(none.verified_eq(&none));
        assert!(one.verified_eq(&one));
        assert!(!one.verified_eq(&two));
        assert!(!none.verified_eq(&one));
        assert!(!one.verified_eq(&none));

        assert_eq!(none.verified_cmp(&none), Ordering::Equal);
        assert_eq!(none.verified_cmp(&one), Ordering::Less);
        assert_eq!(one.verified_cmp(&none), Ordering::Greater);
        assert_eq!(one.verified_cmp(&two), Ordering::Less);
        assert_eq!(two.verified_cmp(&one), Ordering::Greater);
        assert_eq!(one.verified_cmp(&one), Ordering::Equal);
    }

    #[test]
    fn tuple_carriers_2_through_5() {
        check_tuple_variants(&(1_u8, 1_u8), &[(2, 1), (1, 2)]);
        check_tuple_variants(&(1_u8, 1_u8, 1_u8), &[(2, 1, 1), (1, 2, 1), (1, 1, 2)]);
        check_tuple_variants(
            &(1_u8, 1_u8, 1_u8, 1_u8),
            &[(2, 1, 1, 1), (1, 2, 1, 1), (1, 1, 2, 1), (1, 1, 1, 2)],
        );
        check_tuple_variants(
            &(1_u8, 1_u8, 1_u8, 1_u8, 1_u8),
            &[
                (2, 1, 1, 1, 1),
                (1, 2, 1, 1, 1),
                (1, 1, 2, 1, 1),
                (1, 1, 1, 2, 1),
                (1, 1, 1, 1, 2),
            ],
        );
    }

    #[test]
    fn tuple_carriers_6_through_8() {
        check_tuple_variants(
            &(1_u8, 1_u8, 1_u8, 1_u8, 1_u8, 1_u8),
            &[
                (2, 1, 1, 1, 1, 1),
                (1, 2, 1, 1, 1, 1),
                (1, 1, 2, 1, 1, 1),
                (1, 1, 1, 2, 1, 1),
                (1, 1, 1, 1, 2, 1),
                (1, 1, 1, 1, 1, 2),
            ],
        );
        check_tuple_variants(
            &(1_u8, 1_u8, 1_u8, 1_u8, 1_u8, 1_u8, 1_u8),
            &[
                (2, 1, 1, 1, 1, 1, 1),
                (1, 2, 1, 1, 1, 1, 1),
                (1, 1, 2, 1, 1, 1, 1),
                (1, 1, 1, 2, 1, 1, 1),
                (1, 1, 1, 1, 2, 1, 1),
                (1, 1, 1, 1, 1, 2, 1),
                (1, 1, 1, 1, 1, 1, 2),
            ],
        );
        check_tuple_variants(
            &(1_u8, 1_u8, 1_u8, 1_u8, 1_u8, 1_u8, 1_u8, 1_u8),
            &[
                (2, 1, 1, 1, 1, 1, 1, 1),
                (1, 2, 1, 1, 1, 1, 1, 1),
                (1, 1, 2, 1, 1, 1, 1, 1),
                (1, 1, 1, 2, 1, 1, 1, 1),
                (1, 1, 1, 1, 2, 1, 1, 1),
                (1, 1, 1, 1, 1, 2, 1, 1),
                (1, 1, 1, 1, 1, 1, 2, 1),
                (1, 1, 1, 1, 1, 1, 1, 2),
            ],
        );
    }
}
