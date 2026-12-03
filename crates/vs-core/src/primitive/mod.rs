//! Layer 1 verified primitives and unconditional pure verification engines
//! (`ARC-L1-01`–`ARC-L1-06`, `ARC-STRAT-01`).

pub mod closed_set_core;
#[cfg(any(test, verus_only))]
mod closed_set_witnesses;
pub mod collection;
#[cfg(any(test, verus_only))]
mod collection_witnesses;
pub mod duration;
pub mod float_bits;
pub mod index;
#[cfg(any(test, verus_only))]
mod index_witnesses;
pub mod map;
#[cfg(any(test, verus_only))]
mod map_witnesses;
pub mod net;
pub mod numeric;
#[cfg(any(test, verus_only))]
mod numeric_witnesses;
pub mod path;
pub mod pure_engines;

pub use closed_set_core::{ClosedSet, ClosedSetTableError, verify_table};
pub use collection::{
    AllItems, AndCollection, AnyOf, CollectionError, CollectionLenLift, Distinct, IdentityKey,
    ItemPredicate, KeyFn, LenItems, LenItemsGate, NonEmptyCollection, NonEmptyMinGate, NonEmptyVec,
    NoneOf, PushError, Sorted, SpecCollectionError, SpecPushError, StableUnderElementMap,
    UniqueByKey,
};
pub use duration::{
    DURATION_MAX_NANOS, DurationAtLeast, DurationAtMost, DurationError, DurationInRange,
    NANOS_PER_SEC, checked_duration_from_nanos, nanos_to_secs_subsec,
};
pub use index::{IndexBelow, IndexError};
pub use map::{
    AllKeys, AllMap, AllValues, LenEntries, MapError, MapKeyLift, MapLenLift, MapValLift,
    VerifiedBTreeKey,
};
pub use net::{HostPort, NetError, NetErrorModel, NonLoopback, NonMulticast, NonUnspecified};
pub use numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, Not, NotEqualTo, Numeric,
    NumericError, Positive, Within, Xor,
};
pub use path::{PathError, PathErrorModel, RelativePath};
