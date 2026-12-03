//! Sealed Layer 0 supertraits (`VS-CORE-02`, `VS-API-02`, `ARC-L0-02`).
//!
//! Only `vs-core` may implement these traits, preventing downstream crates
//! from forging unverified `PureFilter` or `Implies` edges in ordinary
//! non-Verus Rust builds.

use crate::kernel::traits::{SpecRule, StableModel};
use vstd::prelude::*;

verus! {

/// Sealed supertrait for [`crate::kernel::laws::PureFilter`].
pub trait PureSealed<T: StableModel> {

}

/// Sealed supertrait across the full `(Self, T, W)` triple for
/// [`crate::kernel::laws::Implies`].
pub trait EdgeSealed<T: StableModel, W: SpecRule<T>> {

}

} // verus!
