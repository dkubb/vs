//! Layer 0 verified microkernel (`ARC-L0-01`, `ARC-L0-02`).

pub mod laws;
#[cfg(any(test, verus_only))]
mod laws_witnesses;
pub(crate) mod sealed;
pub mod traits;

pub use laws::{Implies, PureFilter, Rejected, VerifiedErrorMapper, unwrap_proved_some};
pub use traits::{
    Check, Filter, Model, Opaque, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq,
    VerifiedOrd,
};
