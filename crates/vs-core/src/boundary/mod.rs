//! Layer 4 quarantined external ecosystem boundary (TCB, `ARC-L4-01`,
//! `ARC-L4-02`, `ARC-STRAT-01`, `VS-TCB-01`).
//!
//! Every external adapter in this module is explicitly quarantined in Layer 4
//! and enumerated in `docs/verification.md` §3. Lower layers (Layers 0–3) never
//! import `boundary`.

#[cfg(feature = "chrono")]
pub mod date;
#[cfg(feature = "chrono")]
pub mod datetime;
#[cfg(feature = "decimal")]
pub mod decimal;
pub mod float;
#[cfg(feature = "regex")]
pub mod pattern;
#[cfg(feature = "proptest")]
pub mod proptest;
#[cfg(feature = "serde")]
pub mod serde;
#[cfg(feature = "proptest")]
pub mod testing;
#[cfg(feature = "unicode")]
pub mod unicode;
#[cfg(feature = "url")]
pub mod url;
