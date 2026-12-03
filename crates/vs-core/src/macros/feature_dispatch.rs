//! Feature-selected helper macro dispatch for `refinement!`, `record!`, and
//! `closed_set!` (`ARC-STRAT-01`, `ARC-L3-01`, `ARC-L3-02`, `L3-00`).
//!
//! Consumer-facing macros MUST dispatch optional `serde` and `proptest` impls
//! through these `#[doc(hidden)]` helpers selected inside `vs-core`, never by
//! emitting `#[cfg(feature = "...")]` at a downstream call site (which would
//! inspect the consumer crate's own Cargo features instead of `vs-core`'s).
//!
//! Both enabled and disabled feature states currently expand as no-ops with
//! their final structured call signatures so `L3-01`..`L3-03` pass
//! `--all-features` Clippy, tests, and 4-axis coverage cleanly before
//! `L4-01` (`serde`) and `L4-02` (`proptest`) replace the enabled branches.

/// Internal helper macro emitting `serde` `Serialize`/`Deserialize` forwarding
/// when `vs-core`'s `serde` feature is enabled (no-op placeholder until `L4-01`).
#[cfg(feature = "serde")]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_serde {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {};
    (refinement $ty:ty, $inner:ty, $rule:ty, $error:ty $(,)?) => {};
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {};
    (closed_set $ty:ty $(,)?) => {};
}

/// Internal helper macro (no-op when `vs-core`'s `serde` feature is disabled).
#[cfg(not(feature = "serde"))]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_serde {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {};
    (refinement $ty:ty, $inner:ty, $rule:ty, $error:ty $(,)?) => {};
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {};
    (closed_set $ty:ty $(,)?) => {};
}

/// Internal helper macro emitting `proptest::arbitrary::Arbitrary` forwarding
/// when `vs-core`'s `proptest` feature is enabled (no-op placeholder until `L4-02`).
#[cfg(feature = "proptest")]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_proptest {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {};
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {};
    (closed_set $ty:ty $(,)?) => {};
}

/// Internal helper macro (no-op when `vs-core`'s `proptest` feature is disabled).
#[cfg(not(feature = "proptest"))]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_proptest {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {};
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {};
    (closed_set $ty:ty $(,)?) => {};
}

#[cfg(test)]
mod tests {
    struct DummyDomain;
    struct DummyRaw;
    struct DummyRule;
    struct DummyError;
    struct DummySet;

    crate::__vs_emit_serde!(refinement DummyDomain, u32, DummyRule);
    crate::__vs_emit_serde!(refinement DummyDomain, u32, DummyRule, DummyError);
    crate::__vs_emit_serde!(record DummyDomain, DummyRaw, DummyRule);
    crate::__vs_emit_serde!(closed_set DummySet);

    crate::__vs_emit_proptest!(refinement DummyDomain, u32, DummyRule);
    crate::__vs_emit_proptest!(record DummyDomain, DummyRaw, DummyRule);
    crate::__vs_emit_proptest!(closed_set DummySet);

    #[test]
    fn feature_dispatch_macros_expand_cleanly_in_all_forms() {
        assert_ne!(core::any::type_name::<DummyDomain>(), "");
        assert_ne!(core::any::type_name::<DummyRaw>(), "");
        assert_ne!(core::any::type_name::<DummyRule>(), "");
        assert_ne!(core::any::type_name::<DummyError>(), "");
        assert_ne!(core::any::type_name::<DummySet>(), "");
    }
}
