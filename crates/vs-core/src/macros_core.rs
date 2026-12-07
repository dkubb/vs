//! Layer 1 core declarative `record_core!` macro targeting Layer 0 only
//! (`ARC-L1-06`, `ARC-STRAT-01`, `VS-SELF-04`, `VS-VERUS-03`, `VS-VERUS-04`).
//!
//! Expands strictly to Layer 0 items ([`crate::kernel::Refined`],
//! [`crate::kernel::Check`], [`crate::kernel::Filter`], [`crate::kernel::Model`],
//! [`crate::kernel::StableModel`], and optional
//! [`crate::kernel::VerifiedClone`] / [`crate::kernel::VerifiedEq`] /
//! [`crate::kernel::VerifiedOrd`]) with zero references to Layer 2–4 modules.
//! Layer 2 self-hosted records (`LenBound`, `CharRange`) and Layer 3 `record!`
//! both invoke this macro acyclically while keeping [`crate::kernel::PureFilter`]
//! sealed across consumer crates.

/// Define a verified opaque record carrier for a cross-field invariant,
/// targeting Layer 0 primitives only (`ARC-L1-06`, `ARC-STRAT-01`).
///
/// Supports 2 to 8 named fields in either of two predicate forms:
///
/// 1. **Single-source pure form (`rule(...) { ... }`)**: a single
///    Verus-admissible expression returning `Result<(), Error>` over shared
///    field references `&T` (exec) and `&T::M` (spec). Emits both executable
///    [`crate::kernel::Check::check`] and flat `open spec fn` predicates
///    (`spec_check`, `spec_admits`, `spec_error`).
/// 2. **Split exec/spec escape hatch (`exec_rule(...)`, `spec_rule(...)`,
///    optional `proof_equiv(...)`)**: separates executable validation over
///    `&T` from mathematical specification over `T::M` (by value) when exec
///    logic calls helper methods, requiring Verus to prove equivalence and
///    exact error order.
///
/// An optional `verified(...)` clause (`Clone`, `Eq`, `Ord`) emits verified
/// [`crate::kernel::VerifiedClone`], [`crate::kernel::VerifiedEq`], and
/// [`crate::kernel::VerifiedOrd`] delegations to the underlying refined tuple.
///
/// # Examples
///
/// Single-source pure form:
///
/// ```
/// use vs_core::record_core;
///
/// record_core! {
///     /// Inclusive integer range where `lo <= hi`.
///     #[derive(Debug, Clone, Copy, PartialEq, Eq)]
///     pub struct IntBounds {
///         /// Lower bound (inclusive).
///         lo: usize,
///         /// Upper bound (inclusive).
///         hi: usize,
///     }
///
///     rule(lo, hi) {
///         if *lo <= *hi {
///             Ok(())
///         } else {
///             Err(IntBoundsError::Inverted)
///         }
///     }
///
///     verified(Clone, Eq, Ord)
///
///     /// Error returned by [`IntBounds::try_new`].
///     #[derive(Clone, Copy)]
///     error IntBoundsError {
///         /// Lower bound exceeds upper bound.
///         Inverted => "lo must be <= hi",
///     }
/// }
///
/// let bounds = IntBounds::try_new(1, 5).unwrap();
/// assert_eq!(*bounds.lo(), 1);
/// assert_eq!(*bounds.hi(), 5);
/// assert_eq!(bounds.into_parts(), (1, 5));
///
/// let err = IntBounds::try_new(6, 5).unwrap_err();
/// assert_eq!(err, IntBoundsError::Inverted);
/// assert_eq!(err.to_string(), "lo must be <= hi");
/// ```
///
/// Split `exec_rule` / `spec_rule` form with error payloads:
///
/// ```
/// use vs_core::record_core;
///
/// record_core! {
///     /// Strictly ordered pair with an explicit error payload.
///     #[derive(Debug, PartialEq, Eq)]
///     pub struct StrictPair {
///         /// Strictly smaller value.
///         lo: u32,
///         /// Strictly larger value.
///         hi: u32,
///     }
///
///     exec_rule(lo, hi) {
///         if *lo < *hi {
///             Ok(())
///         } else {
///             Err(StrictPairError::NotStrict { lo: *lo, hi: *hi })
///         }
///     }
///
///     spec_rule(lo, hi) {
///         if lo < hi {
///             Ok(())
///         } else {
///             Err(StrictPairError::NotStrict {
///                 lo: lo as u32,
///                 hi: hi as u32,
///             })
///         }
///     }
///
///     /// Error returned by [`StrictPair::try_new`].
///     error StrictPairError {
///         /// Endpoints are not strictly ordered.
///         NotStrict {
///             /// Supplied lower value.
///             lo: u32,
///             /// Supplied upper value.
///             hi: u32,
///         } => "expected {lo} < {hi}",
///     }
/// }
///
/// let ok = StrictPair::try_new(2, 9).unwrap();
/// assert_eq!(ok.into_parts(), (2, 9));
/// let err = StrictPair::try_new(9, 2).unwrap_err();
/// assert_eq!(err.to_string(), "expected 9 < 2");
/// ```
///
/// The generated carrier is opaque outside its declaring module; callers
/// cannot bypass `try_new` via tuple construction:
///
/// ```compile_fail
/// mod domain {
///     vs_core::record_core! {
///         /// Ordered pair.
///         #[derive(Debug)]
///         pub struct OrderedPair {
///             /// Left value.
///             left: i32,
///             /// Right value.
///             right: i32,
///         }
///
///         rule(left, right) {
///             if *left <= *right {
///                 Ok(())
///             } else {
///                 Err(OrderedPairError::Reversed)
///             }
///         }
///
///         /// Error returned by [`OrderedPair::try_new`].
///         error OrderedPairError {
///             /// Left value exceeds right value.
///             Reversed => "left must be <= right",
///         }
///     }
/// }
///
/// let _bypass = domain::OrderedPair(todo!());
/// ```
///
/// The `rule(...)` parameter list must repeat declared field names in exact
/// declaration order:
///
/// ```compile_fail
/// vs_core::record_core! {
///     /// Badly declared pair.
///     #[derive(Debug)]
///     pub struct BadPair {
///         /// Left value.
///         left: i32,
///         /// Right value.
///         right: i32,
///     }
///
///     rule(right, left) {
///         if *left <= *right {
///             Ok(())
///         } else {
///             Err(BadPairError::Reversed)
///         }
///     }
///
///     /// Error returned by [`BadPair::try_new`].
///     error BadPairError {
///         /// Reversed endpoints.
///         Reversed => "left must be <= right",
///     }
/// }
/// ```
///
/// Records require between 2 and 8 fields:
///
/// ```compile_fail
/// vs_core::record_core! {
///     /// Single-field record is rejected.
///     pub struct TooSmall {
///         /// Only field.
///         only: u32,
///     }
///
///     rule(only) {
///         let _ = only;
///         Ok(())
///     }
///
///     /// Error.
///     error TooSmallError {
///         /// Invalid.
///         Invalid => "invalid",
///     }
/// }
/// ```
///
/// `verified(...)` accepts only `Clone`, `Eq`, and `Ord`:
///
/// ```compile_fail
/// vs_core::record_core! {
///     /// Pair with unsupported verified trait.
///     pub struct BadVerified {
///         /// Left.
///         lo: usize,
///         /// Right.
///         hi: usize,
///     }
///
///     rule(lo, hi) {
///         if *lo <= *hi {
///             Ok(())
///         } else {
///             Err(BadVerifiedError::Inverted)
///         }
///     }
///
///     verified(Hash)
///
///     /// Error.
///     error BadVerifiedError {
///         /// Inverted.
///         Inverted => "inverted",
///     }
/// }
/// ```
///
/// `proof_equiv(...)` bindings must match declared fields in count and order:
///
/// ```compile_fail
/// vs_core::record_core! {
///     /// Pair with swapped `proof_equiv` bindings.
///     pub struct BadProofBindings {
///         /// Left.
///         lo: usize,
///         /// Right.
///         hi: usize,
///     }
///
///     exec_rule(lo, hi) {
///         if *lo <= *hi {
///             Ok(())
///         } else {
///             Err(BadProofBindingsError::Inverted)
///         }
///     }
///
///     spec_rule(lo, hi) {
///         if lo <= hi {
///             Ok(())
///         } else {
///             Err(BadProofBindingsError::Inverted)
///         }
///     }
///
///     proof_equiv(hi, lo) {
///         let _ = (hi, lo);
///     }
///
///     /// Error.
///     error BadProofBindingsError {
///         /// Inverted.
///         Inverted => "inverted",
///     }
/// }
/// ```
#[macro_export]
macro_rules! record_core {
    // ─── Public entry: normalize private / restricted pub(...) / pub visibility
    (
        $(#[$attr:meta])*
        struct $name:ident {
            $($(#[$fattr:meta])* $field:ident : $fty:ty),+ $(,)?
        }
        $($rest:tt)+
    ) => {
        $crate::record_core! {
            @parse_body
            attrs = [$(#[$attr])*],
            vis = [],
            spec_vis = [],
            trait_vis = [closed],
            name = [$name],
            fields = [$(($(#[$fattr])* $field: $fty)),+],
            $($rest)+
        }
    };

    (
        $(#[$attr:meta])*
        pub($($vpath:tt)*) struct $name:ident {
            $($(#[$fattr:meta])* $field:ident : $fty:ty),+ $(,)?
        }
        $($rest:tt)+
    ) => {
        $crate::record_core! {
            @parse_body
            attrs = [$(#[$attr])*],
            vis = [pub($($vpath)*)],
            spec_vis = [pub($($vpath)*) open],
            trait_vis = [closed],
            name = [$name],
            fields = [$(($(#[$fattr])* $field: $fty)),+],
            $($rest)+
        }
    };

    (
        $(#[$attr:meta])*
        pub struct $name:ident {
            $($(#[$fattr:meta])* $field:ident : $fty:ty),+ $(,)?
        }
        $($rest:tt)+
    ) => {
        $crate::record_core! {
            @parse_body
            attrs = [$(#[$attr])*],
            vis = [pub],
            spec_vis = [pub open],
            trait_vis = [open],
            name = [$name],
            fields = [$(($(#[$fattr])* $field: $fty)),+],
            $($rest)+
        }
    };

    // ─── Parse predicate form: single-source pure form ────────────────────────
    (
        @parse_body
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [$($fields:tt)+],
        rule($($rfield:ident),+ $(,)?) $rule:block

        $(verified($($vtrait:ident),+ $(,)?))?

        $(#[$eattr:meta])*
        error $error:ident {
            $($ebody:tt)+
        }
    ) => {
        $crate::record_core! {
            @dispatch
            spec_ref = [&],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [$($fields)+],
            exec_fields = [$($rfield),+],
            spec_fields = [$($rfield),+],
            proof_fields = [],
            exec_rule = [$rule],
            spec_rule = [$rule],
            proof_equiv = [],
            verified = [$($($vtrait),+)?],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    // ─── Parse predicate form: split exec/spec escape hatch (with proof_equiv)
    (
        @parse_body
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [$($fields:tt)+],
        exec_rule($($efield:ident),+ $(,)?) $exec_rule:block
        spec_rule($($sfield:ident),+ $(,)?) $spec_rule:block
        proof_equiv($($pfield:ident),+ $(,)?) $proof_equiv:block

        $(verified($($vtrait:ident),+ $(,)?))?

        $(#[$eattr:meta])*
        error $error:ident {
            $($ebody:tt)+
        }
    ) => {
        $crate::record_core! {
            @dispatch
            spec_ref = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [$($fields)+],
            exec_fields = [$($efield),+],
            spec_fields = [$($sfield),+],
            proof_fields = [$($pfield),+],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$proof_equiv],
            verified = [$($($vtrait),+)?],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    // ─── Parse predicate form: split exec/spec escape hatch (no proof_equiv) ─
    (
        @parse_body
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [$($fields:tt)+],
        exec_rule($($efield:ident),+ $(,)?) $exec_rule:block
        spec_rule($($sfield:ident),+ $(,)?) $spec_rule:block

        $(verified($($vtrait:ident),+ $(,)?))?

        $(#[$eattr:meta])*
        error $error:ident {
            $($ebody:tt)+
        }
    ) => {
        $crate::record_core! {
            @dispatch
            spec_ref = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [$($fields)+],
            exec_fields = [$($efield),+],
            spec_fields = [$($sfield),+],
            proof_fields = [],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [],
            verified = [$($($vtrait),+)?],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    // ─── Arity dispatch (2..=8 fields) ────────────────────────────────────────
    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty)
        ],
        exec_fields = [$e0:ident, $e1:ident],
        spec_fields = [$s0:ident, $s1:ident],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty),
            ($(#[$fa2:meta])* $f2:ident: $t2:ty)
        ],
        exec_fields = [$e0:ident, $e1:ident, $e2:ident],
        spec_fields = [$s0:ident, $s1:ident, $s2:ident],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1),
                ($(#[$fa2])* $f2: $t2, $e2, $s2, 2)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty),
            ($(#[$fa2:meta])* $f2:ident: $t2:ty),
            ($(#[$fa3:meta])* $f3:ident: $t3:ty)
        ],
        exec_fields = [$e0:ident, $e1:ident, $e2:ident, $e3:ident],
        spec_fields = [$s0:ident, $s1:ident, $s2:ident, $s3:ident],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1),
                ($(#[$fa2])* $f2: $t2, $e2, $s2, 2),
                ($(#[$fa3])* $f3: $t3, $e3, $s3, 3)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty),
            ($(#[$fa2:meta])* $f2:ident: $t2:ty),
            ($(#[$fa3:meta])* $f3:ident: $t3:ty),
            ($(#[$fa4:meta])* $f4:ident: $t4:ty)
        ],
        exec_fields = [$e0:ident, $e1:ident, $e2:ident, $e3:ident, $e4:ident],
        spec_fields = [$s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1),
                ($(#[$fa2])* $f2: $t2, $e2, $s2, 2),
                ($(#[$fa3])* $f3: $t3, $e3, $s3, 3),
                ($(#[$fa4])* $f4: $t4, $e4, $s4, 4)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty),
            ($(#[$fa2:meta])* $f2:ident: $t2:ty),
            ($(#[$fa3:meta])* $f3:ident: $t3:ty),
            ($(#[$fa4:meta])* $f4:ident: $t4:ty),
            ($(#[$fa5:meta])* $f5:ident: $t5:ty)
        ],
        exec_fields = [$e0:ident, $e1:ident, $e2:ident, $e3:ident, $e4:ident, $e5:ident],
        spec_fields = [$s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident, $s5:ident],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1),
                ($(#[$fa2])* $f2: $t2, $e2, $s2, 2),
                ($(#[$fa3])* $f3: $t3, $e3, $s3, 3),
                ($(#[$fa4])* $f4: $t4, $e4, $s4, 4),
                ($(#[$fa5])* $f5: $t5, $e5, $s5, 5)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty),
            ($(#[$fa2:meta])* $f2:ident: $t2:ty),
            ($(#[$fa3:meta])* $f3:ident: $t3:ty),
            ($(#[$fa4:meta])* $f4:ident: $t4:ty),
            ($(#[$fa5:meta])* $f5:ident: $t5:ty),
            ($(#[$fa6:meta])* $f6:ident: $t6:ty)
        ],
        exec_fields = [$e0:ident, $e1:ident, $e2:ident, $e3:ident, $e4:ident, $e5:ident, $e6:ident],
        spec_fields = [$s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident, $s5:ident, $s6:ident],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1),
                ($(#[$fa2])* $f2: $t2, $e2, $s2, 2),
                ($(#[$fa3])* $f3: $t3, $e3, $s3, 3),
                ($(#[$fa4])* $f4: $t4, $e4, $s4, 4),
                ($(#[$fa5])* $f5: $t5, $e5, $s5, 5),
                ($(#[$fa6])* $f6: $t6, $e6, $s6, 6)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        spec_ref = [$($sref:tt)?],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [
            ($(#[$fa0:meta])* $f0:ident: $t0:ty),
            ($(#[$fa1:meta])* $f1:ident: $t1:ty),
            ($(#[$fa2:meta])* $f2:ident: $t2:ty),
            ($(#[$fa3:meta])* $f3:ident: $t3:ty),
            ($(#[$fa4:meta])* $f4:ident: $t4:ty),
            ($(#[$fa5:meta])* $f5:ident: $t5:ty),
            ($(#[$fa6:meta])* $f6:ident: $t6:ty),
            ($(#[$fa7:meta])* $f7:ident: $t7:ty)
        ],
        exec_fields = [
            $e0:ident, $e1:ident, $e2:ident, $e3:ident,
            $e4:ident, $e5:ident, $e6:ident, $e7:ident
        ],
        spec_fields = [
            $s0:ident, $s1:ident, $s2:ident, $s3:ident,
            $s4:ident, $s5:ident, $s6:ident, $s7:ident
        ],
        proof_fields = [$($pf:ident),*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @check_proof_arity
            spec_ref = [$($sref)?],
            try_new_attrs = [#[expect(
                clippy::too_many_arguments,
                reason = "8-field record constructor takes one parameter per field"
            )]],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [
                ($(#[$fa0])* $f0: $t0, $e0, $s0, 0),
                ($(#[$fa1])* $f1: $t1, $e1, $s1, 1),
                ($(#[$fa2])* $f2: $t2, $e2, $s2, 2),
                ($(#[$fa3])* $f3: $t3, $e3, $s3, 3),
                ($(#[$fa4])* $f4: $t4, $e4, $s4, 4),
                ($(#[$fa5])* $f5: $t5, $e5, $s5, 5),
                ($(#[$fa6])* $f6: $t6, $e6, $s6, 6),
                ($(#[$fa7])* $f7: $t7, $e7, $s7, 7)
            ],
            proof_fields = [$($pf),*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$($proof_equiv)?],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @dispatch
        $($rest:tt)*
    ) => {
        ::core::compile_error!(
            "record_core!: expected 2 to 8 fields and matching rule(...) / exec_rule(...) / spec_rule(...) bindings"
        );
    };

    // ─── Pair optional proof_equiv bindings with field indices ────────────────
    (
        @check_proof_arity
        spec_ref = [$($sref:tt)?],
        try_new_attrs = [$(#[$tnattr:meta])*],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [$(($(#[$fattr:meta])* $field:ident: $fty:ty, $efield:ident, $sfield:ident, $idx:tt)),+],
        proof_fields = [],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @emit
            spec_ref = [$($sref)?],
            try_new_attrs = [$(#[$tnattr])*],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [$(($(#[$fattr])* $field: $fty, $efield, $sfield, $idx)),+],
            proof_bindings = [],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @check_proof_arity
        spec_ref = [$($sref:tt)?],
        try_new_attrs = [$(#[$tnattr:meta])*],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [$(($(#[$fattr:meta])* $field:ident: $fty:ty, $efield:ident, $sfield:ident, $idx:tt)),+],
        proof_fields = [$($pfield:ident),+],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$proof_equiv:block],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @zip_proof
            spec_ref = [$($sref)?],
            try_new_attrs = [$(#[$tnattr])*],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            all_fields = [$(($(#[$fattr])* $field: $fty, $efield, $sfield, $idx)),+],
            rem_indices = [$($idx),+],
            rem_proof = [$($pfield),+],
            acc = [],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$proof_equiv],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @zip_proof
        spec_ref = [$($sref:tt)?],
        try_new_attrs = [$(#[$tnattr:meta])*],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        all_fields = [$($all_fields:tt)*],
        rem_indices = [$idx:tt $(, $ridx:tt)*],
        rem_proof = [$pf:ident $(, $rpf:ident)*],
        acc = [$($acc:tt)*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$proof_equiv:block],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @zip_proof
            spec_ref = [$($sref)?],
            try_new_attrs = [$(#[$tnattr])*],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            all_fields = [$($all_fields)*],
            rem_indices = [$($ridx),*],
            rem_proof = [$($rpf),*],
            acc = [$($acc)* ($pf, $idx),],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$proof_equiv],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @zip_proof
        spec_ref = [$($sref:tt)?],
        try_new_attrs = [$(#[$tnattr:meta])*],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        all_fields = [$($all_fields:tt)*],
        rem_indices = [],
        rem_proof = [],
        acc = [$($acc:tt)*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$proof_equiv:block],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        $crate::record_core! {
            @emit
            spec_ref = [$($sref)?],
            try_new_attrs = [$(#[$tnattr])*],
            attrs = [$(#[$attr])*],
            vis = [$($vis)*],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            fields = [$($all_fields)*],
            proof_bindings = [$($acc)*],
            exec_rule = [$exec_rule],
            spec_rule = [$spec_rule],
            proof_equiv = [$proof_equiv],
            verified = [$($vtrait),*],
            error_attrs = [$(#[$eattr])*],
            error = [$error],
            error_body = [$($ebody)+],
        }
    };

    (
        @zip_proof
        $($rest:tt)*
    ) => {
        ::core::compile_error!(
            "record_core!: proof_equiv(...) bindings must match the number and order of declared fields"
        );
    };

    // ─── Emit all Layer 0 items ───────────────────────────────────────────────
    (
        @emit
        spec_ref = [$($sref:tt)?],
        try_new_attrs = [$(#[$tnattr:meta])*],
        attrs = [$(#[$attr:meta])*],
        vis = [$($vis:tt)*],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        fields = [$(($(#[$fattr:meta])* $field:ident: $fty:ty, $efield:ident, $sfield:ident, $idx:tt)),+],
        proof_bindings = [$(($pfield:ident, $pidx:tt),)*],
        exec_rule = [$exec_rule:block],
        spec_rule = [$spec_rule:block],
        proof_equiv = [$($proof_equiv:block)?],
        verified = [$($vtrait:ident),*],
        error_attrs = [$(#[$eattr:meta])*],
        error = [$error:ident],
        error_body = [$($ebody:tt)+],
    ) => {
        // Compile-time check: parameter bindings in rule/exec_rule/spec_rule/
        // proof_equiv MUST match the declared record field names in exact order.
        const _: () = {
            macro_rules! __vs_record_fields_must_match {
                ($($field),+) => {};
            }
            __vs_record_fields_must_match!($($efield),+);
            __vs_record_fields_must_match!($($sfield),+);
            $crate::record_core! {
                @check_proof_names
                checker = [__vs_record_fields_must_match],
                proof_fields = [$($pfield),*],
            }
        };

        $crate::record_core! {
            @error_block
            attrs = [$(#[$eattr])*],
            vis = [$($vis)*],
            error = [$error],
            formatter = [__vs_fmt],
            variants = [],
            displays = [],
            $($ebody)+
        }

        $crate::__vstd::prelude::verus! {
            $(#[$attr])*
            #[verifier::allow(autoderive_clone_without_spec)]
            #[repr(transparent)]
            $($vis)* struct $name(
                $crate::kernel::Refined<($($fty,)+), $crate::kernel::Filter<$error>>,
            );

            impl $crate::kernel::Model for $name {
                type M = ($(<$fty as $crate::kernel::Model>::M,)+);

                closed spec fn model(&self) -> Self::M {
                    $crate::kernel::Model::model(&self.0)
                }
            }

            impl $crate::kernel::StableModel for $name {}

            impl $name {
                /// Flat admissibility predicate on field models.
                $($spec_vis)* spec fn spec_admits(
                    raw: ($(<$fty as $crate::kernel::Model>::M,)+),
                ) -> bool {
                    Self::spec_check(raw).is_ok()
                }

                /// Deterministic rejection error model for inadmissible field
                /// models.
                $($spec_vis)* spec fn spec_error(
                    raw: ($(<$fty as $crate::kernel::Model>::M,)+),
                ) -> $error {
                    match Self::spec_check(raw) {
                        ::core::result::Result::Err(err) => err,
                        ::core::result::Result::Ok(()) => $crate::__vstd::prelude::arbitrary(),
                    }
                }

                /// Expose the carried cross-field invariant in Verus proof mode.
                $($vis)* proof fn lemma_wf(tracked &self)
                    ensures
                        Self::spec_admits($crate::kernel::Model::model(self)),
                {
                    self.0.lemma_carried();
                }

                /// Validate the fields against the cross-field invariant and
                /// wrap the resulting refined tuple.
                ///
                /// # Errors
                ///
                /// Returns the typed record error when the fields violate the
                /// cross-field invariant.
                $(#[$tnattr])*
                #[inline]
                $($vis)* fn try_new($($field: $fty),+) -> (res: ::core::result::Result<Self, $error>)
                    ensures
                        res.is_ok()
                            <==> Self::spec_admits(($($crate::kernel::Model::model(&$field),)+)),
                        match res {
                            ::core::result::Result::Ok(v) => $crate::kernel::Model::model(&v)
                                == ($($crate::kernel::Model::model(&$field),)+)
                                && Self::spec_admits($crate::kernel::Model::model(&v)),
                            ::core::result::Result::Err(e) => e == Self::spec_error(
                                ($($crate::kernel::Model::model(&$field),)+),
                            ),
                        },
                {
                    match $crate::kernel::Refined::<
                        ($($fty,)+),
                        $crate::kernel::Filter<$error>,
                    >::try_new(($($field,)+)) {
                        ::core::result::Result::Ok(inner) => ::core::result::Result::Ok(Self(inner)),
                        ::core::result::Result::Err(err) => ::core::result::Result::Err(err),
                    }
                }

                /// Consume the record and return its raw field tuple.
                ///
                /// In ordinary Rust this erases the type-level proof; in Verus
                /// the postcondition retains the carried cross-field invariant.
                #[inline]
                #[must_use]
                $($vis)* fn into_parts(self) -> (ret: ($($fty,)+))
                    ensures
                        $crate::kernel::Model::model(&ret)
                            == $crate::kernel::Model::model(&self),
                        Self::spec_admits($crate::kernel::Model::model(&ret)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    self.0.into_inner()
                }
            }

            impl $crate::kernel::Check<($($fty,)+)> for $error {
                type Error = Self;

                open spec fn rule_wf() -> bool {
                    true
                }

                $trait_vis spec fn spec_admits(
                    raw: ($(<$fty as $crate::kernel::Model>::M,)+),
                ) -> bool {
                    $name::spec_admits(raw)
                }

                $trait_vis spec fn spec_error(
                    raw: ($(<$fty as $crate::kernel::Model>::M,)+),
                ) -> Self {
                    $name::spec_error(raw)
                }

                #[inline]
                fn check(v: &($($fty,)+)) -> (res: ::core::result::Result<(), Self>) {
                    let res: ::core::result::Result<(), Self> = {
                        $(let $efield = &v.$idx;)+
                        $exec_rule
                    };
                    proof {
                        #[allow(unused_imports)]
                        use $crate::__vstd::prelude::{
                            DeepView as _, SpecAdd as _, SpecBitAnd as _, SpecBitOr as _,
                            SpecBitXor as _, SpecEuclideanMod as _, SpecEuclideanOrRealDiv as _,
                            SpecMul as _, SpecNeg as _, SpecOrd as _, SpecShl as _, SpecShr as _,
                            SpecSub as _, View as _,
                        };
                        #[allow(unused_imports)]
                        use $crate::kernel::Model as _;
                        $(let tracked $pfield = &v.$pidx;)*
                        $($proof_equiv)?
                    }
                    res
                }
            }
        }

        $crate::record_core! {
            @emit_getters
            vis = [$($vis)*],
            name = [$name],
            fields = [$(($(#[$fattr])* $field: $fty, $idx)),+],
        }

        $crate::record_core! {
            @emit_spec_check
            spec_ref = [$($sref)?],
            spec_vis = [$($spec_vis)*],
            trait_vis = [$trait_vis],
            name = [$name],
            error = [$error],
            fields = [$(($sfield: $fty, $idx)),+],
            spec_rule = [$spec_rule],
        }

        $crate::record_core! {
            @emit_verified_list
            traits = [$($vtrait),*],
            name = [$name],
            tuple = [($($fty,)+)],
        }
    };

    // ─── Internal: emit per-field const getters matching record visibility ────
    (
        @emit_getters
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [],
    ) => {};

    (
        @emit_getters
        vis = [$($vis:tt)*],
        name = [$name:ident],
        fields = [($(#[$fattr:meta])* $field:ident: $fty:ty, $idx:tt) $(, $($rest:tt)+)?],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                #[doc = ::core::concat!("Borrow the `", ::core::stringify!($field), "` field.")]
                $(#[$fattr])*
                #[inline]
                #[must_use]
                $($vis)* const fn $field(&self) -> (ret: &$fty)
                    ensures
                        $crate::kernel::Model::model(ret)
                            == $crate::kernel::Model::model(self).$idx,
                        Self::spec_admits($crate::kernel::Model::model(self)),
                {
                    proof {
                        self.0.lemma_carried();
                    }
                    &self.0.as_inner().$idx
                }
            }
        }
        $crate::record_core! {
            @emit_getters
            vis = [$($vis)*],
            name = [$name],
            fields = [$($($rest)+)?],
        }
    };

    // ─── Internal: emit spec_check in pure (&T::M) vs split (T::M) mode ──────
    (
        @emit_spec_check
        spec_ref = [&],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        error = [$error:ident],
        fields = [$(($sfield:ident: $fty:ty, $idx:tt)),+],
        spec_rule = [$spec_rule:block],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Specification validation returning `Ok(())` when the field
                /// models satisfy the cross-field invariant or `Err(error)`
                /// with the exact deterministic rejection variant.
                $($spec_vis)* spec fn spec_check(
                    raw: ($(<$fty as $crate::kernel::Model>::M,)+),
                ) -> ::core::result::Result<(), $error> {
                    #[allow(unused_imports)]
                    use $crate::__vstd::prelude::{
                        DeepView as _, SpecAdd as _, SpecBitAnd as _, SpecBitOr as _,
                        SpecBitXor as _, SpecEuclideanMod as _, SpecEuclideanOrRealDiv as _,
                        SpecMul as _, SpecNeg as _, SpecOrd as _, SpecShl as _, SpecShr as _,
                        SpecSub as _, View as _,
                    };
                    #[allow(unused_imports)]
                    use $crate::kernel::Model as _;
                    $(let $sfield = &raw.$idx;)+
                    $spec_rule
                }
            }
        }
    };

    (
        @emit_spec_check
        spec_ref = [],
        spec_vis = [$($spec_vis:tt)*],
        trait_vis = [$trait_vis:ident],
        name = [$name:ident],
        error = [$error:ident],
        fields = [$(($sfield:ident: $fty:ty, $idx:tt)),+],
        spec_rule = [$spec_rule:block],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $name {
                /// Specification validation returning `Ok(())` when the field
                /// models satisfy the cross-field invariant or `Err(error)`
                /// with the exact deterministic rejection variant.
                $($spec_vis)* spec fn spec_check(
                    raw: ($(<$fty as $crate::kernel::Model>::M,)+),
                ) -> ::core::result::Result<(), $error> {
                    #[allow(unused_imports)]
                    use $crate::__vstd::prelude::{
                        DeepView as _, SpecAdd as _, SpecBitAnd as _, SpecBitOr as _,
                        SpecBitXor as _, SpecEuclideanMod as _, SpecEuclideanOrRealDiv as _,
                        SpecMul as _, SpecNeg as _, SpecOrd as _, SpecShl as _, SpecShr as _,
                        SpecSub as _, View as _,
                    };
                    #[allow(unused_imports)]
                    use $crate::kernel::Model as _;
                    $(let $sfield = raw.$idx;)+
                    $spec_rule
                }
            }
        }
    };

    // ─── Internal: check proof_equiv field names when present ─────────────────
    (
        @check_proof_names
        checker = [$checker:ident],
        proof_fields = [],
    ) => {};

    (
        @check_proof_names
        checker = [$checker:ident],
        proof_fields = [$($pfield:ident),+],
    ) => {
        $checker!($($pfield),+);
    };

    // ─── Internal: optional VerifiedClone / VerifiedEq / VerifiedOrd impls ────
    (
        @emit_verified_list
        traits = [],
        name = [$name:ident],
        tuple = [$tuple:ty],
    ) => {};

    (
        @emit_verified_list
        traits = [$first:ident $(, $rest:ident)*],
        name = [$name:ident],
        tuple = [$tuple:ty],
    ) => {
        $crate::record_core! {
            @emit_verified
            trait = [$first],
            name = [$name],
            tuple = [$tuple],
        }
        $crate::record_core! {
            @emit_verified_list
            traits = [$($rest),*],
            name = [$name],
            tuple = [$tuple],
        }
    };

    (
        @emit_verified
        trait = [Clone],
        name = [$name:ident],
        tuple = [$tuple:ty],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedClone for $name {
                #[inline]
                fn verified_clone(&self) -> (out: Self) {
                    proof {
                        self.0.lemma_carried();
                    }
                    Self($crate::kernel::VerifiedClone::verified_clone(&self.0))
                }
            }
        }
    };

    (
        @emit_verified
        trait = [Eq],
        name = [$name:ident],
        tuple = [$tuple:ty],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedEq for $name {
                #[inline]
                fn verified_eq(&self, other: &Self) -> (eq: bool) {
                    $crate::kernel::VerifiedEq::verified_eq(&self.0, &other.0)
                }
            }
        }
    };

    (
        @emit_verified
        trait = [Ord],
        name = [$name:ident],
        tuple = [$tuple:ty],
    ) => {
        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::VerifiedOrd for $name {
                open spec fn spec_lt(a: Self::M, b: Self::M) -> bool {
                    <$tuple as $crate::kernel::VerifiedOrd>::spec_lt(a, b)
                }

                proof fn lemma_ord_irreflexive(a: Self::M) {
                    <$tuple as $crate::kernel::VerifiedOrd>::lemma_ord_irreflexive(a);
                }

                proof fn lemma_ord_transitive(a: Self::M, b: Self::M, c: Self::M) {
                    <$tuple as $crate::kernel::VerifiedOrd>::lemma_ord_transitive(a, b, c);
                }

                proof fn lemma_ord_total(a: Self::M, b: Self::M) {
                    <$tuple as $crate::kernel::VerifiedOrd>::lemma_ord_total(a, b);
                }

                #[inline]
                fn verified_cmp(&self, other: &Self) -> (ord: ::core::cmp::Ordering) {
                    $crate::kernel::VerifiedOrd::verified_cmp(&self.0, &other.0)
                }
            }
        }
    };

    (
        @emit_verified
        trait = [$other:ident],
        name = [$name:ident],
        tuple = [$tuple:ty],
    ) => {
        ::core::compile_error!(
            "record_core!: verified(...) supports only `Clone`, `Eq`, and `Ord`"
        );
    };

    // ─── Internal: parse and emit error enum + Model + Display + Error ────────
    (
        @error_block
        attrs = [$(#[$eattr:meta])*],
        vis = [$($vis:tt)*],
        error = [$error:ident],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
    ) => {
        #[$crate::__vstd::prelude::verus_verify]
        $(#[$eattr])*
        #[derive(Debug, PartialEq, Eq)]
        $($vis)* enum $error {
            $($variants)*
        }

        $crate::__vstd::prelude::verus! {
            impl $crate::kernel::Model for $error {
                type M = Self;

                open spec fn model(&self) -> Self {
                    *self
                }
            }
        }

        impl ::core::fmt::Display for $error {
            #[inline]
            fn fmt(&self, $f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                match self {
                    $($displays)*
                }
            }
        }

        impl ::core::error::Error for $error {}
    };

    (
        @error_block
        attrs = [$(#[$eattr:meta])*],
        vis = [$($vis:tt)*],
        error = [$error:ident],
        formatter = [$f:ident],
        variants = [$($variants:tt)*],
        displays = [$($displays:tt)*],
        $(#[$vattr:meta])*
        $variant:ident $({
            $($(#[$vfattr:meta])* $vfield:ident : $vfty:ty),+ $(,)?
        })? => $display:literal
        $(, $($rest:tt)*)?
    ) => {
        $crate::record_core! {
            @error_block
            attrs = [$(#[$eattr])*],
            vis = [$($vis)*],
            error = [$error],
            formatter = [$f],
            variants = [
                $($variants)*
                $(#[$vattr])*
                $variant $({ $($(#[$vfattr])* $vfield: $vfty),+ })?,
            ],
            displays = [
                $($displays)*
                Self::$variant $({ $($vfield),+ })? => ::core::write!($f, $display),
            ],
            $($($rest)*)?
        }
    };
}

pub use crate::record_core;

#[cfg(any(test, verus_only))]
use crate::kernel::{Filter, Refined};
#[cfg(verus_only)]
use crate::kernel::{Model, PureFilter};
#[cfg(any(test, verus_only))]
use vstd::prelude::*;

// ─── Witness 1: LenBound-shaped pure record over (usize, usize) ───────────────
#[cfg(any(test, verus_only))]
crate::record_core! {
    /// Ordered closed length pair (`lo <= hi`), modeling Layer 2 `LenBound`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    struct WitnessLenPair {
        /// Minimum length (inclusive).
        lo: usize,
        /// Maximum length (inclusive).
        hi: usize,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(WitnessLenPairError::Inverted)
        }
    }

    verified(Clone, Eq, Ord)

    /// Error returned by [`WitnessLenPair::try_new`].
    #[derive(Clone, Copy)]
    error WitnessLenPairError {
        /// Lower bound exceeds upper bound.
        Inverted => "lower bound must not exceed upper bound",
    }
}

// ─── Witness 2: CharRange-shaped pure record over (char, char) ────────────────
#[cfg(any(test, verus_only))]
crate::record_core! {
    /// Ordered Unicode scalar range (`lo <= hi`), modeling Layer 2 `CharRange`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    struct WitnessCharPair {
        /// Lower scalar endpoint (inclusive).
        lo: char,
        /// Upper scalar endpoint (inclusive).
        hi: char,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(WitnessCharPairError::Inverted)
        }
    }

    verified(Clone, Eq, Ord)

    /// Error returned by [`WitnessCharPair::try_new`].
    #[derive(Clone, Copy)]
    error WitnessCharPairError {
        /// Lower scalar exceeds upper scalar.
        Inverted => "lower char must not exceed upper char",
    }
}

// ─── Witness 3: Split exec/spec + proof_equiv + nested record + payloads ──────
#[cfg(any(test, verus_only))]
crate::record_core! {
    /// Record combining a nested `WitnessLenPair` with a minimum span and
    /// strict flag, demonstrating `exec_rule`/`spec_rule`/`proof_equiv`,
    /// nested `Model`/`StableModel` composition, and multi-variant error
    /// precedence.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct WitnessWindow {
        /// Underlying ordered bounds.
        bounds: WitnessLenPair,
        /// Required minimum span (`hi - lo >= min_span`).
        min_span: usize,
        /// Whether an empty window (`min_span == 0`) is rejected.
        require_non_empty: bool,
    }

    exec_rule(bounds, min_span, require_non_empty) {
        let lo = *bounds.lo();
        let hi = *bounds.hi();
        let span = hi.wrapping_sub(lo);
        if *require_non_empty && *min_span == 0 {
            Err(WitnessWindowError::ZeroSpanRequired)
        } else if span < *min_span {
            Err(WitnessWindowError::SpanTooSmall {
                actual: span,
                required: *min_span,
            })
        } else {
            Ok(())
        }
    }

    spec_rule(bounds, min_span, require_non_empty) {
        let span = bounds.1 - bounds.0;
        if require_non_empty && min_span == 0 {
            Err(WitnessWindowError::ZeroSpanRequired)
        } else if span < min_span {
            Err(WitnessWindowError::SpanTooSmall {
                actual: span as usize,
                required: min_span as usize,
            })
        } else {
            Ok(())
        }
    }

    proof_equiv(bounds, min_span, require_non_empty) {
        bounds.lemma_wf();
        let _ = (min_span, require_non_empty);
    }

    verified(Clone, Eq)

    /// Error returned by [`WitnessWindow::try_new`].
    #[derive(Clone, Copy)]
    error WitnessWindowError {
        /// Non-empty mode forbids a zero minimum span.
        ZeroSpanRequired => "min_span must be > 0 when require_non_empty is true",
        /// Actual span is smaller than required.
        SpanTooSmall {
            /// Observed `hi - lo`.
            actual: usize,
            /// Required minimum span.
            required: usize,
        } => "span {actual} is smaller than required {required}",
    }
}

// ─── Witness 4: Split exec/spec WITHOUT proof_equiv ───────────────────────────
#[cfg(any(test, verus_only))]
crate::record_core! {
    /// Split-form record where Z3 discharges equivalence automatically
    /// without an explicit `proof_equiv` block.
    #[derive(Debug, PartialEq, Eq)]
    pub(crate) struct WitnessAutoSplit {
        /// First value.
        a: u32,
        /// Second value.
        b: u32,
    }

    exec_rule(a, b) {
        if *a == *b {
            Err(WitnessAutoSplitError::Equal)
        } else {
            Ok(())
        }
    }

    spec_rule(a, b) {
        if a == b {
            Err(WitnessAutoSplitError::Equal)
        } else {
            Ok(())
        }
    }

    /// Error returned by [`WitnessAutoSplit::try_new`].
    error WitnessAutoSplitError {
        /// Both endpoints are equal.
        Equal => "a and b must differ",
    }
}

#[cfg(any(test, verus_only))]
verus! {

/// Proof witness: `WitnessLenPair::intersection` is total, panic-free, and
/// proves exact interval intersection semantics directly from the flat
/// `spec_admits` predicate without nested trait unfolding.
fn witness_len_intersection(a: &WitnessLenPair, b: &WitnessLenPair) -> (out: Option<WitnessLenPair>)
    ensures
        match out {
            Some(r) => {
                let lo = if a.model().0 >= b.model().0 {
                    a.model().0
                } else {
                    b.model().0
                };
                let hi = if a.model().1 <= b.model().1 {
                    a.model().1
                } else {
                    b.model().1
                };
                lo <= hi && r.model() == (lo, hi)
            },
            None => a.model().0 > b.model().1 || b.model().0 > a.model().1,
        },
{
    let a_lo = *a.lo();
    let a_hi = *a.hi();
    let b_lo = *b.lo();
    let b_hi = *b.hi();
    let lo = if a_lo >= b_lo {
        a_lo
    } else {
        b_lo
    };
    let hi = if a_hi <= b_hi {
        a_hi
    } else {
        b_hi
    };
    #[expect(
        clippy::manual_ok_err,
        clippy::option_if_let_else,
        reason = "Verus verifies explicit Result match directly without closure spec plumbing"
    )]
    match WitnessLenPair::try_new(lo, hi) {
        Ok(pair) => Some(pair),
        Err(_) => None,
    }
}

/// Proof witness: `Filter<WitnessLenPairError>` automatically satisfies
/// sealed `PureFilter<(usize, usize)>`, proving exact `out == raw` on
/// `Rule::refine` and exact model preservation on `Refined::try_new`.
fn witness_filter_is_pure(raw: (usize, usize)) -> (res: Result<
    Refined<(usize, usize), Filter<WitnessLenPairError>>,
    WitnessLenPairError,
>)
    ensures
        res.is_ok() <==> raw.0 <= raw.1,
        match res {
            Ok(v) => v.model() == raw.model(),
            Err(e) => e == WitnessLenPairError::Inverted,
        },
{
    proof {
        <Filter<WitnessLenPairError> as PureFilter<(usize, usize)>>::lemma_pure_filter(raw.model());
    }
    Refined::<(usize, usize), Filter<WitnessLenPairError>>::try_new(raw)
}

/// Proof witness: `Rule::refine` on `Filter<WitnessLenPairError>` returns
/// the exact raw tuple unchanged (`out == raw`).
fn witness_filter_refine_identity(raw: (usize, usize)) -> (res: Result<
    (usize, usize),
    WitnessLenPairError,
>)
    ensures
        res.is_ok() <==> raw.0 <= raw.1,
        match res {
            Ok(out) => out == raw,
            Err(e) => e == WitnessLenPairError::Inverted,
        },
{
    proof {
        <Filter<WitnessLenPairError> as PureFilter<(usize, usize)>>::lemma_pure_filter(raw.model());
    }
    <Filter<WitnessLenPairError> as crate::kernel::Rule<(usize, usize)>>::refine(raw)
}

/// Proof witness: `WitnessCharPair` exposes its flat `lo <= hi` invariant
/// via `lemma_wf` and `into_parts`.
fn witness_char_pair_ordered(pair: WitnessCharPair) -> (parts: (char, char))
    ensures
        parts.0 <= parts.1,
        parts == pair.model(),
{
    proof {
        pair.lemma_wf();
    }
    pair.into_parts()
}

/// Proof witness: `WitnessWindow` carries both its nested `WitnessLenPair`
/// invariant and its own cross-field span invariant, and `try_new` enforces
/// exact short-circuit error precedence.
fn witness_window_precedence(
    bounds: WitnessLenPair,
    min_span: usize,
    require_non_empty: bool,
) -> (res: Result<WitnessWindow, WitnessWindowError>)
    ensures
        (require_non_empty && min_span == 0) ==> res == Err(WitnessWindowError::ZeroSpanRequired),
        (!(require_non_empty && min_span == 0) && bounds.model().1 - bounds.model().0
            < min_span as int) ==> matches!(res, Err(WitnessWindowError::SpanTooSmall { .. })),
        (!(require_non_empty && min_span == 0) && bounds.model().1 - bounds.model().0
            >= min_span as int) ==> res.is_ok(),
{
    WitnessWindow::try_new(bounds, min_span, require_non_empty)
}

} // verus!

#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use core::cmp::Ordering;
    use core::mem::{align_of, size_of};

    use super::{
        WitnessAutoSplit, WitnessAutoSplitError, WitnessCharPair, WitnessCharPairError,
        WitnessLenPair, WitnessLenPairError, WitnessWindow, WitnessWindowError,
        witness_char_pair_ordered, witness_filter_is_pure, witness_filter_refine_identity,
        witness_len_intersection, witness_window_precedence,
    };
    use crate::kernel::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn assert_stable<T: Model + StableModel>() {}

    // Arity coverage witnesses (4..=8 fields) compiled only under `cfg(test)`.
    crate::record_core! {
        #[derive(Debug, PartialEq, Eq)]
        struct Arity4 { f0: u8, f1: u8, f2: u8, f3: u8 }
        rule(f0, f1, f2, f3) {
            if *f0 <= *f1 && *f1 <= *f2 && *f2 <= *f3 {
                Ok(())
            } else {
                Err(Arity4Error::Unsorted)
            }
        }
        error Arity4Error { Unsorted => "unsorted 4" }
    }

    crate::record_core! {
        #[derive(Debug, PartialEq, Eq)]
        struct Arity5 { f0: u8, f1: u8, f2: u8, f3: u8, f4: u8 }
        rule(f0, f1, f2, f3, f4) {
            if *f0 <= *f1 && *f1 <= *f2 && *f2 <= *f3 && *f3 <= *f4 {
                Ok(())
            } else {
                Err(Arity5Error::Unsorted)
            }
        }
        error Arity5Error { Unsorted => "unsorted 5" }
    }

    crate::record_core! {
        #[derive(Debug, PartialEq, Eq)]
        struct Arity6 { f0: u8, f1: u8, f2: u8, f3: u8, f4: u8, f5: u8 }
        rule(f0, f1, f2, f3, f4, f5) {
            if *f0 <= *f1 && *f1 <= *f2 && *f2 <= *f3 && *f3 <= *f4 && *f4 <= *f5 {
                Ok(())
            } else {
                Err(Arity6Error::Unsorted)
            }
        }
        error Arity6Error { Unsorted => "unsorted 6" }
    }

    crate::record_core! {
        #[derive(Debug, PartialEq, Eq)]
        struct Arity7 { f0: u8, f1: u8, f2: u8, f3: u8, f4: u8, f5: u8, f6: u8 }
        rule(f0, f1, f2, f3, f4, f5, f6) {
            if *f0 <= *f1 && *f1 <= *f2 && *f2 <= *f3 && *f3 <= *f4 && *f4 <= *f5 && *f5 <= *f6
            {
                Ok(())
            } else {
                Err(Arity7Error::Unsorted)
            }
        }
        error Arity7Error { Unsorted => "unsorted 7" }
    }

    crate::record_core! {
        #[derive(Debug, PartialEq, Eq)]
        struct Arity8 { f0: u8, f1: u8, f2: u8, f3: u8, f4: u8, f5: u8, f6: u8, f7: u8 }
        rule(f0, f1, f2, f3, f4, f5, f6, f7) {
            if *f0 <= *f1
                && *f1 <= *f2
                && *f2 <= *f3
                && *f3 <= *f4
                && *f4 <= *f5
                && *f5 <= *f6
                && *f6 <= *f7
            {
                Ok(())
            } else {
                Err(Arity8Error::Unsorted)
            }
        }
        error Arity8Error { Unsorted => "unsorted 8" }
    }

    #[test]
    fn len_pair_pure_form_intersection_and_verified_traits() {
        assert_stable::<WitnessLenPair>();
        assert_eq!(size_of::<WitnessLenPair>(), size_of::<(usize, usize)>());
        assert_eq!(align_of::<WitnessLenPair>(), align_of::<(usize, usize)>());

        assert_eq!(
            WitnessLenPair::try_new(5, 2),
            Err(WitnessLenPairError::Inverted)
        );
        assert_eq!(
            WitnessLenPairError::Inverted.to_string(),
            "lower bound must not exceed upper bound"
        );

        let a = WitnessLenPair::try_new(1, 5).expect("1 <= 5");
        let b = WitnessLenPair::try_new(3, 8).expect("3 <= 8");
        let c = WitnessLenPair::try_new(6, 9).expect("6 <= 9");

        assert_eq!((*a.lo(), *a.hi()), (1, 5));
        assert_eq!(a.verified_clone(), a);
        assert!(a.verified_eq(&a));
        assert!(!a.verified_eq(&b));
        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a), Ordering::Equal);
        assert_eq!(a.into_parts(), (1, 5));

        // Exercise all intersection branches (overlap both orders + disjoint).
        let inter_ab = witness_len_intersection(&a, &b).expect("overlap [3, 5]");
        assert_eq!(inter_ab.into_parts(), (3, 5));
        let inter_ba = witness_len_intersection(&b, &a).expect("overlap [3, 5]");
        assert_eq!(inter_ba.into_parts(), (3, 5));
        assert_eq!(witness_len_intersection(&a, &c), None);

        // Exercise sealed PureFilter path.
        let pure_ok = witness_filter_is_pure((2, 4)).expect("2 <= 4");
        assert_eq!(pure_ok.into_inner(), (2, 4));
        assert_eq!(
            witness_filter_is_pure((4, 2)),
            Err(WitnessLenPairError::Inverted)
        );
        assert_eq!(witness_filter_refine_identity((2, 4)), Ok((2, 4)));
        assert_eq!(
            witness_filter_refine_identity((4, 2)),
            Err(WitnessLenPairError::Inverted)
        );
    }

    #[test]
    fn char_pair_pure_form_and_verified_traits() {
        assert_stable::<WitnessCharPair>();
        assert_eq!(
            WitnessCharPair::try_new('z', 'a'),
            Err(WitnessCharPairError::Inverted)
        );
        assert_eq!(
            WitnessCharPairError::Inverted.to_string(),
            "lower char must not exceed upper char"
        );

        let lo = WitnessCharPair::try_new('a', 'f').expect("'a' <= 'f'");
        let hi = WitnessCharPair::try_new('g', 'z').expect("'g' <= 'z'");
        assert_eq!((*lo.lo(), *lo.hi()), ('a', 'f'));
        assert_eq!(lo.verified_clone(), lo);
        assert!(lo.verified_eq(&lo));
        assert!(!lo.verified_eq(&hi));
        assert_eq!(lo.verified_cmp(&hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(&lo), Ordering::Greater);
        assert_eq!(lo.verified_cmp(&lo), Ordering::Equal);
        assert_eq!(witness_char_pair_ordered(lo), ('a', 'f'));
    }

    #[test]
    fn split_exec_spec_with_and_without_proof_equiv() {
        assert_stable::<WitnessWindow>();
        let bounds = WitnessLenPair::try_new(2, 5).expect("2 <= 5");

        // Short-circuit precedence: ZeroSpanRequired wins when require_non_empty && min_span == 0.
        let zero_err = witness_window_precedence(bounds, 0, true)
            .expect_err("zero min_span must fail when require_non_empty is true");
        assert_eq!(zero_err, WitnessWindowError::ZeroSpanRequired);
        assert_eq!(
            zero_err.to_string(),
            "min_span must be > 0 when require_non_empty is true"
        );

        // SpanTooSmall when require_non_empty is false (or min_span > 0) and span < min_span.
        let small_err =
            witness_window_precedence(bounds, 4, true).expect_err("span 3 < required 4 must fail");
        assert_eq!(
            small_err,
            WitnessWindowError::SpanTooSmall {
                actual: 3,
                required: 4
            }
        );
        assert_eq!(small_err.to_string(), "span 3 is smaller than required 4");

        // Valid construction (both require_non_empty true and false).
        let w1 = witness_window_precedence(bounds, 3, true).expect("span 3 >= 3");
        let w2 = witness_window_precedence(bounds, 0, false).expect("empty allowed");
        assert_eq!(*w1.bounds(), bounds);
        assert_eq!(*w1.min_span(), 3);
        assert!(*w1.require_non_empty());
        assert_eq!(w1.verified_clone(), w1);
        assert!(w1.verified_eq(&w1));
        assert!(!w1.verified_eq(&w2));
        assert_eq!(w1.into_parts(), (bounds, 3, true));
        assert_eq!(w2.into_parts(), (bounds, 0, false));

        // Split form without explicit proof_equiv.
        assert_stable::<WitnessAutoSplit>();
        assert_eq!(
            WitnessAutoSplit::try_new(7, 7),
            Err(WitnessAutoSplitError::Equal)
        );
        assert_eq!(
            WitnessAutoSplitError::Equal.to_string(),
            "a and b must differ"
        );
        let auto = WitnessAutoSplit::try_new(7, 8).expect("7 != 8");
        assert_eq!((*auto.a(), *auto.b()), (7, 8));
        assert_eq!(auto.into_parts(), (7, 8));
    }

    #[test]
    fn arities_four_to_six() {
        assert_eq!(Arity4::try_new(1, 0, 2, 3), Err(Arity4Error::Unsorted));
        assert_eq!(Arity4::try_new(1, 2, 1, 3), Err(Arity4Error::Unsorted));
        assert_eq!(Arity4::try_new(1, 2, 3, 2), Err(Arity4Error::Unsorted));
        assert_eq!(Arity4Error::Unsorted.to_string(), "unsorted 4");
        let a4 = Arity4::try_new(1, 2, 3, 4).expect("sorted");
        assert_eq!((*a4.f0(), *a4.f1(), *a4.f2(), *a4.f3()), (1, 2, 3, 4));
        assert_eq!(a4.into_parts(), (1, 2, 3, 4));

        assert_eq!(Arity5::try_new(2, 1, 2, 3, 4), Err(Arity5Error::Unsorted));
        assert_eq!(Arity5::try_new(1, 3, 2, 3, 4), Err(Arity5Error::Unsorted));
        assert_eq!(Arity5::try_new(1, 2, 4, 3, 4), Err(Arity5Error::Unsorted));
        assert_eq!(Arity5::try_new(1, 2, 3, 5, 4), Err(Arity5Error::Unsorted));
        assert_eq!(Arity5Error::Unsorted.to_string(), "unsorted 5");
        let a5 = Arity5::try_new(1, 2, 3, 4, 5).expect("sorted");
        assert_eq!(
            (*a5.f0(), *a5.f1(), *a5.f2(), *a5.f3(), *a5.f4()),
            (1, 2, 3, 4, 5)
        );
        assert_eq!(a5.into_parts(), (1, 2, 3, 4, 5));

        assert_eq!(
            Arity6::try_new(2, 1, 2, 3, 4, 5),
            Err(Arity6Error::Unsorted)
        );
        assert_eq!(
            Arity6::try_new(1, 3, 2, 3, 4, 5),
            Err(Arity6Error::Unsorted)
        );
        assert_eq!(
            Arity6::try_new(1, 2, 4, 3, 4, 5),
            Err(Arity6Error::Unsorted)
        );
        assert_eq!(
            Arity6::try_new(1, 2, 3, 5, 4, 5),
            Err(Arity6Error::Unsorted)
        );
        assert_eq!(
            Arity6::try_new(1, 2, 3, 4, 6, 5),
            Err(Arity6Error::Unsorted)
        );
        assert_eq!(Arity6Error::Unsorted.to_string(), "unsorted 6");
        let a6 = Arity6::try_new(1, 2, 3, 4, 5, 6).expect("sorted");
        assert_eq!(
            (*a6.f0(), *a6.f1(), *a6.f2(), *a6.f3(), *a6.f4(), *a6.f5()),
            (1, 2, 3, 4, 5, 6)
        );
        assert_eq!(a6.into_parts(), (1, 2, 3, 4, 5, 6));
    }

    #[test]
    fn arities_seven_and_eight() {
        assert_eq!(
            Arity7::try_new(2, 1, 2, 3, 4, 5, 6),
            Err(Arity7Error::Unsorted)
        );
        assert_eq!(
            Arity7::try_new(1, 3, 2, 3, 4, 5, 6),
            Err(Arity7Error::Unsorted)
        );
        assert_eq!(
            Arity7::try_new(1, 2, 4, 3, 4, 5, 6),
            Err(Arity7Error::Unsorted)
        );
        assert_eq!(
            Arity7::try_new(1, 2, 3, 5, 4, 5, 6),
            Err(Arity7Error::Unsorted)
        );
        assert_eq!(
            Arity7::try_new(1, 2, 3, 4, 6, 5, 6),
            Err(Arity7Error::Unsorted)
        );
        assert_eq!(
            Arity7::try_new(1, 2, 3, 4, 5, 7, 6),
            Err(Arity7Error::Unsorted)
        );
        assert_eq!(Arity7Error::Unsorted.to_string(), "unsorted 7");
        let a7 = Arity7::try_new(1, 2, 3, 4, 5, 6, 7).expect("sorted");
        assert_eq!(
            (
                *a7.f0(),
                *a7.f1(),
                *a7.f2(),
                *a7.f3(),
                *a7.f4(),
                *a7.f5(),
                *a7.f6(),
            ),
            (1, 2, 3, 4, 5, 6, 7)
        );
        assert_eq!(a7.into_parts(), (1, 2, 3, 4, 5, 6, 7));

        assert_eq!(
            Arity8::try_new(2, 1, 2, 3, 4, 5, 6, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(
            Arity8::try_new(1, 3, 2, 3, 4, 5, 6, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(
            Arity8::try_new(1, 2, 4, 3, 4, 5, 6, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(
            Arity8::try_new(1, 2, 3, 5, 4, 5, 6, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(
            Arity8::try_new(1, 2, 3, 4, 6, 5, 6, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(
            Arity8::try_new(1, 2, 3, 4, 5, 7, 6, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(
            Arity8::try_new(1, 2, 3, 4, 5, 6, 8, 7),
            Err(Arity8Error::Unsorted)
        );
        assert_eq!(Arity8Error::Unsorted.to_string(), "unsorted 8");
        let a8 = Arity8::try_new(1, 2, 3, 4, 5, 6, 7, 8).expect("sorted");
        assert_eq!(
            (
                *a8.f0(),
                *a8.f1(),
                *a8.f2(),
                *a8.f3(),
                *a8.f4(),
                *a8.f5(),
                *a8.f6(),
                *a8.f7(),
            ),
            (1, 2, 3, 4, 5, 6, 7, 8)
        );
        assert_eq!(a8.into_parts(), (1, 2, 3, 4, 5, 6, 7, 8));
    }
}
