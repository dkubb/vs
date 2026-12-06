//! Feature-selected helper macro dispatch for `refinement!`, `record!`, and
//! `closed_set!` (`ARC-STRAT-01`, `ARC-L3-01`, `ARC-L3-02`, `L3-00`, `L4-01`).
//!
//! Consumer-facing macros MUST dispatch optional `serde` and `proptest` impls
//! through these `#[doc(hidden)]` helpers selected inside `vs-core`, never by
//! emitting `#[cfg(feature = "...")]` at a downstream call site (which would
//! inspect the consumer crate's own Cargo features instead of `vs-core`'s).
//!
//! `__vs_emit_serde!` is active under `#[cfg(feature = "serde")]` (`L4-01`)
//! and `__vs_emit_proptest!` is active under `#[cfg(feature = "proptest")]`
//! (`L4-02`); both expand to no-ops when their respective feature is disabled.

/// Internal helper macro emitting `serde` `Serialize`/`Deserialize` forwarding
/// when `vs-core`'s `serde` feature is enabled (`ARC-STRAT-01`, `ARC-L4-01`).
#[cfg(feature = "serde")]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_serde {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {
        impl $crate::__serde::Serialize for $ty
        where
            $inner: $crate::__serde::Serialize,
        {
            #[inline]
            fn serialize<S>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                $crate::__serde::Serialize::serialize(self.as_inner(), serializer)
            }
        }

        impl<'de> $crate::__serde::Deserialize<'de> for $ty
        where
            $rule: $crate::DeserializeRule<'de, $inner>,
        {
            #[inline]
            fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                let refined =
                    <$rule as $crate::DeserializeRule<'de, $inner>>::deserialize_refined(
                        deserializer,
                    )?;
                ::core::result::Result::Ok(Self::from_refined(refined))
            }
        }
    };
    (refinement_error_total $ty:ty, $inner:ty, $rule:ty, $error:ty $(,)?) => {
        impl $crate::__serde::Serialize for $ty
        where
            $inner: $crate::__serde::Serialize,
        {
            #[inline]
            fn serialize<S>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                $crate::__serde::Serialize::serialize(self.as_inner(), serializer)
            }
        }

        impl<'de> $crate::__serde::Deserialize<'de> for $ty
        where
            $inner: $crate::__serde::Deserialize<'de>,
            $rule: $crate::DeserializeRule<'de, $inner>,
            $error: ::core::fmt::Display,
        {
            #[inline]
            fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                let refined =
                    <$rule as $crate::DeserializeRule<'de, $inner>>::deserialize_refined_with_err(
                        deserializer,
                        <$error>::map_source,
                    )?;
                ::core::result::Result::Ok(Self::from_refined(refined))
            }
        }
    };
    (
        refinement_error_partial
        $ty:ty,
        $inner:ty,
        $rule:ty,
        $source:ty,
        $error:ty,
        [$($wire_arms:tt)*],
        [$residual:pat] $(,)?
    ) => {
        impl $crate::__serde::Serialize for $ty
        where
            $inner: $crate::__serde::Serialize,
        {
            #[inline]
            fn serialize<S>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                $crate::__serde::Serialize::serialize(self.as_inner(), serializer)
            }
        }

        impl<'de> $crate::__serde::Deserialize<'de> for $ty
        where
            $inner: $crate::__serde::Deserialize<'de>,
            $rule: $crate::DeserializeRule<'de, $inner>,
            $error: ::core::fmt::Display,
        {
            #[inline]
            fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                let refined =
                    <$rule as $crate::DeserializeRule<'de, $inner>>::deserialize_refined_with_err(
                        deserializer,
                        |__vs_err: $source| {
                            #[allow(
                                unused_imports,
                                unused_parens,
                                clippy::allow_attributes,
                                clippy::needless_borrow,
                                clippy::rest_pat_in_fully_bound_structs,
                                clippy::rest_pattern_accessible_field,
                                reason = "macro-generated wire error mapper handles single Display and [E; N] disjunction residuals"
                            )]
                            {
                                use $crate::boundary::serde::{
                                    FormatArrayWireError as _, FormatDisplayWireError as _,
                                };
                                match __vs_err {
                                    $($wire_arms)*
                                    __vs_raw @ ($residual) => {
                                        let __vs_wrap =
                                            $crate::boundary::serde::WireErrorRef(&__vs_raw);
                                        $crate::boundary::serde::MappedWireError::Source(
                                            (&__vs_wrap).format_wire_error(),
                                        )
                                    }
                                }
                            }
                        },
                    )?;
                ::core::result::Result::Ok(Self::from_refined(refined))
            }
        }
    };
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {
        impl $crate::__serde::Serialize for $ty
        where
            $raw: $crate::__serde::Serialize,
        {
            #[inline]
            fn serialize<S>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                $crate::__serde::Serialize::serialize(self.as_inner(), serializer)
            }
        }

        impl<'de> $crate::__serde::Deserialize<'de> for $ty
        where
            $rule: $crate::DeserializeRule<'de, $raw>,
        {
            #[inline]
            fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                let refined =
                    <$rule as $crate::DeserializeRule<'de, $raw>>::deserialize_refined(
                        deserializer,
                    )?;
                ::core::result::Result::Ok(Self::from_refined(refined))
            }
        }
    };
    (
        record_fields
        $name:ident,
        [$(($field:ident, $idx:tt)),+ $(,)?],
        [$($fty:ty),+ $(,)?],
        [$($field_variant:ident),+ $(,)?] $(,)?
    ) => {
        impl $crate::__serde::Serialize for $name
        where
            $($fty: $crate::__serde::Serialize,)+
        {
            #[inline]
            fn serialize<S>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                const FIELDS: &[&str] = &[$(stringify!($field)),+];
                let mut __vs_state = serializer.serialize_struct(stringify!($name), FIELDS.len())?;

                $(
                    $crate::__serde::ser::SerializeStruct::serialize_field(
                        &mut __vs_state,
                        stringify!($field),
                        self.$field(),
                    )?;
                )+

                $crate::__serde::ser::SerializeStruct::end(__vs_state)
            }
        }

        impl<'de> $crate::__serde::Deserialize<'de> for $name
        where
            $($fty: $crate::__serde::Deserialize<'de>,)+
        {
            #[allow(
                clippy::allow_attributes,
                clippy::too_many_lines,
                reason = "macro-generated record serde deserializer covers map and sequence wire forms"
            )]
            #[inline]
            fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                enum Field {
                    $($field_variant),+
                }

                struct FieldVisitor;

                impl<'de> $crate::__serde::de::Visitor<'de> for FieldVisitor {
                    type Value = Field;

                    fn expecting(
                        &self,
                        formatter: &mut ::core::fmt::Formatter<'_>,
                    ) -> ::core::fmt::Result {
                        formatter.write_str("record field")
                    }

                    fn visit_str<E>(self, value: &str) -> ::core::result::Result<Self::Value, E>
                    where
                        E: $crate::__serde::de::Error,
                    {
                        match value {
                            $(stringify!($field) => ::core::result::Result::Ok(Field::$field_variant),)+
                            _ => ::core::result::Result::Err(
                                $crate::__serde::de::Error::unknown_field(value, FIELDS),
                            ),
                        }
                    }
                }

                impl<'de> $crate::__serde::Deserialize<'de> for Field {
                    fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
                    where
                        D: $crate::__serde::Deserializer<'de>,
                    {
                        deserializer.deserialize_identifier(FieldVisitor)
                    }
                }

                struct RecordVisitor;

                impl<'de> $crate::__serde::de::Visitor<'de> for RecordVisitor
                where
                    $($fty: $crate::__serde::Deserialize<'de>,)+
                {
                    type Value = $name;

                    fn expecting(
                        &self,
                        formatter: &mut ::core::fmt::Formatter<'_>,
                    ) -> ::core::fmt::Result {
                        formatter.write_str(concat!("struct ", stringify!($name)))
                    }

                    fn visit_map<M>(
                        self,
                        mut __vs_map: M,
                    ) -> ::core::result::Result<Self::Value, M::Error>
                    where
                        M: $crate::__serde::de::MapAccess<'de>,
                    {
                        $(let mut $field: ::core::option::Option<$fty> = ::core::option::Option::None;)+

                        while let ::core::option::Option::Some(__vs_key) = __vs_map.next_key::<Field>()? {
                            match __vs_key {
                                $(
                                    Field::$field_variant => {
                                        if $field.is_some() {
                                            return ::core::result::Result::Err(
                                                $crate::__serde::de::Error::duplicate_field(
                                                    stringify!($field),
                                                ),
                                            );
                                        }
                                        let __vs_val: $fty = __vs_map.next_value()?;
                                        let _inserted = $field.insert(__vs_val);
                                    }
                                )+
                            }
                        }

                        $(
                            let ::core::option::Option::Some($field) = $field else {
                                return ::core::result::Result::Err(
                                    $crate::__serde::de::Error::missing_field(
                                        stringify!($field),
                                    ),
                                );
                            };
                        )+

                        $name::try_new($($field),+).map_err($crate::__serde::de::Error::custom)
                    }

                    fn visit_seq<A>(
                        self,
                        mut __vs_seq: A,
                    ) -> ::core::result::Result<Self::Value, A::Error>
                    where
                        A: $crate::__serde::de::SeqAccess<'de>,
                    {
                        const TRAILING_LEN: usize =
                            <[&str]>::len(&[$(stringify!($field),)+ ""]);
                        $(
                            let $field: $fty = __vs_seq.next_element()?.ok_or_else(|| {
                                $crate::__serde::de::Error::invalid_length($idx, &self)
                            })?;
                        )+

                        if __vs_seq
                            .next_element::<$crate::__serde::de::IgnoredAny>()?
                            .is_some()
                        {
                            return ::core::result::Result::Err(
                                $crate::__serde::de::Error::invalid_length(TRAILING_LEN, &self),
                            );
                        }

                        $name::try_new($($field),+).map_err($crate::__serde::de::Error::custom)
                    }
                }

                const FIELDS: &[&str] = &[$(stringify!($field)),+];
                deserializer.deserialize_struct(stringify!($name), FIELDS, RecordVisitor)
            }
        }
    };
    (closed_set $ty:ty $(,)?) => {
        impl $crate::__serde::Serialize for $ty {
            #[inline]
            fn serialize<S>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error>
            where
                S: $crate::__serde::Serializer,
            {
                $crate::serialize_closed_set(self, serializer)
            }
        }

        impl<'de> $crate::__serde::Deserialize<'de> for $ty {
            #[inline]
            fn deserialize<D>(deserializer: D) -> ::core::result::Result<Self, D::Error>
            where
                D: $crate::__serde::Deserializer<'de>,
            {
                $crate::deserialize_closed_set(deserializer)
            }
        }
    };
}

/// Internal helper macro (no-op when `vs-core`'s `serde` feature is disabled).
#[cfg(not(feature = "serde"))]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_serde {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {};
    (refinement_error_total $ty:ty, $inner:ty, $rule:ty, $error:ty $(,)?) => {};
    (
        refinement_error_partial
        $ty:ty,
        $inner:ty,
        $rule:ty,
        $source:ty,
        $error:ty,
        [$($wire_arms:tt)*],
        [$residual:pat] $(,)?
    ) => {};
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {};
    (
        record_fields
        $name:ident,
        [$(($field:ident, $idx:tt)),+ $(,)?],
        [$($fty:ty),+ $(,)?],
        [$($field_variant:ident),+ $(,)?] $(,)?
    ) => {};
    (closed_set $ty:ty $(,)?) => {};
}

/// Internal helper macro emitting `proptest::arbitrary::Arbitrary` forwarding
/// when `vs-core`'s `proptest` feature is enabled (`ARC-STRAT-01`, `ARC-L4-01`,
/// `VS-SCH-02`).
#[cfg(feature = "proptest")]
#[doc(hidden)]
#[macro_export]
macro_rules! __vs_emit_proptest {
    (refinement $ty:ty, $inner:ty, $rule:ty $(,)?) => {
        impl $crate::__proptest::arbitrary::Arbitrary for $ty
        where
            $ty: ::core::fmt::Debug + 'static,
            $inner: $crate::kernel::StableModel + ::core::fmt::Debug + 'static,
            $rule: $crate::ArbitraryRule<$inner> + 'static,
            <$rule as $crate::kernel::SpecRule<$inner>>::Error: ::core::fmt::Debug,
        {
            type Parameters = $crate::SizeProfile;
            type Strategy = $crate::__proptest::strategy::BoxedStrategy<Self>;

            #[inline]
            fn arbitrary_with(args: Self::Parameters) -> Self::Strategy {
                $crate::__proptest::strategy::Strategy::boxed(
                    $crate::__proptest::strategy::Strategy::prop_map(
                        $crate::profiled_refined::<$inner, $rule>(args),
                        Self::from_refined,
                    ),
                )
            }
        }
    };
    (record $ty:ty, $raw:ty, $rule:ty $(,)?) => {
        impl $crate::__proptest::arbitrary::Arbitrary for $ty
        where
            $ty: ::core::fmt::Debug + 'static,
            $raw: $crate::kernel::StableModel + $crate::__proptest::arbitrary::Arbitrary + 'static,
            <$raw as $crate::__proptest::arbitrary::Arbitrary>::Strategy: 'static,
            $rule: $crate::kernel::Rule<$raw> + 'static,
        {
            type Parameters = <$raw as $crate::__proptest::arbitrary::Arbitrary>::Parameters;
            type Strategy = $crate::__proptest::strategy::BoxedStrategy<Self>;

            #[inline]
            fn arbitrary_with(args: Self::Parameters) -> Self::Strategy {
                $crate::arbitrary_record::<$raw, $rule, Self>(args, Self::from_refined)
            }
        }
    };
    (closed_set $ty:ty $(,)?) => {
        impl $crate::__proptest::arbitrary::Arbitrary for $ty {
            type Parameters = ();
            type Strategy = $crate::__proptest::strategy::BoxedStrategy<Self>;

            #[inline]
            fn arbitrary_with(_args: Self::Parameters) -> Self::Strategy {
                $crate::arbitrary_closed_set::<Self>()
            }
        }
    };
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
    #[cfg(feature = "serde")]
    extern crate std;

    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Check, Filter, Model};
    use crate::primitive::closed_set_witnesses::WitnessStatus;
    use crate::primitive::numeric::{NumericError, Within};
    use alloc::string::ToString as _;
    use core::fmt::{self, Display, Formatter};

    #[derive(Debug, PartialEq, Eq)]
    struct SampleDomain(Refined<u32, Within<1, 10>>);

    impl SampleDomain {
        const fn as_inner(&self) -> &u32 {
            self.0.as_inner()
        }

        const fn from_refined(refined: Refined<u32, Within<1, 10>>) -> Self {
            Self(refined)
        }

        fn try_new(raw: u32) -> Result<Self, NumericError> {
            Refined::<u32, Within<1, 10>>::try_new(raw).map(Self::from_refined)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct SampleDomainError;

    impl SampleDomainError {
        const fn map_source(_err: NumericError) -> Self {
            Self
        }
    }

    impl Display for SampleDomainError {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("sample domain out of range")
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct SampleErrorDomain(Refined<u32, Within<1, 10>>);

    impl SampleErrorDomain {
        const fn as_inner(&self) -> &u32 {
            self.0.as_inner()
        }

        const fn from_refined(refined: Refined<u32, Within<1, 10>>) -> Self {
            Self(refined)
        }

        fn try_new(raw: u32) -> Result<Self, SampleDomainError> {
            Refined::<u32, Within<1, 10>>::try_new(raw)
                .map(Self::from_refined)
                .map_err(SampleDomainError::map_source)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum PartialSrcErr {
        Zero,
        WireOnly,
    }

    impl Model for PartialSrcErr {
        type M = Self;
    }

    impl Display for PartialSrcErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            match self {
                Self::Zero => f.write_str("raw zero"),
                Self::WireOnly => f.write_str("wire-only residual error"),
            }
        }
    }

    struct PartialSrcCheck;

    impl Check<u32> for PartialSrcCheck {
        type Error = PartialSrcErr;

        fn check(v: &u32) -> Result<(), PartialSrcErr> {
            if *v == 0 {
                Err(PartialSrcErr::Zero)
            } else if *v == u32::MAX {
                Err(PartialSrcErr::WireOnly)
            } else {
                Ok(())
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum SamplePartialError {
        Zero,
    }

    impl Display for SamplePartialError {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            match self {
                Self::Zero => f.write_str("mapped zero error"),
            }
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct SamplePartialErrorDomain(Refined<u32, Filter<PartialSrcCheck>>);

    impl SamplePartialErrorDomain {
        const fn as_inner(&self) -> &u32 {
            self.0.as_inner()
        }

        const fn from_refined(refined: Refined<u32, Filter<PartialSrcCheck>>) -> Self {
            Self(refined)
        }

        fn try_new(raw: u32) -> Result<Self, PartialSrcErr> {
            Refined::<u32, Filter<PartialSrcCheck>>::try_new(raw).map(Self::from_refined)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct PairErr;

    impl Model for PairErr {
        type M = Self;
    }

    impl Display for PairErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("lo must be <= hi")
        }
    }

    struct OrderedPairCheck;

    impl Check<(u32, u32)> for OrderedPairCheck {
        type Error = PairErr;

        fn check(v: &(u32, u32)) -> Result<(), PairErr> {
            if v.0 <= v.1 { Ok(()) } else { Err(PairErr) }
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct TupleRecord(Refined<(u32, u32), Filter<OrderedPairCheck>>);

    impl TupleRecord {
        const fn as_inner(&self) -> &(u32, u32) {
            self.0.as_inner()
        }

        const fn from_refined(refined: Refined<(u32, u32), Filter<OrderedPairCheck>>) -> Self {
            Self(refined)
        }

        fn try_new(lo: u32, hi: u32) -> Result<Self, PairErr> {
            Refined::<(u32, u32), Filter<OrderedPairCheck>>::try_new((lo, hi))
                .map(Self::from_refined)
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct NamedRecord {
        lo: u32,
        hi: u32,
    }

    impl NamedRecord {
        const fn lo(&self) -> &u32 {
            &self.lo
        }

        const fn hi(&self) -> &u32 {
            &self.hi
        }

        const fn try_new(lo: u32, hi: u32) -> Result<Self, PairErr> {
            if lo <= hi {
                Ok(Self { lo, hi })
            } else {
                Err(PairErr)
            }
        }
    }

    crate::__vs_emit_serde!(refinement SampleDomain, u32, Within<1, 10>);
    crate::__vs_emit_serde!(
        refinement_error_total SampleErrorDomain,
        u32,
        Within<1, 10>,
        SampleDomainError,
    );
    crate::__vs_emit_serde!(
        refinement_error_partial SamplePartialErrorDomain,
        u32,
        Filter<PartialSrcCheck>,
        PartialSrcErr,
        SamplePartialError,
        [PartialSrcErr::Zero => crate::boundary::serde::MappedWireError::Mapped(SamplePartialError::Zero),],
        [PartialSrcErr::WireOnly],
    );
    crate::__vs_emit_serde!(record TupleRecord, (u32, u32), Filter<OrderedPairCheck>);
    crate::__vs_emit_serde!(record_fields NamedRecord, [(lo, 0), (hi, 1)], [u32, u32], [Lo, Hi]);
    crate::__vs_emit_serde!(closed_set WitnessStatus);

    crate::__vs_emit_proptest!(refinement SampleDomain, u32, Within<1, 10>);
    crate::__vs_emit_proptest!(record TupleRecord, (u32, u32), Filter<OrderedPairCheck>);
    crate::__vs_emit_proptest!(closed_set WitnessStatus);

    #[test]
    fn feature_dispatch_macros_expand_cleanly_in_all_forms() {
        let domain = SampleDomain::try_new(5).expect("valid domain");
        assert_eq!(*domain.as_inner(), 5);
        let err_domain = SampleErrorDomain::try_new(5).expect("valid error domain");
        assert_eq!(*err_domain.as_inner(), 5);
        assert_eq!(SampleErrorDomain::try_new(0), Err(SampleDomainError));
        assert_eq!(SampleDomainError.to_string(), "sample domain out of range");
        let partial = SamplePartialErrorDomain::try_new(5).expect("valid partial domain");
        assert_eq!(*partial.as_inner(), 5);
        assert_eq!(
            SamplePartialErrorDomain::try_new(0),
            Err(PartialSrcErr::Zero)
        );
        assert_eq!(
            SamplePartialErrorDomain::try_new(u32::MAX),
            Err(PartialSrcErr::WireOnly)
        );
        assert_eq!(PartialSrcErr::Zero.to_string(), "raw zero");
        assert_eq!(
            PartialSrcErr::WireOnly.to_string(),
            "wire-only residual error"
        );
        assert_eq!(SamplePartialError::Zero.to_string(), "mapped zero error");
        let pair = TupleRecord::try_new(1, 3).expect("valid tuple record");
        assert_eq!(*pair.as_inner(), (1, 3));
        assert_eq!(TupleRecord::try_new(4, 3), Err(PairErr));
        let named = NamedRecord::try_new(2, 5).expect("valid named record");
        assert_eq!((*named.lo(), *named.hi()), (2, 5));
        assert_eq!(NamedRecord::try_new(5, 2), Err(PairErr));
        assert_eq!(PairErr.to_string(), "lo must be <= hi");
        assert_eq!(
            <WitnessStatus as crate::ClosedSet>::as_str(WitnessStatus::Active),
            "active"
        );
    }

    #[cfg(feature = "serde")]
    #[test]
    fn emitted_refinement_and_tuple_record_serde() {
        let domain = SampleDomain::try_new(7).expect("valid domain");
        let json = serde_json::to_string(&domain).expect("serialize domain");
        assert_eq!(json, "7");
        let round: SampleDomain = serde_json::from_str(&json).expect("deserialize domain");
        assert_eq!(round, domain);
        let bad_domain = serde_json::from_str::<SampleDomain>("0").expect_err("reject 0");
        assert!(bad_domain.to_string().contains("not in admissible range"));

        let err_domain = SampleErrorDomain::try_new(7).expect("valid error domain");
        let json = serde_json::to_string(&err_domain).expect("serialize error domain");
        assert_eq!(json, "7");
        let round: SampleErrorDomain =
            serde_json::from_str(&json).expect("deserialize error domain");
        assert_eq!(round, err_domain);
        let bad_type =
            serde_json::from_str::<SampleErrorDomain>(r#""nope""#).expect_err("reject string");
        assert!(bad_type.to_string().contains("invalid type: string"));
        let bad_range =
            serde_json::from_str::<SampleErrorDomain>("0").expect_err("reject out-of-range");
        assert!(bad_range.to_string().contains("sample domain out of range"));

        let partial = SamplePartialErrorDomain::try_new(7).expect("valid partial domain");
        let json = serde_json::to_string(&partial).expect("serialize partial domain");
        assert_eq!(json, "7");
        let round: SamplePartialErrorDomain =
            serde_json::from_str(&json).expect("deserialize partial domain");
        assert_eq!(round, partial);
        let bad_partial_type = serde_json::from_str::<SamplePartialErrorDomain>(r#""nope""#)
            .expect_err("reject string");
        assert!(
            bad_partial_type
                .to_string()
                .contains("invalid type: string")
        );
        let mapped_partial =
            serde_json::from_str::<SamplePartialErrorDomain>("0").expect_err("reject 0");
        assert!(mapped_partial.to_string().contains("mapped zero error"));
        let residual_partial = serde_json::from_str::<SamplePartialErrorDomain>("4294967295")
            .expect_err("reject wire-only residual");
        assert!(
            residual_partial
                .to_string()
                .contains("wire-only residual error")
        );

        let tuple = TupleRecord::try_new(2, 9).expect("valid tuple");
        let json = serde_json::to_string(&tuple).expect("serialize tuple");
        assert_eq!(json, "[2,9]");
        let round: TupleRecord = serde_json::from_str(&json).expect("deserialize tuple");
        assert_eq!(round, tuple);
        let bad_tuple = serde_json::from_str::<TupleRecord>("[9,2]").expect_err("reject inverted");
        assert!(bad_tuple.to_string().contains("lo must be <= hi"));
    }

    #[cfg(feature = "serde")]
    #[test]
    fn emitted_record_fields_serde() {
        struct FailAfterWrites {
            remaining_calls: usize,
        }

        impl std::io::Write for FailAfterWrites {
            fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                if let Some(next) = self.remaining_calls.checked_sub(1) {
                    self.remaining_calls = next;
                    Ok(buf.len())
                } else {
                    Err(std::io::Error::other("io limit"))
                }
            }

            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }

        let named = NamedRecord::try_new(3, 8).expect("valid named");
        let json = serde_json::to_string(&named).expect("serialize named");
        assert_eq!(json, r#"{"lo":3,"hi":8}"#);
        let round: NamedRecord = serde_json::from_str(&json).expect("deserialize named");
        assert_eq!(round, named);
        let from_seq: NamedRecord = serde_json::from_str("[3,8]").expect("deserialize seq");
        assert_eq!(from_seq, named);

        for (input, needle) in [
            ("[3]", "invalid length 1"),
            ("[]", "invalid length 0"),
            (r#"{"lo":3,"hi":8,"extra":1}"#, "unknown field `extra`"),
            (r#"{"lo":3,"lo":4,"hi":8}"#, "duplicate field `lo`"),
            (r#"{"lo":3,"hi":8,"hi":9}"#, "duplicate field `hi`"),
            (r#"{"lo":3}"#, "missing field `hi`"),
            (r#"{"hi":8}"#, "missing field `lo`"),
            (r#"{"lo":9,"hi":2}"#, "lo must be <= hi"),
            ("42", "expected struct NamedRecord"),
            (r#"{"lo":"x","hi":8}"#, "invalid type: string"),
            (r#"{"lo":3,"hi":"x"}"#, "invalid type: string"),
            (r#"["x",8]"#, "invalid type: string"),
            (r#"[3,"x"]"#, "invalid type: string"),
            ("[9,2]", "lo must be <= hi"),
            ("[3,8,9]", "invalid length 3, expected struct NamedRecord"),
            ("[3,8,", "EOF while parsing a value"),
        ] {
            let err = serde_json::from_str::<NamedRecord>(input)
                .expect_err("invalid NamedRecord wire input must fail");
            assert!(
                err.to_string().contains(needle),
                "input {input}: expected {needle:?} in {err}",
            );
        }

        serde_test::assert_de_tokens_error::<NamedRecord>(
            &[
                serde_test::Token::Seq { len: Some(3) },
                serde_test::Token::U32(3),
                serde_test::Token::U32(8),
                serde_test::Token::U32(9),
            ],
            "invalid length 3, expected struct NamedRecord",
        );

        serde_test::assert_de_tokens_error::<NamedRecord>(
            &[
                serde_test::Token::Map { len: Some(1) },
                serde_test::Token::I32(1),
            ],
            "invalid type: integer `1`, expected record field",
        );

        let mut failures = 0_usize;
        let mut successes = 0_usize;
        for calls in 0..20_usize {
            let mut writer = FailAfterWrites {
                remaining_calls: calls,
            };
            match serde_json::to_writer(&mut writer, &named) {
                Ok(()) => {
                    successes = successes.checked_add(1).expect("bounded");
                    std::io::Write::flush(&mut writer).expect("flush ok");
                }
                Err(err) => {
                    assert!(err.to_string().contains("io limit"));
                    failures = failures.checked_add(1).expect("bounded");
                }
            }
        }
        assert!(failures > 0);
        assert!(successes > 0);
    }

    #[cfg(feature = "serde")]
    #[test]
    fn emitted_closed_set_serde() {
        let status_json = serde_json::to_string(&WitnessStatus::Active).expect("serialize status");
        assert_eq!(status_json, r#""active""#);
        let round: WitnessStatus =
            serde_json::from_str(r#""pending""#).expect("deserialize status");
        assert_eq!(round, WitnessStatus::Pending);
        let bad_status = serde_json::from_str::<WitnessStatus>(r#""unknown""#)
            .expect_err("reject unknown status");
        assert!(bad_status.to_string().contains("invalid value \"unknown\""));
    }

    #[cfg(feature = "proptest")]
    #[test]
    fn emitted_proptest_impls_cover_refinement_record_and_closed_set() {
        use proptest::arbitrary::any;
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        let mut runner = TestRunner::default();

        let domain = any::<SampleDomain>()
            .new_tree(&mut runner)
            .expect("SampleDomain arbitrary")
            .current();
        assert!((1..=10).contains(domain.as_inner()));

        let tuple = any::<TupleRecord>()
            .new_tree(&mut runner)
            .expect("TupleRecord arbitrary")
            .current();
        let (lo, hi) = *tuple.as_inner();
        assert!(lo <= hi);

        let status = any::<WitnessStatus>()
            .new_tree(&mut runner)
            .expect("WitnessStatus arbitrary")
            .current();
        assert!(
            <WitnessStatus as crate::ClosedSet>::members()
                .iter()
                .any(|&(_, member)| member == status)
        );
    }
}
