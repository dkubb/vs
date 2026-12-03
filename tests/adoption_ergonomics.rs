//! Adoption ergonomics fixture (`VS-ID-03`, `ARC-L3-01`).
//!
//! Demonstrates two properties required by `VS-ID-03`:
//! 1. **Boilerplate reduction:** a `vs::refinement!` declaration produces the
//!    same nominal newtype, flat error enum, `Display`, `Error`, `TryFrom`, and
//!    `AsRef` surface as a hand-written implementation in a fraction of the
//!    code, while additionally attaching flat Verus specs and dead-arm proofs.
//! 2. **Opaque rule encapsulation across modules:** downstream callers in
//!    `mod consumer` construct, borrow, format, match errors on, and weaken
//!    external domain types (`domain::Handle`, `domain::ServicePort`,
//!    `domain::AnyPort`) without importing or naming any underlying rule or
//!    primitive error type.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on adoption ergonomics"
)]

/// Producer module defining domain types with `vs::refinement!` alongside a
/// hand-written equivalent for direct behavioral and LOC comparison.
mod domain {
    use core::error::Error;
    use core::fmt;

    use vs::primitive::{
        AsciiDigit, AsciiLowercase, CharEither, EachChar, LenChars, StringError, Within,
    };
    use vs::{And, refinement};

    // --- 1. Macro-declared domain types (concise declaration) ---
    refinement! {
        /// Any port number in `0..=60000`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub AnyPort: u16, Within<0, 60_000>;
        const try_new;
        impl Display;
    }

    refinement! {
        /// Non-zero service port (`1..=60000`) weakening to [`AnyPort`].
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub ServicePort: u16, Within<1, 60_000>;
        const try_new;
        impl Display;
        weaken into_any_port => AnyPort;
    }

    refinement! {
        /// Lowercase alphanumeric handle (`3..=16` chars) with flat error.
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub Handle: String, And<LenChars<3, 16>, EachChar<CharEither<AsciiLowercase, AsciiDigit>>>;
        impl Display;
        impl TryFrom<&str>;
        impl AsRef<str>;

        /// Flat domain error for [`Handle`].
        error StringError => pub HandleError {
            /// Character count outside `3..=16`.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count.
                actual: usize,
            }: "handle length {actual} not in 3..=16",
            /// Character outside `[a-z0-9]`.
            StringError::BadChar { offset } => BadChar {
                /// UTF-8 byte offset of offending character.
                offset: usize,
            }: "handle character at byte offset {offset} is not lowercase alphanumeric",
            unreachable StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }

    // --- 2. Hand-written equivalent of `Handle` + `HandleError` ---
    // Note how much manual boilerplate is required just for ordinary Rust,
    // even before writing a single Verus spec or dead-arm proof.

    /// Hand-written equivalent of [`Handle`].
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub struct HandHandle(String);

    /// Hand-written equivalent of [`HandleError`].
    #[derive(Debug, PartialEq, Eq)]
    pub enum HandHandleError {
        /// Character count outside `3..=16`.
        Length {
            /// Observed character count.
            actual: usize,
        },
        /// Character outside `[a-z0-9]`.
        BadChar {
            /// UTF-8 byte offset of offending character.
            offset: usize,
        },
    }

    impl fmt::Display for HandHandleError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::Length { actual } => write!(f, "handle length {actual} not in 3..=16"),
                Self::BadChar { offset } => {
                    write!(
                        f,
                        "handle character at byte offset {offset} is not lowercase alphanumeric",
                    )
                }
            }
        }
    }

    impl Error for HandHandleError {}

    impl HandHandle {
        /// Hand-written validating constructor matching [`Handle::try_new`].
        ///
        /// # Errors
        ///
        /// Returns [`HandHandleError`] on length or character violation.
        pub fn try_new(raw: String) -> Result<Self, HandHandleError> {
            let count = raw.chars().count();
            if !(3..=16).contains(&count) {
                return Err(HandHandleError::Length { actual: count });
            }
            for (offset, ch) in raw.char_indices() {
                if !ch.is_ascii_lowercase() && !ch.is_ascii_digit() {
                    return Err(HandHandleError::BadChar { offset });
                }
            }
            Ok(Self(raw))
        }

        /// Borrow inner `String`.
        #[must_use]
        pub const fn as_inner(&self) -> &String {
            &self.0
        }

        /// Consume and return inner `String`.
        #[must_use]
        pub fn into_inner(self) -> String {
            self.0
        }
    }

    impl fmt::Display for HandHandle {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&self.0, f)
        }
    }

    impl AsRef<String> for HandHandle {
        fn as_ref(&self) -> &String {
            self.as_inner()
        }
    }

    impl AsRef<str> for HandHandle {
        fn as_ref(&self) -> &str {
            self.as_inner().as_str()
        }
    }

    impl TryFrom<String> for HandHandle {
        type Error = HandHandleError;

        fn try_from(raw: String) -> Result<Self, Self::Error> {
            Self::try_new(raw)
        }
    }

    impl TryFrom<&str> for HandHandle {
        type Error = HandHandleError;

        fn try_from(raw: &str) -> Result<Self, Self::Error> {
            Self::try_new(raw.to_string())
        }
    }
}

/// Consumer module: imports ONLY the external domain types and error enum.
/// Notice zero imports of `vs`, any `Rule`, `Within`, `LenChars`, `EachChar`,
/// or `StringError`!
mod consumer {
    use super::domain::{AnyPort, Handle, HandleError, ServicePort};

    const HTTPS: ServicePort = match ServicePort::try_new(443) {
        Ok(port) => port,
        Err(_) => panic!("443 is a valid service port"),
    };

    /// Formats a greeting and widens a service port without ever naming rules.
    pub fn describe_endpoint(raw_handle: &str) -> Result<(String, AnyPort), HandleError> {
        let handle = Handle::try_from(raw_handle)?;
        let text = format!("{handle}:{}", HTTPS.as_inner());
        let widened: AnyPort = HTTPS.into_any_port();
        Ok((text, widened))
    }
}

#[test]
fn macro_declaration_matches_hand_written_behavior_across_inputs() {
    let inputs = [
        "",
        "ab",
        "abc",
        "user42",
        "BadCase",
        "bad-char",
        "0123456789abcdef",
        "0123456789abcdef0",
    ];

    for input in inputs {
        let macro_res = domain::Handle::try_from(input);
        let hand_res = domain::HandHandle::try_from(input);

        assert_eq!(
            macro_res.is_ok(),
            hand_res.is_ok(),
            "outcome mismatch on {input:?}"
        );
        if let (Ok(m), Ok(h)) = (macro_res, hand_res) {
            assert_eq!(m.as_inner(), h.as_inner());
            assert_eq!(m.to_string(), h.to_string());
            assert_eq!(
                <domain::Handle as AsRef<str>>::as_ref(&m),
                <domain::HandHandle as AsRef<str>>::as_ref(&h),
            );
            assert_eq!(m.into_inner(), h.into_inner());
        } else {
            let m_err = domain::Handle::try_from(input).unwrap_err();
            let h_err = domain::HandHandle::try_from(input).unwrap_err();
            assert_eq!(m_err.to_string(), h_err.to_string());
        }
    }
}

#[test]
fn downstream_consumer_uses_and_weakens_domain_types_without_naming_rules() {
    let (desc, port) = consumer::describe_endpoint("alice99").unwrap();
    assert_eq!(desc, "alice99:443");
    assert_eq!(*port.as_inner(), 443);

    let err = consumer::describe_endpoint("NO").unwrap_err();
    assert_eq!(err, domain::HandleError::Length { actual: 2 });

    let bad = consumer::describe_endpoint("alice_99").unwrap_err();
    assert_eq!(bad, domain::HandleError::BadChar { offset: 5 });
}
