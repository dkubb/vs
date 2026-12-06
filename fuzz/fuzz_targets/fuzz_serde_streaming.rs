#![no_main]

use arbitrary::Unstructured;
use chrono::{DateTime, NaiveDate, Utc};
use core::fmt;
use core::net::{IpAddr, SocketAddr};
use core::time::Duration;
use libfuzzer_sys::fuzz_target;
use rust_decimal::Decimal;
use serde::{Serialize, de::DeserializeOwned};
use std::collections::BTreeMap;
use url::Url;
use vs_core::{
    AllItems, AllKeys, AllMap, AllValues, And, AndCollection, AsciiAlphanumeric, DateTimeInRange,
    DecimalPositive, DecimalScale, DeserializeRule, Distinct, EachChar, Finite, FirstChar,
    HTTP_URL_MAX_LEN, HostPort, HttpUrl, IdentStart, IdentityKey, IndexBelow, LenBytes, LenChars,
    LenEntries, LenItems, NonEmpty, NonLoopback, NonMulticast, NonUnspecified, NotNan,
    NumericError, Refined, RelativePath, Sorted, StableModel, StringError, Trim, Within, date,
    decimal, define_pattern, duration, float_range,
};

define_pattern!(IdentPattern = r"^[A-Za-z][A-Za-z0-9_]{0,12}$");
define_pattern!(SchemePattern = r"http|https");

type ProbF32 = float_range!(0.0..=1.0);
type BandF64 = float_range!(-10.5..=10.5);
type PriceDecimal = decimal!(-100.25..=100.25);
type WindowDate = date!(2000 - 01 - 01..=2030 - 12 - 31);
type RetryDuration = duration!(100ms..=60s);
type WindowDateTime = DateTimeInRange<1_577_836_800, 1_893_456_000>;

fn check_rule<T, R>(bytes: &[u8])
where
    T: StableModel + Serialize + DeserializeOwned + PartialEq + fmt::Debug,
    R: for<'de> DeserializeRule<'de, T>,
    R::Error: fmt::Debug,
{
    let streamed = serde_json::from_slice::<Refined<T, R>>(bytes);
    let raw = serde_json::from_slice::<T>(bytes);
    match (raw, streamed) {
        (Ok(raw_val), streamed_res) => {
            let expected = Refined::<T, R>::try_new(raw_val);
            match (expected, streamed_res) {
                (Ok(exp), Ok(got)) => {
                    assert_eq!(exp.as_inner(), got.as_inner(), "streaming value mismatch");
                    let encoded = serde_json::to_vec(&got)
                        .expect("serializing valid Refined<T, R> must succeed");
                    let roundtripped = serde_json::from_slice::<Refined<T, R>>(&encoded)
                        .expect("round-trip deserialize must succeed");
                    assert_eq!(
                        got.as_inner(),
                        roundtripped.as_inner(),
                        "round-trip value mismatch"
                    );
                }
                (Err(_), Err(_)) => {}
                (Ok(exp), Err(err)) => {
                    panic!(
                        "streaming rejected valid value {:?} (err: {err}) on {:?}",
                        exp.as_inner(),
                        String::from_utf8_lossy(bytes)
                    );
                }
                (Err(err), Ok(got)) => {
                    panic!(
                        "streaming accepted invalid value {:?} (try_new err: {err:?}) on {:?}",
                        got.as_inner(),
                        String::from_utf8_lossy(bytes)
                    );
                }
            }
        }
        (Err(_), Ok(got)) => {
            panic!(
                "streaming accepted payload rejected by raw T::deserialize: {:?} on {:?}",
                got.as_inner(),
                String::from_utf8_lossy(bytes)
            );
        }
        (Err(_), Err(_)) => {}
    }
}

fn check_http_url(bytes: &[u8]) {
    let streamed = serde_json::from_slice::<Refined<Url, HttpUrl>>(bytes);
    let raw_str = serde_json::from_slice::<String>(bytes);

    match (raw_str, streamed) {
        (Ok(s), streamed_res) => {
            let parsed = HttpUrl::parse(&s);
            match (parsed, streamed_res) {
                (Ok(exp), Ok(got)) => {
                    assert_eq!(exp.as_inner(), got.as_inner(), "HttpUrl value mismatch");
                    let encoded = serde_json::to_vec(&got).expect("serialize HttpUrl");
                    let rt = serde_json::from_slice::<Refined<Url, HttpUrl>>(&encoded)
                        .expect("round-trip HttpUrl");
                    assert_eq!(got.as_inner(), rt.as_inner(), "HttpUrl round-trip mismatch");
                }
                (Err(_), Err(_)) => {}
                (Ok(exp), Err(err)) => {
                    panic!(
                        "HttpUrl streaming rejected valid URL {:?}: {err}",
                        exp.as_inner()
                    );
                }
                (Err(err), Ok(got)) => {
                    panic!(
                        "HttpUrl streaming accepted invalid URL {:?} (parse err: {err:?})",
                        got.as_inner()
                    );
                }
            }

            if s.len() > HTTP_URL_MAX_LEN {
                assert!(
                    serde_json::from_slice::<Refined<Url, HttpUrl>>(bytes).is_err(),
                    "HttpUrl streaming must enforce pre-parse byte cap"
                );
            } else if let Ok(raw_url) = serde_json::from_slice::<Url>(bytes) {
                let try_new = Refined::<Url, HttpUrl>::try_new(raw_url);
                let streamed_again = serde_json::from_slice::<Refined<Url, HttpUrl>>(bytes);
                assert_eq!(
                    try_new.is_ok(),
                    streamed_again.is_ok(),
                    "HttpUrl try_new vs streaming disagreement within length cap"
                );
                if let (Ok(a), Ok(b)) = (try_new, streamed_again) {
                    assert_eq!(a.as_inner(), b.as_inner());
                }
            }
        }
        (Err(_), Ok(got)) => {
            panic!(
                "HttpUrl streaming accepted non-string JSON: {:?}",
                got.as_inner()
            );
        }
        (Err(_), Err(_)) => {}
    }
}

fn check_decimal_scale(bytes: &[u8]) {
    check_rule::<Decimal, DecimalScale<2>>(bytes);
    if let (Ok(raw), Ok(got)) = (
        serde_json::from_slice::<Decimal>(bytes),
        serde_json::from_slice::<Refined<Decimal, DecimalScale<2>>>(bytes),
    ) {
        let exp = Refined::<Decimal, DecimalScale<2>>::try_new(raw).expect("agreed ok");
        assert_eq!(exp.as_inner().scale(), got.as_inner().scale());
    }
}

fn fuzz_string_rules(bytes: &[u8]) {
    check_rule::<String, LenBytes<1, 16>>(bytes);
    check_rule::<String, LenChars<2, 8>>(bytes);
    check_rule::<String, Trim<NonEmpty>>(bytes);
    check_rule::<String, Trim<LenChars<1, 8>>>(bytes);
    check_rule::<String, And<LenBytes<1, 16>, EachChar<AsciiAlphanumeric>>>(bytes);
    check_rule::<String, And<NonEmpty, FirstChar<IdentStart>>>(bytes);
    check_rule::<String, IdentPattern>(bytes);
    check_rule::<String, SchemePattern>(bytes);
    check_rule::<String, RelativePath>(bytes);
}

fn fuzz_vec_rules(bytes: &[u8]) {
    check_rule::<Vec<i32>, LenItems<0, 4>>(bytes);
    check_rule::<Vec<i32>, LenItems<1, 4>>(bytes);
    check_rule::<Vec<i32>, AndCollection<LenItems<1, 4>, AllItems<Within<-100, 100>>, NumericError>>(
        bytes,
    );
    check_rule::<Vec<i32>, And<LenItems<0, 4>, Sorted<IdentityKey>>>(bytes);
    check_rule::<Vec<i32>, And<LenItems<0, 4>, Distinct>>(bytes);
    check_rule::<Vec<String>, AndCollection<LenItems<1, 3>, AllItems<Trim<NonEmpty>>, StringError>>(
        bytes,
    );
}

fn fuzz_map_rules(bytes: &[u8]) {
    check_rule::<BTreeMap<i32, String>, LenEntries<0, 4>>(bytes);
    check_rule::<BTreeMap<i32, String>, LenEntries<1, 3>>(bytes);
    check_rule::<
        BTreeMap<i32, String>,
        AllMap<(
            LenEntries<1, 3>,
            AllKeys<Within<0, 50>>,
            AllValues<Trim<NonEmpty>>,
        )>,
    >(bytes);
    check_rule::<BTreeMap<i32, i32>, AllMap<(LenEntries<0, 4>, AllValues<Within<-10, 10>>)>>(bytes);
}

fn fuzz_scalar_and_foreign_rules(bytes: &[u8]) {
    check_rule::<i64, Within<-1000, 1000>>(bytes);
    check_rule::<usize, IndexBelow<16>>(bytes);
    check_rule::<f64, NotNan>(bytes);
    check_rule::<f64, Finite>(bytes);
    check_rule::<f64, BandF64>(bytes);
    check_rule::<f32, Finite>(bytes);
    check_rule::<f32, ProbF32>(bytes);
    check_rule::<Decimal, DecimalPositive>(bytes);
    check_decimal_scale(bytes);
    check_rule::<Decimal, PriceDecimal>(bytes);
    check_rule::<NaiveDate, WindowDate>(bytes);
    check_rule::<DateTime<Utc>, WindowDateTime>(bytes);
    check_http_url(bytes);
    check_rule::<IpAddr, NonLoopback>(bytes);
    check_rule::<IpAddr, NonUnspecified>(bytes);
    check_rule::<IpAddr, NonMulticast>(bytes);
    check_rule::<SocketAddr, HostPort<NonLoopback>>(bytes);
    check_rule::<Duration, RetryDuration>(bytes);
}

fn build_structured_json(u: &mut Unstructured<'_>, family: u8) -> Option<Vec<u8>> {
    match family % 10 {
        0 => {
            // Bounded / grammar string
            let s: String = u.arbitrary().ok()?;
            serde_json::to_vec(&s).ok()
        }
        1 => {
            // Vec<i32> with optional trailing garbage
            let len = usize::from(u.int_in_range(0u8..=8).ok()?);
            let mut vals = Vec::with_capacity(len);
            for _ in 0..len {
                vals.push(u.int_in_range(-200i32..=200).ok()?);
            }
            let mut bytes = serde_json::to_vec(&vals).ok()?;
            if u.ratio(1, 5).unwrap_or(false) {
                // Corrupt tail to exercise streaming early-reject before trailing syntax error.
                if let Some(last) = bytes.last_mut() {
                    *last = b',';
                }
                bytes.extend_from_slice(b"invalid]");
            }
            Some(bytes)
        }
        2 => {
            // Vec<String>
            let len = usize::from(u.int_in_range(0u8..=6).ok()?);
            let mut vals = Vec::with_capacity(len);
            for _ in 0..len {
                vals.push(u.arbitrary::<String>().ok()?);
            }
            serde_json::to_vec(&vals).ok()
        }
        3 => {
            // Raw JSON object with possible duplicate integer keys & string values
            let len = usize::from(u.int_in_range(0u8..=8).ok()?);
            let mut out = String::from("{");
            for idx in 0..len {
                if idx > 0 {
                    out.push(',');
                }
                let key = u.int_in_range(-5i32..=60).ok()?;
                let val = u.arbitrary::<String>().ok()?;
                let val_json = serde_json::to_string(&val).ok()?;
                out.push('"');
                out.push_str(&key.to_string());
                out.push_str("\":");
                out.push_str(&val_json);
            }
            if u.ratio(1, 5).unwrap_or(false) {
                out.push_str(",\"bad\":");
            } else {
                out.push('}');
            }
            Some(out.into_bytes())
        }
        4 => {
            // Raw JSON object with integer keys & integer values (including duplicates)
            let len = usize::from(u.int_in_range(0u8..=8).ok()?);
            let mut out = String::from("{");
            for idx in 0..len {
                if idx > 0 {
                    out.push(',');
                }
                let key = u.int_in_range(-3i32..=12).ok()?;
                let val = u.int_in_range(-20i32..=20).ok()?;
                out.push('"');
                out.push_str(&key.to_string());
                out.push_str("\":");
                out.push_str(&val.to_string());
            }
            out.push('}');
            Some(out.into_bytes())
        }
        5 => {
            // Numbers: integers, floats, and decimals
            let kind = u.int_in_range(0u8..=4).ok()?;
            match kind {
                0 => serde_json::to_vec(&u.arbitrary::<i64>().ok()?).ok(),
                1 => {
                    let f = u.arbitrary::<f64>().ok()?;
                    serde_json::to_vec(&f).ok()
                }
                2 => {
                    let mantissa = u.int_in_range(-200_000i64..=200_000).ok()?;
                    let scale = u.int_in_range(0u32..=6).ok()?;
                    let dec = Decimal::new(mantissa, scale);
                    serde_json::to_vec(&dec).ok()
                }
                3 => {
                    let n = u.int_in_range(0usize..=32).ok()?;
                    serde_json::to_vec(&n).ok()
                }
                _ => {
                    let s = u.arbitrary::<String>().ok()?;
                    serde_json::to_vec(&s).ok()
                }
            }
        }
        6 => {
            // Dates and DateTimes
            let year = u.int_in_range(1995i32..=2035).ok()?;
            let month = u.int_in_range(1u32..=12).ok()?;
            let day = u.int_in_range(1u32..=31).ok()?;
            if u.arbitrary::<bool>().ok()? {
                let s = format!("{year:04}-{month:02}-{day:02}");
                serde_json::to_vec(&s).ok()
            } else {
                let hour = u.int_in_range(0u32..=23).ok()?;
                let min = u.int_in_range(0u32..=59).ok()?;
                let sec = u.int_in_range(0u32..=60).ok()?;
                let s = format!("{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}Z");
                serde_json::to_vec(&s).ok()
            }
        }
        7 => {
            // URLs (including near/over HTTP_URL_MAX_LEN and leading spaces)
            let scheme = *u.choose(&["http", "https", "ftp", "file", "ws"]).ok()?;
            let prefix_spaces = if u.ratio(1, 8).unwrap_or(false) {
                " ".repeat(usize::from(u.int_in_range(0u16..=2100).ok()?))
            } else {
                String::new()
            };
            let userinfo = if u.ratio(1, 5).unwrap_or(false) {
                "user:pass@"
            } else {
                ""
            };
            let host = *u
                .choose(&["example.com", "localhost", "", "127.0.0.1"])
                .ok()?;
            let tail: String = u.arbitrary().ok()?;
            let frag = if u.ratio(1, 5).unwrap_or(false) {
                "#frag"
            } else {
                ""
            };
            let raw = format!("{prefix_spaces}{scheme}://{userinfo}{host}/{tail}{frag}");
            serde_json::to_vec(&raw).ok()
        }
        8 => {
            // IpAddr / SocketAddr
            let ip = if u.arbitrary::<bool>().ok()? {
                let octets: [u8; 4] = u.arbitrary().ok()?;
                format!("{}.{}.{}.{}", octets[0], octets[1], octets[2], octets[3])
            } else {
                (*u.choose(&["::1", "::", "ff02::1", "2001:db8::1"]).ok()?).to_string()
            };
            let s = if u.arbitrary::<bool>().ok()? {
                let port: u16 = u.arbitrary().ok()?;
                if ip.contains(':') {
                    format!("[{ip}]:{port}")
                } else {
                    format!("{ip}:{port}")
                }
            } else {
                ip
            };
            serde_json::to_vec(&s).ok()
        }
        _ => {
            // Duration JSON representation: {"secs": ..., "nanos": ...}
            let secs = u.int_in_range(0u64..=120).ok()?;
            let nanos = u.int_in_range(0u32..=1_000_000_005).ok()?;
            let s = format!("{{\"secs\":{secs},\"nanos\":{nanos}}}");
            Some(s.into_bytes())
        }
    }
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() {
        return;
    }
    let selector = data[0];
    let payload = &data[1..];

    // Mode 0: direct raw wire bytes against targeted rule group (crash/OOM + differential).
    if selector & 1 == 0 {
        match (selector >> 1) & 3 {
            0 => fuzz_string_rules(payload),
            1 => fuzz_vec_rules(payload),
            2 => fuzz_map_rules(payload),
            _ => fuzz_scalar_and_foreign_rules(payload),
        }
        return;
    }

    // Mode 1: structured JSON synthesis from Arbitrary bytes.
    let mut u = Unstructured::new(payload);
    let family = selector >> 1;
    let Some(json_bytes) = build_structured_json(&mut u, family) else {
        return;
    };

    match family % 10 {
        0 => fuzz_string_rules(&json_bytes),
        1 | 2 => fuzz_vec_rules(&json_bytes),
        3 | 4 => fuzz_map_rules(&json_bytes),
        _ => fuzz_scalar_and_foreign_rules(&json_bytes),
    }
});
