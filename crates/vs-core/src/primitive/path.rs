//! Layer 1 portable sandbox-relative path validation (`ARC-L1-04`, `ARC-MIG-01`,
//! `VS-PRIM-05`, `VS-VERUS-02`, `VS-VERUS-04`, `DOG-06`).
//!
//! [`RelativePath`] and [`NormalRelativePath`] are pure filters sharing the
//! exact shipped check precedence:
//!
//! 1. **Empty rejection**: `""` -> [`PathError::Empty`].
//! 2. **Left-to-right character scan** with exact UTF-8 byte offsets:
//!    - Unicode control character (`Cc`: `U+0000..=U+001F` or
//!      `U+007F..=U+009F`, including NUL) -> [`PathError::ControlChar`].
//!    - Backslash (`\`, including Windows UNC `\\` prefixes) ->
//!      [`PathError::Backslash`].
//! 3. **Root rejection**: leading `/` or Windows drive-letter prefix (`X:` for
//!    ASCII alphabetic `X`) -> [`PathError::Absolute`].
//! 4. **Left-to-right `/` segment scan**:
//!    - empty segment (`//` or trailing `/`) -> [`PathError::EmptySegment`].
//!    - parent traversal (`..`) -> [`PathError::ParentTraversal`].
//!    - current-dir (`.`): admitted verbatim by [`RelativePath`], rejected as
//!      [`PathError::CurrentDir`] by [`NormalRelativePath`].
//!    - dot-prefixed normal segments (e.g. `.git`, `..foo`) are admitted
//!      verbatim by both rules.
//!
//! Because step 2 runs strictly before step 3, a mixed-failure input such as
//! `"/a\\b"` deterministically returns `PathError::Backslash { offset: 2 }`.
//!
//! [`NormalRelativePath`] strictly narrows [`RelativePath`] and implements
//! [`crate::kernel::laws::Implies`] into [`RelativePath`] across `String`,
//! `&str`, and `Cow<'_, str>` with a pure Verus proof and zero TCB.

use crate::kernel::laws::{Implies, PureFilter, unwrap_proved_some};
use crate::kernel::sealed::{EdgeSealed, PureSealed};
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq};
use crate::trusted_std::AlwaysValidGate;
use alloc::borrow::Cow;
use alloc::string::String;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_only)]
use vstd::utf8::{encode_utf8, encode_utf8_concat, encode_utf8_push};

verus! {

/// Logical specification model of [`PathError`] (`VS-CORE-05`, `VS-VERUS-02`).
///
/// Uses unbounded `nat` for offsets and segment indices so the specification
/// never truncates on arbitrary mathematical `Seq<char>` values while agreeing
/// losslessly with every runtime `usize` offset/index.
pub enum PathErrorModel {
    /// Empty input.
    Empty,
    /// Path is absolute (leading `/` or Windows drive prefix `X:`).
    Absolute,
    /// Segment at 0-based `index` equals `.` (current directory).
    CurrentDir {
        /// 0-based segment index after splitting on `/`.
        index: nat,
    },
    /// Segment at 0-based `index` equals `..`.
    ParentTraversal {
        /// 0-based segment index after splitting on `/`.
        index: nat,
    },
    /// Segment at 0-based `index` is empty.
    EmptySegment {
        /// 0-based segment index after splitting on `/`.
        index: nat,
    },
    /// Unicode control character (including NUL) at UTF-8 byte `offset`.
    ControlChar {
        /// UTF-8 byte offset of the offending character.
        offset: nat,
    },
    /// Backslash (`\`) at UTF-8 byte `offset`.
    Backslash {
        /// UTF-8 byte offset of the offending backslash.
        offset: nat,
    },
}

/// Errors common to path primitives (`VS-CORE-05`, `VS-PRIM-05`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum PathError {
    /// Empty input.
    Empty,
    /// Path is absolute: a `/`-rooted Unix path or a Windows drive-letter
    /// prefix (`C:`). A UNC `\\` prefix is rejected earlier as
    /// [`PathError::Backslash`].
    Absolute,
    /// A segment equal to `.` (current directory) is forbidden by
    /// [`NormalRelativePath`].
    CurrentDir {
        /// 0-based position of the `.` segment after splitting on `/`.
        index: usize,
    },
    /// A segment equal to `..` (parent traversal) is forbidden.
    ParentTraversal {
        /// 0-based position of the `..` segment after splitting on `/`.
        index: usize,
    },
    /// An empty segment (from `//` or a trailing `/`).
    EmptySegment {
        /// 0-based position of the empty segment.
        index: usize,
    },
    /// A control character (including NUL) appears in the path.
    ControlChar {
        /// UTF-8 byte offset of the control character.
        offset: usize,
    },
    /// A backslash (`\`) appears in the path.
    Backslash {
        /// UTF-8 byte offset of the backslash.
        offset: usize,
    },
}

impl Model for PathError {
    type M = PathErrorModel;

    open spec fn model(&self) -> PathErrorModel {
        match *self {
            Self::Empty => PathErrorModel::Empty,
            Self::Absolute => PathErrorModel::Absolute,
            Self::CurrentDir { index } => PathErrorModel::CurrentDir { index: index as nat },
            Self::ParentTraversal { index } => PathErrorModel::ParentTraversal {
                index: index as nat,
            },
            Self::EmptySegment { index } => PathErrorModel::EmptySegment { index: index as nat },
            Self::ControlChar { offset } => PathErrorModel::ControlChar { offset: offset as nat },
            Self::Backslash { offset } => PathErrorModel::Backslash { offset: offset as nat },
        }
    }
}

impl StableModel for PathError {

}

impl VerifiedClone for PathError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for PathError {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::Empty, Self::Empty) | (Self::Absolute, Self::Absolute) => true,
            (Self::CurrentDir { index: a }, Self::CurrentDir { index: b })
            | (Self::ParentTraversal { index: a }, Self::ParentTraversal { index: b })
            | (Self::EmptySegment { index: a }, Self::EmptySegment { index: b })
            | (Self::ControlChar { offset: a }, Self::ControlChar { offset: b })
            | (Self::Backslash { offset: a }, Self::Backslash { offset: b }) => *a == *b,
            (
                Self::Empty
                | Self::Absolute
                | Self::CurrentDir { .. }
                | Self::ParentTraversal { .. }
                | Self::EmptySegment { .. }
                | Self::ControlChar { .. }
                | Self::Backslash { .. },
                _,
            ) => false,
        }
    }
}

// ─── Exact 4-stage RelativePath specification ────────────────────────────────
/// Specification predicate matching Rust's `char::is_control` (Unicode General
/// Category `Cc`: `U+0000..=U+001F` and `U+007F..=U+009F`).
pub open spec fn spec_is_control_char(c: char) -> bool {
    let cp = c as u32;
    cp <= 0x1F || (0x7F <= cp && cp <= 0x9F)
}

/// Specification predicate matching ASCII alphabetic letters (`A..=Z` or `a..=z`).
pub open spec fn spec_is_ascii_alpha(c: char) -> bool {
    let cp = c as u32;
    (0x41 <= cp && cp <= 0x5A) || (0x61 <= cp && cp <= 0x7A)
}

/// Stage 2 specification: left-to-right scan for control characters or
/// backslashes, reporting the first offending character's exact UTF-8 byte
/// offset.
pub open spec fn spec_scan_forbidden_from(chars: Seq<char>, idx: int) -> Option<PathErrorModel>
    decreases chars.len() - idx,
{
    if idx < 0 || idx >= chars.len() {
        None
    } else if spec_is_control_char(chars[idx]) {
        Some(PathErrorModel::ControlChar { offset: encode_utf8(chars.subrange(0, idx)).len() })
    } else if chars[idx] == '\\' {
        Some(PathErrorModel::Backslash { offset: encode_utf8(chars.subrange(0, idx)).len() })
    } else {
        spec_scan_forbidden_from(chars, idx + 1)
    }
}

/// Stage 3 specification: leading `/` or Windows drive-letter prefix (`X:`).
pub open spec fn spec_is_absolute_path(chars: Seq<char>) -> bool {
    (chars.len() >= 1 && chars[0] == '/') || (chars.len() >= 2 && spec_is_ascii_alpha(chars[0])
        && chars[1] == ':')
}

/// Finite 4-state classifier tracking the current `/`-delimited segment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum PathSegState {
    /// Zero characters seen in the current segment.
    Empty,
    /// Current segment is `"."`.
    OneDot,
    /// Current segment is `".."`.
    TwoDots,
    /// Current segment is any other non-empty sequence of non-`/` characters.
    Other,
}

/// Single-character transition for [`PathSegState`] on a non-`/` character.
pub open spec fn spec_seg_step(state: PathSegState, c: char) -> PathSegState {
    match (state, c) {
        (PathSegState::Empty, '.') => PathSegState::OneDot,
        (PathSegState::OneDot, '.') => PathSegState::TwoDots,
        _ => PathSegState::Other,
    }
}

/// Stage 4 specification: left-to-right `/` segment scan rejecting empty
/// segments and `..` segments, and rejecting `.` segments iff
/// `reject_current_dir` is `true`.
pub open spec fn spec_scan_segments_mode_from(
    chars: Seq<char>,
    idx: int,
    seg_idx: nat,
    state: PathSegState,
    reject_current_dir: bool,
) -> Option<PathErrorModel>
    decreases chars.len() - idx,
{
    if idx < 0 || idx >= chars.len() {
        match state {
            PathSegState::Empty => Some(PathErrorModel::EmptySegment { index: seg_idx }),
            PathSegState::OneDot => if reject_current_dir {
                Some(PathErrorModel::CurrentDir { index: seg_idx })
            } else {
                None
            },
            PathSegState::TwoDots => Some(PathErrorModel::ParentTraversal { index: seg_idx }),
            PathSegState::Other => None,
        }
    } else if chars[idx] == '/' {
        match state {
            PathSegState::Empty => Some(PathErrorModel::EmptySegment { index: seg_idx }),
            PathSegState::OneDot => if reject_current_dir {
                Some(PathErrorModel::CurrentDir { index: seg_idx })
            } else {
                spec_scan_segments_mode_from(
                    chars,
                    idx + 1,
                    seg_idx + 1,
                    PathSegState::Empty,
                    reject_current_dir,
                )
            },
            PathSegState::TwoDots => Some(PathErrorModel::ParentTraversal { index: seg_idx }),
            PathSegState::Other => spec_scan_segments_mode_from(
                chars,
                idx + 1,
                seg_idx + 1,
                PathSegState::Empty,
                reject_current_dir,
            ),
        }
    } else {
        spec_scan_segments_mode_from(
            chars,
            idx + 1,
            seg_idx,
            spec_seg_step(state, chars[idx]),
            reject_current_dir,
        )
    }
}

/// Stage 4 specification for [`RelativePath`]: left-to-right `/` segment scan
/// rejecting empty segments and `..` segments while admitting `.` and all
/// other segments.
pub open spec fn spec_scan_segments_from(
    chars: Seq<char>,
    idx: int,
    seg_idx: nat,
    state: PathSegState,
) -> Option<PathErrorModel> {
    spec_scan_segments_mode_from(chars, idx, seg_idx, state, false)
}

/// Stage 4 specification for [`NormalRelativePath`]: left-to-right `/` segment
/// scan rejecting empty segments, `.` segments, and `..` segments.
pub open spec fn spec_scan_normal_segments_from(
    chars: Seq<char>,
    idx: int,
    seg_idx: nat,
    state: PathSegState,
) -> Option<PathErrorModel> {
    spec_scan_segments_mode_from(chars, idx, seg_idx, state, true)
}

/// Complete deterministic 4-stage specification parameterized by whether `.`
/// segments are rejected (`reject_current_dir`).
pub open spec fn spec_path_check(chars: Seq<char>, reject_current_dir: bool) -> Option<
    PathErrorModel,
> {
    if chars.len() == 0 {
        Some(PathErrorModel::Empty)
    } else {
        match spec_scan_forbidden_from(chars, 0) {
            Some(err) => Some(err),
            None => if spec_is_absolute_path(chars) {
                Some(PathErrorModel::Absolute)
            } else {
                spec_scan_segments_mode_from(chars, 0, 0, PathSegState::Empty, reject_current_dir)
            },
        }
    }
}

/// Complete deterministic 4-stage specification of [`RelativePath`]:
/// `None` iff admissible, `Some(err)` with the exact first rejection otherwise.
pub open spec fn spec_relative_path_check(chars: Seq<char>) -> Option<PathErrorModel> {
    spec_path_check(chars, false)
}

/// Admissibility predicate for [`RelativePath`].
pub open spec fn spec_relative_path_admits(chars: Seq<char>) -> bool {
    spec_relative_path_check(chars).is_none()
}

/// Deterministic error projection for [`RelativePath`].
pub open spec fn spec_relative_path_error(chars: Seq<char>) -> PathErrorModel {
    match spec_relative_path_check(chars) {
        Some(err) => err,
        None => PathErrorModel::Empty,
    }
}

/// Complete deterministic 4-stage specification of [`NormalRelativePath`]:
/// `None` iff admissible, `Some(err)` with the exact first rejection otherwise.
pub open spec fn spec_normal_relative_path_check(chars: Seq<char>) -> Option<PathErrorModel> {
    spec_path_check(chars, true)
}

/// Admissibility predicate for [`NormalRelativePath`].
pub open spec fn spec_normal_relative_path_admits(chars: Seq<char>) -> bool {
    spec_normal_relative_path_check(chars).is_none()
}

/// Deterministic error projection for [`NormalRelativePath`].
pub open spec fn spec_normal_relative_path_error(chars: Seq<char>) -> PathErrorModel {
    match spec_normal_relative_path_check(chars) {
        Some(err) => err,
        None => PathErrorModel::Empty,
    }
}

proof fn lemma_normal_segments_implies_relative_segments(
    chars: Seq<char>,
    idx: int,
    seg_idx: nat,
    state: PathSegState,
)
    requires
        spec_scan_segments_mode_from(chars, idx, seg_idx, state, true).is_none(),
    ensures
        spec_scan_segments_mode_from(chars, idx, seg_idx, state, false).is_none(),
    decreases chars.len() - idx,
{
    if 0 <= idx < chars.len() {
        if chars[idx] == '/' {
            lemma_normal_segments_implies_relative_segments(
                chars,
                idx + 1,
                seg_idx + 1,
                PathSegState::Empty,
            );
        } else {
            lemma_normal_segments_implies_relative_segments(
                chars,
                idx + 1,
                seg_idx,
                spec_seg_step(state, chars[idx]),
            );
        }
    }
}

/// Every admitted [`NormalRelativePath`] is also an admitted [`RelativePath`].
pub proof fn lemma_normal_relative_path_implies_relative(chars: Seq<char>)
    requires
        spec_normal_relative_path_admits(chars),
    ensures
        spec_relative_path_admits(chars),
{
    lemma_normal_segments_implies_relative_segments(chars, 0, 0, PathSegState::Empty);
}

// ─── Structural theorems & mixed-failure proof witness ───────────────────────
proof fn lemma_scan_forbidden_none_implies_clean(chars: Seq<char>, idx: int, target: int)
    requires
        0 <= idx <= target < chars.len(),
        spec_scan_forbidden_from(chars, idx).is_none(),
    ensures
        !spec_is_control_char(chars[target]),
        chars[target] != '\\',
    decreases target - idx,
{
    if idx < target {
        lemma_scan_forbidden_none_implies_clean(chars, idx + 1, target);
    }
}

/// Every admitted [`RelativePath`] is non-empty, free of control characters
/// and backslashes, and neither Unix-rooted nor Windows drive-prefixed.
pub proof fn lemma_relative_path_admitted_facts(chars: Seq<char>)
    requires
        spec_relative_path_admits(chars),
    ensures
        chars.len() > 0,
        !spec_is_absolute_path(chars),
        forall|i: int|
            0 <= i < chars.len() ==> (!spec_is_control_char(#[trigger] chars[i]) && chars[i]
                != '\\'),
{
    assert forall|i: int| 0 <= i < chars.len() implies (!spec_is_control_char(#[trigger] chars[i])
        && chars[i] != '\\') by {
        lemma_scan_forbidden_none_implies_clean(chars, 0, i);
    };
}

/// Formal mixed-failure witness (`ARC-L1-04`): `"/a\\b"` triggers
/// `Backslash { offset: 2 }` rather than `Absolute`, proving stage 2
/// (character scan) precedes stage 3 (root checks).
pub proof fn lemma_mixed_failure_slash_backslash_witness()
    ensures
        spec_relative_path_check(seq!['/', 'a', '\\', 'b']) == Some(
            PathErrorModel::Backslash { offset: 2 },
        ),
{
    let s = seq!['/', 'a', '\\', 'b'];
    assert(s.subrange(0, 2) =~= seq!['/', 'a']);
    assert(seq!['/', 'a'] =~= Seq::<char>::empty().push('/').push('a'));
    encode_utf8_push(Seq::<char>::empty(), '/');
    encode_utf8_push(Seq::<char>::empty().push('/'), 'a');
    assert(encode_utf8(s.subrange(0, 2)).len() == 2);
    assert(!spec_is_control_char(s[0]) && s[0] != '\\');
    assert(!spec_is_control_char(s[1]) && s[1] != '\\');
    assert(!spec_is_control_char(s[2]) && s[2] == '\\');
    assert(spec_scan_forbidden_from(s, 2) == Some(PathErrorModel::Backslash { offset: 2 }));
    assert(spec_scan_forbidden_from(s, 1) == spec_scan_forbidden_from(s, 2));
    assert(spec_scan_forbidden_from(s, 0) == spec_scan_forbidden_from(s, 1));
}

// ─── Verified executable helpers ─────────────────────────────────────────────
#[expect(
    clippy::as_conversions,
    reason = "char -> u32 scalar conversion is total and lossless in Rust"
)]
#[inline]
const fn is_control_char(c: char) -> (ok: bool)
    ensures
        ok == spec_is_control_char(c),
{
    let cp = c as u32;
    cp <= 0x1F || (cp >= 0x7F && cp <= 0x9F)
}

#[expect(
    clippy::as_conversions,
    reason = "char -> u32 scalar conversion is total and lossless in Rust"
)]
#[inline]
const fn is_ascii_alpha(c: char) -> (ok: bool)
    ensures
        ok == spec_is_ascii_alpha(c),
{
    let cp = c as u32;
    (cp >= 0x41 && cp <= 0x5A) || (cp >= 0x61 && cp <= 0x7A)
}

#[inline]
const fn seg_step(state: PathSegState, c: char) -> (next: PathSegState)
    ensures
        next == spec_seg_step(state, c),
{
    match (state, c) {
        (PathSegState::Empty, '.') => PathSegState::OneDot,
        (PathSegState::OneDot, '.') => PathSegState::TwoDots,
        _ => PathSegState::Other,
    }
}

fn scan_forbidden(s: &str) -> (res: Result<(), PathError>)
    ensures
        res.is_ok() <==> spec_scan_forbidden_from(s@, 0).is_none(),
        match res {
            Ok(()) => true,
            Err(e) => spec_scan_forbidden_from(s@, 0) == Some(e.model()),
        },
{
    let bytes = s.as_bytes();
    let _byte_len = bytes.len();
    let mut iter = s.chars();
    let mut byte_pos: usize = 0;
    let ghost mut char_idx: int = 0;

    loop
        invariant
            _byte_len as int == s.spec_bytes().len(),
            0 <= char_idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(char_idx, s@.len() as int),
            byte_pos as int == encode_utf8(s@.subrange(0, char_idx)).len(),
            byte_pos <= _byte_len,
            spec_scan_forbidden_from(s@, 0) == spec_scan_forbidden_from(s@, char_idx),
        decreases s@.len() - char_idx,
    {
        if let Some(c) = iter.next() {
            proof {
                assert(c == s@[char_idx]);
            }
            if is_control_char(c) {
                return Err(PathError::ControlChar { offset: byte_pos });
            }
            if c == '\\' {
                return Err(PathError::Backslash { offset: byte_pos });
            }
            let step = c.len_utf8();
            proof {
                assert(s@.subrange(0, char_idx).push(c) =~= s@.subrange(0, char_idx + 1));
                encode_utf8_push(s@.subrange(0, char_idx), c);
                assert(s@.subrange(0, char_idx + 1) + s@.subrange(char_idx + 1, s@.len() as int)
                    =~= s@);
                encode_utf8_concat(
                    s@.subrange(0, char_idx + 1),
                    s@.subrange(char_idx + 1, s@.len() as int),
                );
                assert(byte_pos as int + step as int == encode_utf8(
                    s@.subrange(0, char_idx + 1),
                ).len());
                assert(byte_pos as int + step as int <= _byte_len as int);
                char_idx = char_idx + 1;
                assert(iter.remaining() =~= s@.subrange(char_idx, s@.len() as int));
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "Verus proves byte_pos + step <= _byte_len <= usize::MAX"
            )]
            let next_byte_pos = byte_pos + step;
            byte_pos = next_byte_pos;
        } else {
            return Ok(());
        }
    }
}

fn check_absolute(s: &str) -> (res: Result<(), PathError>)
    requires
        s@.len() >= 1,
    ensures
        res.is_ok() <==> !spec_is_absolute_path(s@),
        match res {
            Ok(()) => true,
            Err(e) => e.model() == PathErrorModel::Absolute,
        },
{
    let mut iter = s.chars();
    let c0 = unwrap_proved_some(iter.next());
    if c0 == '/' {
        Err(PathError::Absolute)
    } else if is_ascii_alpha(c0) {
        match iter.next() {
            Some(':') => Err(PathError::Absolute),
            Some(_) | None => Ok(()),
        }
    } else {
        Ok(())
    }
}

fn scan_segments(s: &str, reject_current_dir: bool) -> (res: Result<(), PathError>)
    ensures
        res.is_ok() <==> spec_scan_segments_mode_from(
            s@,
            0,
            0,
            PathSegState::Empty,
            reject_current_dir,
        ).is_none(),
        match res {
            Ok(()) => true,
            Err(e) => spec_scan_segments_mode_from(
                s@,
                0,
                0,
                PathSegState::Empty,
                reject_current_dir,
            ) == Some(e.model()),
        },
{
    let bytes = s.as_bytes();
    let _byte_len = bytes.len();
    let mut iter = s.chars();
    let mut seg_idx: usize = 0;
    let mut state = PathSegState::Empty;
    let ghost mut char_idx: int = 0;
    let ghost mut byte_pos: int = 0;

    loop
        invariant
            _byte_len as int == s.spec_bytes().len(),
            0 <= char_idx <= s@.len(),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == s@.subrange(char_idx, s@.len() as int),
            byte_pos == encode_utf8(s@.subrange(0, char_idx)).len(),
            byte_pos <= _byte_len as int,
            seg_idx as int <= byte_pos,
            spec_scan_segments_mode_from(s@, 0, 0, PathSegState::Empty, reject_current_dir)
                == spec_scan_segments_mode_from(
                s@,
                char_idx,
                seg_idx as nat,
                state,
                reject_current_dir,
            ),
        decreases s@.len() - char_idx,
    {
        if let Some(c) = iter.next() {
            let _step = c.len_utf8();
            proof {
                assert(c == s@[char_idx]);
                assert(s@.subrange(0, char_idx).push(c) =~= s@.subrange(0, char_idx + 1));
                encode_utf8_push(s@.subrange(0, char_idx), c);
                assert(s@.subrange(0, char_idx + 1) + s@.subrange(char_idx + 1, s@.len() as int)
                    =~= s@);
                encode_utf8_concat(
                    s@.subrange(0, char_idx + 1),
                    s@.subrange(char_idx + 1, s@.len() as int),
                );
                assert(byte_pos + _step as int == encode_utf8(s@.subrange(0, char_idx + 1)).len());
                assert(byte_pos + _step as int <= _byte_len as int);
                assert(_step >= 1);
            }
            let next_state = if c == '/' {
                match state {
                    PathSegState::Empty => {
                        return Err(PathError::EmptySegment { index: seg_idx });
                    },
                    PathSegState::OneDot if reject_current_dir => {
                        return Err(PathError::CurrentDir { index: seg_idx });
                    },
                    PathSegState::TwoDots => {
                        return Err(PathError::ParentTraversal { index: seg_idx });
                    },
                    PathSegState::OneDot | PathSegState::Other => {
                        #[expect(
                            clippy::arithmetic_side_effects,
                            reason = "Verus proves seg_idx < _byte_len <= usize::MAX"
                        )]
                        let next_seg = seg_idx + 1;
                        seg_idx = next_seg;
                        PathSegState::Empty
                    },
                }
            } else {
                seg_step(state, c)
            };
            proof {
                char_idx = char_idx + 1;
                byte_pos = byte_pos + _step as int;
                assert(iter.remaining() =~= s@.subrange(char_idx, s@.len() as int));
            }
            state = next_state;
        } else {
            return match state {
                PathSegState::Empty => Err(PathError::EmptySegment { index: seg_idx }),
                PathSegState::OneDot if reject_current_dir => Err(
                    PathError::CurrentDir { index: seg_idx },
                ),
                PathSegState::TwoDots => Err(PathError::ParentTraversal { index: seg_idx }),
                PathSegState::OneDot | PathSegState::Other => Ok(()),
            };
        }
    }
}

/// Validate a string slice against the exact 4-stage path contract, rejecting
/// `.` segments iff `reject_current_dir` is `true`.
fn check_path_str(s: &str, reject_current_dir: bool) -> (res: Result<(), PathError>)
    ensures
        res.is_ok() <==> spec_path_check(s@, reject_current_dir).is_none(),
        match res {
            Ok(()) => true,
            Err(e) => spec_path_check(s@, reject_current_dir) == Some(e.model()),
        },
{
    if s.is_empty() {
        Err(PathError::Empty)
    } else {
        match scan_forbidden(s) {
            Err(err) => Err(err),
            Ok(()) => match check_absolute(s) {
                Err(err) => Err(err),
                Ok(()) => scan_segments(s, reject_current_dir),
            },
        }
    }
}

// ─── RelativePath rule ───────────────────────────────────────────────────────
/// String is a portable forward-slash-segmented relative path with no `..`,
/// no empty segments, no backslashes, and no control characters (`VS-PRIM-05`).
///
/// Supports `String`, `&str`, and `Cow<'_, str>` with zero `'static` bound
/// (`VS-CORE-04`). Pure filter: `.` segments pass through verbatim.
///
/// # Examples
///
/// ```
/// use vs_core::{PathError, Refined, RelativePath};
///
/// let ok: Refined<String, RelativePath> = Refined::try_new("src/main.rs".to_string()).unwrap();
/// assert_eq!(ok.as_inner(), "src/main.rs");
///
/// // Borrowed `&str` carrier works with zero allocation.
/// let borrowed: Refined<&str, RelativePath> = Refined::try_new("./README.md").unwrap();
/// assert_eq!(*borrowed.as_inner(), "./README.md");
///
/// // Mixed failure: character scan precedes root checks.
/// let mixed = Refined::<&str, RelativePath>::try_new("/a\\b").unwrap_err();
/// assert_eq!(mixed, PathError::Backslash { offset: 2 });
/// ```
pub struct RelativePath;

impl SpecRule<String> for RelativePath {
    type Error = PathError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_relative_path_admits(raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_relative_path_admits(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> PathErrorModel {
        spec_relative_path_error(raw)
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<String> for RelativePath {
    #[inline]
    fn refine(raw: String) -> (res: Result<String, PathError>) {
        match check_path_str(raw.as_str(), false) {
            Ok(()) => Ok(raw),
            Err(err) => Err(err),
        }
    }
}

impl PureSealed<String> for RelativePath {

}

impl PureFilter<String> for RelativePath {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

impl SpecRule<&str> for RelativePath {
    type Error = PathError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_relative_path_admits(raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_relative_path_admits(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> PathErrorModel {
        spec_relative_path_error(raw)
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<&str> for RelativePath {
    #[inline]
    fn refine(raw: &str) -> (res: Result<&str, PathError>) {
        match check_path_str(raw, false) {
            Ok(()) => Ok(raw),
            Err(err) => Err(err),
        }
    }
}

impl PureSealed<&str> for RelativePath {

}

impl PureFilter<&str> for RelativePath {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

impl SpecRule<Cow<'_, str>> for RelativePath {
    type Error = PathError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_relative_path_admits(raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_relative_path_admits(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> PathErrorModel {
        spec_relative_path_error(raw)
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<Cow<'_, str>> for RelativePath {
    #[inline]
    fn refine(value: Cow<'_, str>) -> (res: Result<Cow<'_, str>, PathError>) {
        let check = match &value {
            Cow::Borrowed(borrowed) => check_path_str(borrowed, false),
            Cow::Owned(owned) => check_path_str(owned.as_str(), false),
        };
        match check {
            Ok(()) => Ok(value),
            Err(err) => Err(err),
        }
    }
}

impl PureSealed<Cow<'_, str>> for RelativePath {

}

impl PureFilter<Cow<'_, str>> for RelativePath {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

// ─── NormalRelativePath rule ─────────────────────────────────────────────────
/// String is a portable forward-slash-segmented normal relative path with no
/// `.` segments, no `..` segments, no empty segments, no backslashes, and no
/// control characters (`DOG-06`).
///
/// Strictly narrower than [`RelativePath`]: every `/`-delimited segment is a
/// pure normal component (dot-prefixed filenames such as `.gitignore` and
/// `..foo` are admitted; only exact `.` and `..` segments are rejected).
///
/// Supports `String`, `&str`, and `Cow<'_, str>` with zero `'static` bound
/// and weakens losslessly to [`RelativePath`] via [`Implies`].
///
/// # Examples
///
/// ```
/// use vs_core::{NormalRelativePath, PathError, Refined, RelativePath};
///
/// let ok: Refined<String, NormalRelativePath> = Refined::try_new("src/lib.rs".to_string()).unwrap();
/// assert_eq!(ok.as_inner(), "src/lib.rs");
///
/// // Weakens zero-cost into `RelativePath`.
/// let rel: Refined<String, RelativePath> = ok.weaken();
/// assert_eq!(rel.as_inner(), "src/lib.rs");
///
/// // Dot-prefixed filenames are admitted; exact `.` segments are rejected.
/// assert!(Refined::<&str, NormalRelativePath>::try_new(".gitignore").is_ok());
/// assert_eq!(
///     Refined::<&str, NormalRelativePath>::try_new("./src/lib.rs"),
///     Err(PathError::CurrentDir { index: 0 }),
/// );
/// ```
pub struct NormalRelativePath;

impl SpecRule<String> for NormalRelativePath {
    type Error = PathError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_normal_relative_path_admits(raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_normal_relative_path_admits(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> PathErrorModel {
        spec_normal_relative_path_error(raw)
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<String> for NormalRelativePath {
    #[inline]
    fn refine(raw: String) -> (res: Result<String, PathError>) {
        match check_path_str(raw.as_str(), true) {
            Ok(()) => Ok(raw),
            Err(err) => Err(err),
        }
    }
}

impl PureSealed<String> for NormalRelativePath {

}

impl PureFilter<String> for NormalRelativePath {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

impl EdgeSealed<String, RelativePath> for NormalRelativePath {

}

impl Implies<String, RelativePath> for NormalRelativePath {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: Seq<char>) {
        lemma_normal_relative_path_implies_relative(x);
    }

    proof fn lemma_implies_carried(x: Seq<char>) {
        lemma_normal_relative_path_implies_relative(x);
    }
}

impl SpecRule<&str> for NormalRelativePath {
    type Error = PathError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_normal_relative_path_admits(raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_normal_relative_path_admits(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> PathErrorModel {
        spec_normal_relative_path_error(raw)
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<&str> for NormalRelativePath {
    #[inline]
    fn refine(raw: &str) -> (res: Result<&str, PathError>) {
        match check_path_str(raw, true) {
            Ok(()) => Ok(raw),
            Err(err) => Err(err),
        }
    }
}

impl PureSealed<&str> for NormalRelativePath {

}

impl PureFilter<&str> for NormalRelativePath {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

impl EdgeSealed<&str, RelativePath> for NormalRelativePath {

}

impl Implies<&str, RelativePath> for NormalRelativePath {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: Seq<char>) {
        lemma_normal_relative_path_implies_relative(x);
    }

    proof fn lemma_implies_carried(x: Seq<char>) {
        lemma_normal_relative_path_implies_relative(x);
    }
}

impl SpecRule<Cow<'_, str>> for NormalRelativePath {
    type Error = PathError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<char>) -> bool {
        spec_normal_relative_path_admits(raw)
    }

    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> {
        raw
    }

    open spec fn spec_carried(val: Seq<char>) -> bool {
        spec_normal_relative_path_admits(val)
    }

    open spec fn spec_error(raw: Seq<char>) -> PathErrorModel {
        spec_normal_relative_path_error(raw)
    }

    proof fn lemma_canon_carried(raw: Seq<char>) {
    }

    proof fn lemma_carried_admits(val: Seq<char>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<char>) {
    }
}

impl Rule<Cow<'_, str>> for NormalRelativePath {
    #[inline]
    fn refine(value: Cow<'_, str>) -> (res: Result<Cow<'_, str>, PathError>) {
        let check = match &value {
            Cow::Borrowed(borrowed) => check_path_str(borrowed, true),
            Cow::Owned(owned) => check_path_str(owned.as_str(), true),
        };
        match check {
            Ok(()) => Ok(value),
            Err(err) => Err(err),
        }
    }
}

impl PureSealed<Cow<'_, str>> for NormalRelativePath {

}

impl PureFilter<Cow<'_, str>> for NormalRelativePath {
    proof fn lemma_pure_filter(x: Seq<char>) {
    }
}

impl EdgeSealed<Cow<'_, str>, RelativePath> for NormalRelativePath {

}

impl Implies<Cow<'_, str>, RelativePath> for NormalRelativePath {
    type EdgeGate = AlwaysValidGate;

    open spec fn edge_valid() -> bool {
        true
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(x: Seq<char>) {
        lemma_normal_relative_path_implies_relative(x);
    }

    proof fn lemma_implies_carried(x: Seq<char>) {
        lemma_normal_relative_path_implies_relative(x);
    }
}

} // verus!

impl Display for PathError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Empty => f.write_str("path is empty"),
            Self::Absolute => f.write_str("path is absolute"),
            Self::CurrentDir { index } => {
                write!(f, "path segment {index} is `.` (current directory)")
            }
            Self::ParentTraversal { index } => {
                write!(f, "path segment {index} is `..` (parent traversal)")
            }
            Self::EmptySegment { index } => write!(f, "path segment {index} is empty"),
            Self::ControlChar { offset } => {
                write!(f, "path contains a control character at byte {offset}")
            }
            Self::Backslash { offset } => write!(f, "path contains a backslash at byte {offset}"),
        }
    }
}

impl Error for PathError {}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::borrow::Cow;
    use alloc::string::{String, ToString as _};
    use core::error::Error as _;

    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{VerifiedClone as _, VerifiedEq as _};

    use super::{NormalRelativePath, PathError, RelativePath, is_control_char};

    #[test]
    fn control_char_matches_core_char_is_control_exhaustively() {
        for scalar in 0_u32..=0x10_FFFF {
            if let Some(c) = char::from_u32(scalar) {
                assert_eq!(is_control_char(c), c.is_control(), "mismatch for {c:?}");
            }
        }
    }

    #[test]
    fn relative_path_admits_valid_paths_across_carriers() {
        for sample in [
            "a",
            "src/main.rs",
            "README.md",
            "crates/vs-core/src/lib.rs",
            ".",
            "./src/main.rs",
            "a/./b",
            ".git/HEAD",
            "...",
            "..a/b",
            "foo:bar/baz",
            "1:foo",
            "a/b",
        ] {
            let owned = Refined::<String, RelativePath>::try_new(sample.to_string()).unwrap();
            assert_eq!(owned.as_inner(), sample);

            let borrowed = Refined::<&str, RelativePath>::try_new(sample).unwrap();
            assert_eq!(*borrowed.as_inner(), sample);

            let cow_b =
                Refined::<Cow<'_, str>, RelativePath>::try_new(Cow::Borrowed(sample)).unwrap();
            assert_eq!(cow_b.as_inner().as_ref(), sample);

            let cow_o =
                Refined::<Cow<'_, str>, RelativePath>::try_new(Cow::Owned(sample.to_string()))
                    .unwrap();
            assert_eq!(cow_o.as_inner().as_ref(), sample);
        }
    }

    #[test]
    fn relative_path_rejects_empty_and_absolute_roots() {
        assert_eq!(
            Refined::<String, RelativePath>::try_new(String::new()).unwrap_err(),
            PathError::Empty
        );
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("").unwrap_err(),
            PathError::Empty
        );
        assert_eq!(
            Refined::<Cow<'_, str>, RelativePath>::try_new(Cow::Borrowed("")).unwrap_err(),
            PathError::Empty
        );

        assert_eq!(
            Refined::<String, RelativePath>::try_new("/etc/passwd".to_string()).unwrap_err(),
            PathError::Absolute
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("C:/Users/x".to_string()).unwrap_err(),
            PathError::Absolute
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("c:foo".to_string()).unwrap_err(),
            PathError::Absolute
        );
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("Z:").unwrap_err(),
            PathError::Absolute
        );
    }

    #[test]
    fn relative_path_mixed_failure_precedence_and_byte_offsets() {
        // Explicit ARC-L1-04 mixed-failure fixture: character scan precedes root checks.
        assert_eq!(
            Refined::<String, RelativePath>::try_new("/a\\b".to_string()).unwrap_err(),
            PathError::Backslash { offset: 2 }
        );
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("/a\\b").unwrap_err(),
            PathError::Backslash { offset: 2 }
        );
        // Mixed control char + leading slash: control char wins at exact offset.
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("/a\0b").unwrap_err(),
            PathError::ControlChar { offset: 2 }
        );
        // Mixed backslash + control char: earlier character wins.
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("a\\b\0").unwrap_err(),
            PathError::Backslash { offset: 1 }
        );
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("a\0b\\").unwrap_err(),
            PathError::ControlChar { offset: 1 }
        );
        // Multi-byte UTF-8 prefix (`é` = 2 bytes): offset is exact UTF-8 byte offset.
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("é\\x").unwrap_err(),
            PathError::Backslash { offset: 2 }
        );
        // C1 control character (U+0085 NEL) after multi-byte prefix.
        assert_eq!(
            Refined::<&str, RelativePath>::try_new("é\u{0085}x").unwrap_err(),
            PathError::ControlChar { offset: 2 }
        );
        // UNC backslash prefix and backslash traversal.
        assert_eq!(
            Refined::<String, RelativePath>::try_new("\\\\server\\share".to_string()).unwrap_err(),
            PathError::Backslash { offset: 0 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("..\\escape".to_string()).unwrap_err(),
            PathError::Backslash { offset: 2 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("foo\nbar".to_string()).unwrap_err(),
            PathError::ControlChar { offset: 3 }
        );
    }

    #[test]
    fn relative_path_segment_checks() {
        assert_eq!(
            Refined::<String, RelativePath>::try_new("..".to_string()).unwrap_err(),
            PathError::ParentTraversal { index: 0 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("../escape".to_string()).unwrap_err(),
            PathError::ParentTraversal { index: 0 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("src/../etc".to_string()).unwrap_err(),
            PathError::ParentTraversal { index: 1 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("src/..".to_string()).unwrap_err(),
            PathError::ParentTraversal { index: 1 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("foo//bar".to_string()).unwrap_err(),
            PathError::EmptySegment { index: 1 }
        );
        assert_eq!(
            Refined::<String, RelativePath>::try_new("src/".to_string()).unwrap_err(),
            PathError::EmptySegment { index: 1 }
        );
        assert!(<RelativePath as crate::kernel::traits::Rule<&str>>::accepts("a/b"));
        assert!(!<RelativePath as crate::kernel::traits::Rule<&str>>::accepts("a/../b"));
    }

    #[test]
    fn normal_relative_path_admits_canonical_dot_free_paths_and_weakens_to_relative() {
        for sample in [
            "a",
            "src/lib.rs",
            "a/b/c",
            "README.md",
            ".gitignore",
            "a/.hidden",
            ".git/HEAD",
            "...",
            "..foo",
            "a/..foo",
            "a/b..c",
            "foo:bar/baz",
            "1:foo",
        ] {
            let owned = Refined::<String, NormalRelativePath>::try_new(sample.to_string()).unwrap();
            assert_eq!(owned.as_inner(), sample);
            let widened_owned: Refined<String, RelativePath> = owned.weaken();
            assert_eq!(widened_owned.as_inner(), sample);

            let borrowed = Refined::<&str, NormalRelativePath>::try_new(sample).unwrap();
            assert_eq!(*borrowed.as_inner(), sample);
            let widened_borrowed: Refined<&str, RelativePath> = borrowed.weaken();
            assert_eq!(*widened_borrowed.as_inner(), sample);

            let cow_b = Refined::<Cow<'_, str>, NormalRelativePath>::try_new(Cow::Borrowed(sample))
                .unwrap();
            assert_eq!(cow_b.as_inner().as_ref(), sample);
            let widened_cow_b: Refined<Cow<'_, str>, RelativePath> = cow_b.weaken();
            assert_eq!(widened_cow_b.as_inner().as_ref(), sample);

            let cow_o = Refined::<Cow<'_, str>, NormalRelativePath>::try_new(Cow::Owned(
                sample.to_string(),
            ))
            .unwrap();
            assert_eq!(cow_o.as_inner().as_ref(), sample);
            let widened_cow_o: Refined<Cow<'_, str>, RelativePath> = cow_o.weaken();
            assert_eq!(widened_cow_o.as_inner().as_ref(), sample);
        }
    }

    #[test]
    fn normal_relative_path_rejects_current_dir_and_preserves_precedence() {
        assert_eq!(
            Refined::<String, NormalRelativePath>::try_new(".".to_string()).unwrap_err(),
            PathError::CurrentDir { index: 0 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("./a").unwrap_err(),
            PathError::CurrentDir { index: 0 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("./src/lib.rs").unwrap_err(),
            PathError::CurrentDir { index: 0 }
        );
        assert_eq!(
            Refined::<String, NormalRelativePath>::try_new("a/./b".to_string()).unwrap_err(),
            PathError::CurrentDir { index: 1 }
        );
        assert_eq!(
            Refined::<Cow<'_, str>, NormalRelativePath>::try_new(Cow::Borrowed("src/./lib.rs"))
                .unwrap_err(),
            PathError::CurrentDir { index: 1 }
        );
        assert_eq!(
            Refined::<Cow<'_, str>, NormalRelativePath>::try_new(Cow::Owned("a/.".to_string()))
                .unwrap_err(),
            PathError::CurrentDir { index: 1 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("a/b/.").unwrap_err(),
            PathError::CurrentDir { index: 2 }
        );

        // All RelativePath rejections remain identical with identical precedence.
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("").unwrap_err(),
            PathError::Empty
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("/a\\b").unwrap_err(),
            PathError::Backslash { offset: 2 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new(".\0/a").unwrap_err(),
            PathError::ControlChar { offset: 1 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("/.").unwrap_err(),
            PathError::Absolute
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("C:/.").unwrap_err(),
            PathError::Absolute
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("a//.").unwrap_err(),
            PathError::EmptySegment { index: 1 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("a/../.").unwrap_err(),
            PathError::ParentTraversal { index: 1 }
        );
        assert_eq!(
            Refined::<&str, NormalRelativePath>::try_new("a/./..").unwrap_err(),
            PathError::CurrentDir { index: 1 }
        );
        assert!(<NormalRelativePath as crate::kernel::traits::Rule<&str>>::accepts("src/lib.rs"));
        assert!(
            !<NormalRelativePath as crate::kernel::traits::Rule<&str>>::accepts("./src/lib.rs")
        );
    }

    #[test]
    fn path_error_traits_and_display() {
        let variants = [
            PathError::Empty,
            PathError::Absolute,
            PathError::CurrentDir { index: 4 },
            PathError::ParentTraversal { index: 1 },
            PathError::EmptySegment { index: 2 },
            PathError::ControlChar { offset: 3 },
            PathError::Backslash { offset: 0 },
        ];
        for (i, a) in variants.iter().enumerate() {
            assert_eq!(a.verified_clone(), *a);
            for (j, b) in variants.iter().enumerate() {
                assert_eq!(a.verified_eq(b), i == j);
            }
        }
        assert!(
            !PathError::CurrentDir { index: 1 }.verified_eq(&PathError::CurrentDir { index: 2 })
        );
        assert!(
            !PathError::ParentTraversal { index: 1 }
                .verified_eq(&PathError::ParentTraversal { index: 2 })
        );
        assert!(
            !PathError::EmptySegment { index: 1 }
                .verified_eq(&PathError::EmptySegment { index: 2 })
        );
        assert!(
            !PathError::ControlChar { offset: 1 }
                .verified_eq(&PathError::ControlChar { offset: 2 })
        );
        assert!(
            !PathError::Backslash { offset: 1 }.verified_eq(&PathError::Backslash { offset: 2 })
        );

        assert_eq!(PathError::Empty.to_string(), "path is empty");
        assert_eq!(PathError::Absolute.to_string(), "path is absolute");
        assert_eq!(
            PathError::CurrentDir { index: 0 }.to_string(),
            "path segment 0 is `.` (current directory)"
        );
        assert_eq!(
            PathError::ParentTraversal { index: 1 }.to_string(),
            "path segment 1 is `..` (parent traversal)"
        );
        assert_eq!(
            PathError::EmptySegment { index: 2 }.to_string(),
            "path segment 2 is empty"
        );
        assert_eq!(
            PathError::ControlChar { offset: 3 }.to_string(),
            "path contains a control character at byte 3"
        );
        assert_eq!(
            PathError::Backslash { offset: 0 }.to_string(),
            "path contains a backslash at byte 0"
        );
        assert!(PathError::Empty.source().is_none());
    }
}
