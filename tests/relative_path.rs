//! `RelativePath`: portable sandbox-relative path validation (`ARC-L1-04`,
//! `ARC-MIG-01`, `VS-PRIM-05`).
//!
//! Exercises every `PathError` variant — `Empty`, `ControlChar`, `Backslash`,
//! `Absolute`, `ParentTraversal`, `EmptySegment` — together with exact
//! precedence (`"/a\\b"` -> `Backslash { offset: 2 }`) and multi-byte UTF-8
//! byte offsets.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::Refined;
use vs::primitive::{PathError, RelativePath};

#[test]
fn relative_path_admits_slash_separated_relative_paths() {
    let path: Refined<String, RelativePath> = Refined::try_new("src/main.rs".to_string()).unwrap();
    assert_eq!(path.as_inner(), "src/main.rs");

    let dotfile: Refined<String, RelativePath> = Refined::try_new(".git/HEAD".to_string()).unwrap();
    assert_eq!(dotfile.as_inner(), ".git/HEAD");

    // Single-dot segments are admitted verbatim (pure filter, not a normaliser).
    let single_dot: Refined<&str, RelativePath> = Refined::try_new("./src/./main.rs").unwrap();
    assert_eq!(*single_dot.as_inner(), "./src/./main.rs");
}

#[test]
fn relative_path_rejects_empty_input() {
    let empty = Refined::<String, RelativePath>::try_new(String::new()).unwrap_err();
    assert_eq!(empty, PathError::Empty);
}

#[test]
fn relative_path_rejects_absolute_unix_and_windows_paths() {
    let abs_unix = Refined::<String, RelativePath>::try_new("/etc/passwd".to_string()).unwrap_err();
    assert_eq!(abs_unix, PathError::Absolute);

    let abs_win = Refined::<String, RelativePath>::try_new("C:/Users/x".to_string()).unwrap_err();
    assert_eq!(abs_win, PathError::Absolute);

    let bare_win = Refined::<String, RelativePath>::try_new("c:foo".to_string()).unwrap_err();
    assert_eq!(bare_win, PathError::Absolute);
}

#[test]
fn relative_path_rejects_mixed_failure_with_exact_precedence() {
    // Character scan runs strictly before root checks.
    let mixed = Refined::<String, RelativePath>::try_new("/a\\b".to_string()).unwrap_err();
    assert_eq!(mixed, PathError::Backslash { offset: 2 });

    let unc =
        Refined::<String, RelativePath>::try_new("\\\\server\\share".to_string()).unwrap_err();
    assert_eq!(unc, PathError::Backslash { offset: 0 });

    let nul = Refined::<String, RelativePath>::try_new("a\0b".to_string()).unwrap_err();
    assert_eq!(nul, PathError::ControlChar { offset: 1 });

    // Multi-byte UTF-8 prefix reports exact UTF-8 byte offset.
    let utf8_backslash =
        Refined::<String, RelativePath>::try_new("é\\escape".to_string()).unwrap_err();
    assert_eq!(utf8_backslash, PathError::Backslash { offset: 2 });
}

#[test]
fn relative_path_rejects_parent_traversal_with_segment_index() {
    let head = Refined::<String, RelativePath>::try_new("../escape".to_string()).unwrap_err();
    assert_eq!(head, PathError::ParentTraversal { index: 0 });

    let traverse = Refined::<String, RelativePath>::try_new("src/../etc".to_string()).unwrap_err();
    assert_eq!(traverse, PathError::ParentTraversal { index: 1 });
}

#[test]
fn relative_path_rejects_empty_segments_from_doubled_or_trailing_slashes() {
    let empty_seg = Refined::<String, RelativePath>::try_new("foo//bar".to_string()).unwrap_err();
    assert_eq!(empty_seg, PathError::EmptySegment { index: 1 });

    let trailing = Refined::<String, RelativePath>::try_new("src/".to_string()).unwrap_err();
    assert_eq!(trailing, PathError::EmptySegment { index: 1 });
}
