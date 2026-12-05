#![expect(
    clippy::redundant_pub_crate,
    reason = "Helpers are visible only to their binary parent, not an exported API"
)]

use vstd::prelude::*;

use std::{
    env, io,
    path::PathBuf,
    process::{self, Command, ExitStatus},
};

/// Failures while locating the repository or executing a development command.
#[derive(Debug, thiserror::Error)]
pub(super) enum ScriptError {
    /// A child command failed.
    #[error("{} failed: {status}", program.display())]
    Command {
        /// Executable whose failure is being reported.
        program: PathBuf,
        /// Original child completion status.
        status: ExitStatus,
    },
    /// Filesystem or process creation failed.
    #[error(transparent)]
    Io(#[from] io::Error),
}

/// Locate the repository in both rust-script and Cargo execution modes.
pub(super) fn enter_repository() -> Result<PathBuf, ScriptError> {
    let root = match option_env!("RUST_SCRIPT_BASE_PATH") {
        Some(scripts) => PathBuf::from(scripts)
            .parent()
            .ok_or_else(|| io::Error::other("script directory has no parent"))?
            .to_path_buf(),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR")),
    };
    env::set_current_dir(&root)?;
    Ok(root)
}

verus! {

/// Preserve a failed child's code, with a nonzero fallback for absent or zero status.
const fn failure_code(status: Option<i32>) -> (code: i32)
    ensures
        code != 0,
        code == match status {
            Some(value) if value != 0 => value,
            _ => 1,
        },
{
    match status {
        Some(value) if value != 0 => value,
        _ => 1,
    }
}

} // verus!

/// Report failure and preserve a child's exit code after owned resources drop.
#[expect(
    clippy::unneeded_field_pattern,
    clippy::print_stderr,
    clippy::exit,
    reason = "Outermost CLI boundary owns diagnostics and process exit"
)]
pub(super) fn finish(result: Result<(), ScriptError>) {
    if let Err(error) = result {
        eprintln!("{error}");
        let status = match error {
            ScriptError::Command { status, program: _ } => status.code(),
            ScriptError::Io(_) => None,
        };
        let code = failure_code(status);
        process::exit(code);
    }
}

/// Execute a child with inherited standard streams and reject failure.
#[allow(dead_code, reason = "Shared helper used by sibling script binaries")]
pub(super) fn run(command: &mut Command) -> Result<(), ScriptError> {
    let status = command.status()?;
    if status.success() {
        Ok(())
    } else {
        Err(ScriptError::Command {
            program: PathBuf::from(command.get_program()),
            status,
        })
    }
}
