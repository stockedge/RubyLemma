#!/usr/bin/env bash
# Replay a built Lean module through the standalone kernel checker.
#
# Usage: scripts/check_kernel_replay.sh [MODULE] [BOOKS_DIR]
#
# Exit codes are deliberately three-valued:
#   0  the kernel checker accepted the module and its imports
#   1  the kernel checker rejected a declaration (a proof failure)
#   2  the external checker produced no verdict: it crashed, timed out, or was
#      unavailable. This is UNKNOWN and must never be counted as success.
#
# Lean 4.36.0's `leanchecker` in default mode is known to segfault on some
# import graphs while reading oleans, and it does not re-check stored inductive
# metadata. `--fresh` replays the module and every import into a fresh kernel
# environment, which avoids the former path and catches the latter class of
# edited-olean attacks. The checker is still an external tool: a crash is a
# boundary to record, not evidence that the proof failed or passed.
set -euo pipefail

module="${1:-${LEANCHECKER_MODULE:-Books.TypeSoundness.Checker.Check.Check}}"
books_arg="${2:-vendor/ruby-lean/books}"
timeout_seconds="${LEANCHECKER_TIMEOUT_SECONDS:-900}"
mode="${LEANCHECKER_MODE:---fresh}"
log_path="${LEANCHECKER_LOG:-}"

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ "$books_arg" = /* ]]; then
  books_dir="$books_arg"
else
  books_dir="$root/$books_arg"
fi

if [[ ! -d "$books_dir" ]]; then
  echo "KERNEL REPLAY UNKNOWN: books directory not found: $books_dir" >&2
  exit 2
fi

run_checker() {
  cd "$books_dir" || {
    echo "KERNEL REPLAY UNKNOWN: cannot enter $books_dir" >&2
    exit 2
  }
  # Lean's kernel is recursive. GitHub's default 8 MiB stack is not enough for
  # every deep proof; raising it, when the platform permits, avoids a spurious
  # stack overflow. A failure to raise the limit is not fatal.
  ulimit -s unlimited 2>/dev/null || true
  if command -v timeout >/dev/null 2>&1; then
    timeout --signal=TERM --kill-after=30 "$timeout_seconds" \
      lake env leanchecker ${mode:+"$mode"} "$module"
  else
    lake env leanchecker ${mode:+"$mode"} "$module"
  fi
}

set +e
if [[ -n "$log_path" ]]; then
  run_checker >"$log_path" 2>&1
else
  run_checker
fi
status=$?
set -e

case "$status" in
  0)
    echo "KERNEL REPLAY PASSED: $module ($mode)"
    exit 0
    ;;
  124|137)
    echo "KERNEL REPLAY UNKNOWN: leanchecker timed out after ${timeout_seconds}s ($mode)" >&2
    exit 2
    ;;
  134)
    echo "KERNEL REPLAY UNKNOWN: leanchecker aborted (SIGABRT; external tool crash)" >&2
    exit 2
    ;;
  139)
    echo "KERNEL REPLAY UNKNOWN: leanchecker segfaulted (SIGSEGV; external tool crash)" >&2
    exit 2
    ;;
  127)
    echo "KERNEL REPLAY UNKNOWN: leanchecker or lake was not found" >&2
    exit 2
    ;;
  1)
    echo "KERNEL REPLAY FAILED: leanchecker rejected $module (exit 1)" >&2
    exit 1
    ;;
  *)
    echo "KERNEL REPLAY UNKNOWN: leanchecker produced no verdict (exit $status; external tool)" >&2
    exit 2
    ;;
esac
