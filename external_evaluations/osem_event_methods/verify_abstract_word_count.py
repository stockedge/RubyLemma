#!/usr/bin/env python3
"""Compare the projected OSEM method in RubyCore and CRuby to Rails outputs."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def ruby_literal(value: object) -> str:
    if value is None:
        return "nil"
    if value is True:
        return "true"
    if value is False:
        return "false"
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)
    raise ValueError(f"unsupported probe input: {type(value).__name__}")


def main() -> int:
    if len(sys.argv) != 6:
        raise SystemExit("usage: verify_abstract_word_count.py RUBY_LEAN METHOD_RB INPUTS_JSON OBSERVATIONS_JSON RUBY")
    # argv is intentionally five user values plus the script name.
    ruby_lean, method_path, inputs_path, observations_path, ruby_bin = map(Path, sys.argv[1:])
    inputs = json.loads(inputs_path.read_text(encoding="utf-8"))
    observations = json.loads(observations_path.read_text(encoding="utf-8"))
    if len(inputs) != len(observations):
        raise SystemExit("Rails observation count differs from the input matrix")
    if any(row.get("input") != value for row, value in zip(observations, inputs)):
        raise SystemExit("Rails observations changed input order or value")
    if any(not isinstance(row.get("actual"), int) or row["actual"] < 0 for row in observations):
        raise SystemExit("Rails returned a non-natural abstract word count")

    program = method_path.read_text(encoding="utf-8")
    program += "\n".join(
        f"puts abstract_word_count({ruby_literal(value)})" for value in inputs
    ) + "\n"
    with tempfile.TemporaryDirectory(prefix="osem-abstract-word-count-") as directory:
        probe = Path(directory) / "probe.rb"
        probe.write_text(program, encoding="utf-8")
        environment = os.environ.copy()
        environment["RUBY"] = str(ruby_bin)
        result = subprocess.run(
            [str(ruby_lean), "--json", "--compare", str(probe)],
            capture_output=True, text=True, env=environment, check=False,
        )
    if result.returncode:
        sys.stderr.write(result.stdout)
        sys.stderr.write(result.stderr)
        raise SystemExit(result.returncode)
    try:
        observed = json.loads(result.stdout.splitlines()[0])
    except (IndexError, json.JSONDecodeError) as error:
        raise SystemExit(f"RubyCore did not return an observation JSON: {error}") from error
    if "AGREE  the model and CRuby" not in result.stdout:
        raise SystemExit("RubyLean did not confirm RubyCore/CRuby agreement")
    actual = observed.get("stdout", "").splitlines()
    expected = [str(row["actual"]) for row in observations]
    if actual != expected:
        for index, (got, want) in enumerate(zip(actual, expected)):
            if got != want:
                raise SystemExit(
                    f"OSEM abstract_word_count mismatch at case {index}: "
                    f"RubyCore={got!r}, Rails={want!r}, input={inputs[index]!r}"
                )
        raise SystemExit(f"RubyCore returned {len(actual)} rows; Rails supplied {len(expected)}")
    print(f"RubyCore and CRuby match all {len(inputs)} live Rails abstract_word_count observations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
