#!/usr/bin/env python3
"""Run the extracted OSEM method body in RubyCore and compare with Rails."""

import json
import os
from pathlib import Path
import subprocess
import sys

if len(sys.argv) != 4:
    raise SystemExit("usage: verify_rubycore_probe.py RUBY_LEAN PROBE_RB OBSERVATIONS_JSON")

ruby_lean, probe_path, observations_path = map(Path, sys.argv[1:])
observations = json.loads(observations_path.read_text())
expected = ["true" if row["actual"] else "false" for row in observations]
env = os.environ.copy()
env.setdefault("RUBY", "ruby")
result = subprocess.run(
    [str(ruby_lean), "--json", "--compare", str(probe_path)],
    text=True,
    capture_output=True,
    env=env,
    check=False,
)
if result.returncode != 0:
    sys.stderr.write(result.stdout)
    sys.stderr.write(result.stderr)
    raise SystemExit(result.returncode or 1)

try:
    model_observation = json.loads(result.stdout.splitlines()[0])
except (IndexError, json.JSONDecodeError) as exc:
    raise SystemExit(f"ruby-lean did not return its JSON observation: {exc}") from exc
if "AGREE  the model and CRuby" not in result.stdout:
    raise SystemExit("ruby-lean did not confirm agreement with CRuby")
actual = model_observation.get("stdout", "").splitlines()
if actual != expected:
    for index, (got, want) in enumerate(zip(actual, expected)):
        if got != want:
            raise SystemExit(f"RubyCore/CRuby vs Rails mismatch at case {index}: {got!r} != {want!r}")
    raise SystemExit(f"RubyCore returned {len(actual)} values; Rails supplied {len(expected)}")
print(f"RubyCore and CRuby agree with all {len(expected)} live OSEM Rails observations")
