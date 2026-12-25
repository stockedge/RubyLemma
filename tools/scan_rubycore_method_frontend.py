#!/usr/bin/env python3
"""Measure RubyLean AST frontend acceptance for extracted Prism method bodies.

This is syntax/frontend coverage only. It does not establish that the method's
Rails receiver, constants, callbacks, or database effects are modeled.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


PRISM_METHODS = r"""
require "json"
require "prism"
tree = Prism.parse_file(ARGV.fetch(0))
abort "Prism parse failed" unless tree.success?
methods = []
walk = nil
walk = lambda do |node|
  if node.is_a?(Prism::DefNode)
    methods << {"name" => node.name.to_s, "line" => node.location.start_line,
                "source" => node.location.slice}
  end
  node.child_nodes.compact.each { |child| walk.call(child) }
end
walk.call(tree.value)
puts JSON.generate(methods)
"""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd(), help="Checkout root (used for revision pinning)")
    parser.add_argument("--source", required=True, type=Path, help="Ruby source path, relative to --root or absolute")
    parser.add_argument("--revision", help="Require this exact Git HEAD before scanning")
    parser.add_argument("--ruby", default="ruby", help="CRuby with Prism (defaults to ruby on PATH)")
    parser.add_argument("--bridge", type=Path,
                        default=Path(__file__).resolve().parents[1] / "vendor/ruby-lean/bin/ruby-lean")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()

    root = args.root.resolve()
    source = args.source.resolve() if args.source.is_absolute() else (root / args.source).resolve()
    bridge = args.bridge.resolve()
    if not source.is_file():
        parser.error(f"source file does not exist: {source}")
    if not bridge.is_file():
        parser.error(f"RubyLean bridge does not exist: {bridge}")
    if not source.is_relative_to(root):
        parser.error("source must be within --root")
    revision = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True,
    )
    checkout_revision = revision.stdout.strip() if revision.returncode == 0 else "unversioned"
    if args.revision and checkout_revision != args.revision:
        parser.error(f"checkout revision mismatch: expected {args.revision}, got {checkout_revision}")
    ruby_exec = shutil.which(args.ruby) or str(Path(args.ruby).resolve())
    ruby_version = subprocess.run([ruby_exec, "--version"], check=True, capture_output=True, text=True).stdout.strip()
    bridge_env = os.environ.copy()
    bridge_env["RUBY"] = ruby_exec
    bridge_env["PATH"] = f"{Path(ruby_exec).parent}:{bridge_env.get('PATH', '')}"

    extracted = subprocess.run(
        [ruby_exec, "-e", PRISM_METHODS, str(source)],
        check=True, capture_output=True, text=True,
    )
    methods = json.loads(extracted.stdout)
    rows = []
    with tempfile.TemporaryDirectory(prefix="rubycore-method-frontend-") as directory:
        temp_root = Path(directory)
        for index, method in enumerate(methods):
            method_source = method.pop("source")
            method_file = temp_root / f"method-{index}.rb"
            method_file.write_text(method_source, encoding="utf-8")
            result = subprocess.run(
                [str(bridge), "--lean-term", str(method_file)],
                capture_output=True, text=True, env=bridge_env,
            )
            rows.append({
                **method,
                "source_sha256": hashlib.sha256(method_source.encode()).hexdigest(),
                "frontend_status": "accepted" if result.returncode == 0 else "rejected",
                "frontend_exit_status": result.returncode,
                "ast_term_sha256": hashlib.sha256(result.stdout.encode()).hexdigest()
                if result.returncode == 0 else None,
                "diagnostic": result.stderr.strip() if result.returncode else None,
            })

    report = {
        "schema_version": 1,
        "kind": "rubycore_method_frontend_coverage",
        "repository": {"root": ".", "revision": checkout_revision,
                       "revision_verified": args.revision is not None and checkout_revision == args.revision},
        "source": str(source.relative_to(root)),
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "frontend": {"bridge": bridge.name,
                     "bridge_sha256": hashlib.sha256(bridge.read_bytes()).hexdigest(),
                     "ruby": args.ruby,
                     "ruby_version": ruby_version},
        "scope": "Prism-extracted method source passed independently to RubyLean --lean-term",
        "limitations": [
            "Accepted means only that RubyLean emitted a Core AST term.",
            "Method environment, Rails constants and receivers, ActiveRecord queries, effects, and runtime refinement are not checked.",
        ],
        "summary": {
            "method_count": len(rows),
            "accepted": sum(row["frontend_status"] == "accepted" for row in rows),
            "rejected": sum(row["frontend_status"] == "rejected" for row in rows),
        },
        "methods": rows,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report["summary"], sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
