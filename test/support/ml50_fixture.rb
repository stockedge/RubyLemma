# frozen_string_literal: true

require "digest"
require "json"
require "fileutils"
require_relative "../../lib/rails_formal/ml50_evidence"

# Deterministic, network-free fixtures for the ML50 evidence and CI gates.
module ML50Fixture
  HEAD = "a" * 40
  LEAN_PIN = "d" * 64
  RUBY_PIN = "e" * 64
  PYTHON_PIN = "f" * 64

  module_function

  def write(root, relative, content)
    path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content, encoding: "utf-8")
    path
  end

  def digest(root, relative)
    RailsFormal::ML50Evidence.digest_file(File.join(root, relative))
  end

  def build(root)
    write(root, "examples/ruby/leave.rb", "def allowed?(days)\n  days.positive?\nend\n")
    write(root, "examples/ruby/model.lean", "def rubyAllowed (days : Nat) : Bool := days > 0\n")
    write(root, "examples/python/policy.py", "def allowed(days):\n    return days > 0\n")
    write(root, "evidence/ruby/test.log",
          "12 runs, 24 assertions, 0 failures, 0 errors, 0 skips\n")
    write(root, "evidence/python/test.log",
          "7 runs, 9 assertions, 0 failures, 0 errors, 0 skips\n")

    ruby_proposition = "Every Ruby source accepted by the ML50 adapter has an IR term with the same observed result."
    write(root, "evidence/ruby/proof.json", JSON.generate({
      "criterion" => "ML50.RUBY.S2M.C1", "language" => "ruby", "commit" => HEAD,
      "theorem" => {
        "name" => "RailsFormal.RubyImport.sound", "kernel_verified" => true,
        "verifier" => "lean4", "verifier_version" => "4.36.0", "axioms" => ["propext"],
        "proposition_sha256" => RailsFormal::ML50Evidence.proposition_sha256(ruby_proposition)
      }
    }) + "\n")
    python_proposition = "Every ML50 Python policy model emitted from the IR preserves the source observed result."
    ruby_contract = {
      "language" => "ruby",
      "direction" => "source_to_model",
      "property" => "ruby.import_soundness",
      "proposition" => ruby_proposition,
      "proposition_sha256" => RailsFormal::ML50Evidence.proposition_sha256(ruby_proposition),
      "required_evidence" => %w[proof test],
      "expected_theorems" => [{
        "name" => "RailsFormal.RubyImport.sound",
        "proposition_sha256" => RailsFormal::ML50Evidence.proposition_sha256(ruby_proposition),
        "axioms" => ["propext"]
      }],
      "required_inputs" => ["examples/ruby/leave.rb"],
      "required_tcb" => ["lean4"],
      "allow_conditional" => false,
      "approved_by" => "ML50-07 fixture reviewer",
      "approval" => "ML50-07 fixture approval"
    }
    python_contract = {
      "language" => "python",
      "direction" => "model_to_source",
      "property" => "python.emit_refinement",
      "proposition" => python_proposition,
      "proposition_sha256" => RailsFormal::ML50Evidence.proposition_sha256(python_proposition),
      "required_evidence" => ["test"],
      "expected_theorems" => [],
      "required_inputs" => ["examples/python/policy.py"],
      "required_tcb" => ["python-runtime"],
      "allow_conditional" => false,
      "approved_by" => "ML50-07 fixture reviewer",
      "approval" => "ML50-07 fixture approval"
    }
    assumed_proposition = "The Lean model of the Ruby emitter is refined by the source emitter."
    assumed_contract = {
      "language" => "ruby",
      "direction" => "model_to_source",
      "property" => "ruby.emit_refinement",
      "proposition" => assumed_proposition,
      "proposition_sha256" => RailsFormal::ML50Evidence.proposition_sha256(assumed_proposition),
      "required_evidence" => [],
      "expected_theorems" => [],
      "required_inputs" => ["examples/ruby/model.lean"],
      "required_tcb" => ["lean4"],
      "allow_conditional" => true,
      "approved_by" => "ML50-07 fixture reviewer",
      "approval" => "ML50-07 fixture approval"
    }
    unknown_proposition = "Every Python source form is represented; unbounded dynamic features remain unknown."
    unknown_contract = {
      "language" => "python",
      "direction" => "source_to_model",
      "property" => "python.import_soundness",
      "proposition" => unknown_proposition,
      "proposition_sha256" => RailsFormal::ML50Evidence.proposition_sha256(unknown_proposition),
      "required_evidence" => [],
      "expected_theorems" => [],
      "required_inputs" => ["examples/python/policy.py"],
      "required_tcb" => ["python-runtime"],
      "allow_conditional" => true,
      "approved_by" => "ML50-07 fixture reviewer",
      "approval" => "ML50-07 fixture approval"
    }

    contracts = {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_criterion_contracts",
      "languages" => {
        "ruby" => { "supported_directions" => %w[source_to_model model_to_source] },
        "python" => { "supported_directions" => %w[source_to_model model_to_source] }
      },
      "criteria" => {
        "ML50.RUBY.S2M.C1" => ruby_contract,
        "ML50.PYTHON.M2S.C1" => python_contract,
        "ML50.RUBY.M2S.C1" => assumed_contract,
        "ML50.PYTHON.S2M.C1" => unknown_contract
      }
    }

    lean_tcb = { "id" => "lean4", "version" => "4.36.0", "role" => "kernel", "kernel_checked" => true }
    ruby_toolchains = [
      { "id" => "lean4", "version" => "4.36.0", "pin_sha256" => LEAN_PIN },
      { "id" => "ruby", "version" => "3.4.5", "pin_sha256" => RUBY_PIN }
    ]
    python_toolchains = [{ "id" => "python", "version" => "3.13.0", "pin_sha256" => PYTHON_PIN }]
    python_tcb = { "id" => "python-runtime", "version" => "3.13.0", "role" => "runtime", "kernel_checked" => false }

    ruby_proof_digest = digest(root, "evidence/ruby/proof.json")
    ruby_log_digest = digest(root, "evidence/ruby/test.log")
    ruby_input_digest = digest(root, "examples/ruby/leave.rb")
    python_log_digest = digest(root, "evidence/python/test.log")
    python_input_digest = digest(root, "examples/python/policy.py")

    ledger = {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_evidence_ledger",
      "head" => HEAD,
      "contracts_path" => "ml50/evidence_contracts.json",
      "global_dependencies" => ["ml50/evidence_contracts.json", "lean-toolchain", "Gemfile.lock"],
      "toolchains" => {
        "lean4" => { "version" => "4.36.0", "pin_sha256" => LEAN_PIN, "profile" => "lean-kernel" },
        "ruby" => { "version" => "3.4.5", "pin_sha256" => RUBY_PIN, "profile" => "ruby-reference" },
        "python" => { "version" => "3.13.0", "pin_sha256" => PYTHON_PIN, "profile" => "python-reference" }
      },
      "languages" => {
        "ruby" => { "supported_directions" => %w[source_to_model model_to_source] },
        "python" => { "supported_directions" => %w[source_to_model model_to_source] }
      },
      "criteria" => [
        {
          "id" => "ML50.RUBY.S2M.C1",
          "language" => "ruby",
          "direction" => "source_to_model",
          "property" => "ruby.import_soundness",
          "contract_sha256" => RailsFormal::ML50Evidence.canonical_contract_sha256(ruby_contract),
          "commit" => HEAD,
          "toolchains" => ruby_toolchains,
          "tcb" => [lean_tcb],
          "assumptions" => [],
          "inputs" => [{ "path" => "examples/ruby/leave.rb", "sha256" => ruby_input_digest }],
          "artifacts" => [
            { "path" => "evidence/ruby/proof.json", "sha256" => ruby_proof_digest, "kind" => "proof" },
            { "path" => "evidence/ruby/test.log", "sha256" => ruby_log_digest, "kind" => "log" }
          ],
          "evidence" => [
            {
              "id" => "ruby-proof", "kind" => "proof", "language" => "ruby",
              "direction" => "source_to_model", "property" => "ruby.import_soundness",
              "commit" => HEAD, "toolchains" => ["lean4"], "result" => "proved",
              "theorem" => {
                "name" => "RailsFormal.RubyImport.sound",
                "proposition_sha256" => ruby_contract["proposition_sha256"],
                "verifier" => "lean4", "verifier_version" => "4.36.0",
                "kernel_verified" => true, "axioms" => ["propext"],
                "artifact" => { "path" => "evidence/ruby/proof.json", "sha256" => ruby_proof_digest }
              }
            },
            {
              "id" => "ruby-test", "kind" => "test", "language" => "ruby",
              "direction" => "source_to_model", "property" => "ruby.import_soundness",
              "commit" => HEAD, "toolchains" => ["ruby"], "result" => "passed",
              "input" => "examples/ruby/leave.rb",
              "artifacts" => [{ "path" => "evidence/ruby/test.log", "sha256" => ruby_log_digest }],
              "execution" => {
                "command" => ["ruby", "test/ruby_leave_test.rb"],
                "exit_code" => 0, "result" => "passed",
                "input" => "examples/ruby/leave.rb", "input_sha256" => ruby_input_digest,
                "log" => "evidence/ruby/test.log", "log_sha256" => ruby_log_digest,
                "tests" => 12, "assertions" => 24,
                "failures" => 0, "errors" => 0, "skips" => 0
              }
            }
          ]
        },
        {
          "id" => "ML50.PYTHON.M2S.C1",
          "language" => "python",
          "direction" => "model_to_source",
          "property" => "python.emit_refinement",
          "contract_sha256" => RailsFormal::ML50Evidence.canonical_contract_sha256(python_contract),
          "commit" => HEAD,
          "toolchains" => python_toolchains,
          "tcb" => [python_tcb],
          "assumptions" => [],
          "inputs" => [{ "path" => "examples/python/policy.py", "sha256" => python_input_digest }],
          "artifacts" => [{ "path" => "evidence/python/test.log", "sha256" => python_log_digest, "kind" => "log" }],
          "evidence" => [{
            "id" => "python-test", "kind" => "test", "language" => "python",
            "direction" => "model_to_source", "property" => "python.emit_refinement",
            "commit" => HEAD, "toolchains" => ["python"], "result" => "passed",
            "input" => "examples/python/policy.py",
            "artifacts" => [{ "path" => "evidence/python/test.log", "sha256" => python_log_digest }],
            "execution" => {
              "command" => ["python", "test/test_policy.py"],
              "exit_code" => 0, "result" => "passed",
              "input" => "examples/python/policy.py", "input_sha256" => python_input_digest,
              "log" => "evidence/python/test.log", "log_sha256" => python_log_digest,
              "tests" => 7, "assertions" => 9,
              "failures" => 0, "errors" => 0, "skips" => 0
            }
          }]
        },
        {
          "id" => "ML50.RUBY.M2S.C1",
          "language" => "ruby",
          "direction" => "model_to_source",
          "property" => "ruby.emit_refinement",
          "contract_sha256" => RailsFormal::ML50Evidence.canonical_contract_sha256(assumed_contract),
          "commit" => HEAD,
          "toolchains" => [{ "id" => "lean4", "version" => "4.36.0", "pin_sha256" => LEAN_PIN }],
          "tcb" => [lean_tcb],
          "assumptions" => [{
            "id" => "A-emitter", "text" => "The Ruby emitter preserves the Lean model.",
            "provenance" => "ml50/README.md", "disposition" => "open"
          }],
          "inputs" => [{ "path" => "examples/ruby/model.lean", "sha256" => digest(root, "examples/ruby/model.lean") }],
          "artifacts" => [],
          "evidence" => []
        },
        {
          "id" => "ML50.PYTHON.S2M.C1",
          "language" => "python",
          "direction" => "source_to_model",
          "property" => "python.import_soundness",
          "contract_sha256" => RailsFormal::ML50Evidence.canonical_contract_sha256(unknown_contract),
          "commit" => HEAD,
          "toolchains" => python_toolchains,
          "tcb" => [python_tcb],
          "assumptions" => [],
          "inputs" => [{ "path" => "examples/python/policy.py", "sha256" => python_input_digest }],
          "artifacts" => [],
          "evidence" => [{
            "id" => "python-unknown", "kind" => "unknown", "language" => "python",
            "direction" => "source_to_model", "property" => "python.import_soundness",
            "commit" => HEAD, "result" => "unknown",
            "reason" => "dynamic metaprogramming remains outside the current Python subset"
          }]
        }
      ]
    }
    [ledger, contracts]
  end
end
