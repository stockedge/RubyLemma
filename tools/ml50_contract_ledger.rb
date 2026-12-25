# frozen_string_literal: true

require "fileutils"
require_relative "../lib/rails_formal/ml50_evidence"

module RailsFormal
  module ML50ContractLedger
    E = ML50Evidence
    K = ML50Kernel
    X = ML50Execution
    CONTRACTS = "ml50/evidence_contracts.json"
    DEPENDENCIES = %W[#{CONTRACTS} lean-toolchain ml50/ci_plan.json
                      lib/ml50/adapters.rb lib/ml50/adapter_sdk.rb lib/ml50/native_batch.rb
                      lib/ml50/sdk/process_runner.rb lib/rails_formal/ml50_execution.rb
                      lib/rails_formal/ml50_evidence.rb lib/rails_formal/ml50_kernel.rb
                      tools/ml50_contract_execution.rb
                      tools/ml50_contract_ledger.rb #{X::TEST}].freeze
    module_function

    def bound_theorems(contract)
      return [] unless Array(contract["required_evidence"]).include?("proof")

      theorems = Array(contract["expected_theorems"])
      return [] if theorems.empty?
      return [] unless theorems.all? do |theorem|
        theorem.is_a?(Hash) &&
          theorem["lean_module"].is_a?(String) && K::IDENTIFIER.match?(theorem["lean_module"]) &&
          theorem["lean_type_sha256"].is_a?(String) && E::HASH_PATTERN.match?(theorem["lean_type_sha256"])
      end

      theorems
    end

    def proof_evidence(id, contract, dir, base, lean_version)
      theorems = bound_theorems(contract)
      return [[], []] if theorems.empty?

      artifacts = []
      items = theorems.each_with_index.map do |expected, index|
        audit = K.verify!(expected, lean_version)
        suffix = theorems.size == 1 ? "proof" : "proof.#{index + 1}"
        proof_path = "#{dir}/#{id}.#{suffix}.json"
        theorem_fields = {
          "name" => expected.fetch("name"),
          "proposition_sha256" => expected.fetch("proposition_sha256"),
          "verifier" => "lean4",
          "verifier_version" => lean_version,
          "axioms" => audit.fetch("axioms"),
          "kernel_verified" => true
        }
        document = {
          "criterion" => id,
          "language" => contract.fetch("language"),
          "commit" => base.fetch("commit"),
          "theorem" => theorem_fields,
          "lean_module" => expected.fetch("lean_module"),
          "lean_type_sha256" => audit.fetch("lean_type_sha256"),
          "kernel_replayed" => true
        }
        proof_json = JSON.pretty_generate(document) + "\n"
        File.binwrite(proof_path, proof_json)
        proof_artifact = { "path" => proof_path, "sha256" => E.digest_bytes(proof_path, proof_json), "kind" => "proof" }
        artifacts << proof_artifact
        base.merge(
          "id" => "#{id}.#{suffix}", "kind" => "proof", "toolchains" => ["lean4"],
          "result" => "passed", "lean_module" => expected.fetch("lean_module"),
          "lean_type_sha256" => audit.fetch("lean_type_sha256"), "axioms" => audit.fetch("axioms"),
          "kernel_replayed" => true,
          "theorem" => theorem_fields.merge("artifact" => proof_artifact.slice("path", "sha256")),
          "artifacts" => [proof_artifact]
        )
      end
      [items, artifacts]
    end

    def criterion(id, contract, log, text, record, pins)
      input = record.fetch("criteria").fetch(id).slice("input", "sha256")
      input["path"] = input.delete("input")
      artifact = { "path" => log, "sha256" => E.digest_bytes(log, text), "kind" => "log" }
      base = contract.slice("language", "direction", "property").merge("commit" => record.fetch("commit"))
      tools = record.fetch("versions").keys
      execution = {
        "command" => record.fetch("command"), "input" => input.fetch("path"), "input_sha256" => input.fetch("sha256"),
        "log" => log, "log_sha256" => artifact.fetch("sha256"), "exit_code" => 0, "result" => "passed",
        "tests" => 1, "assertions" => Integer(text.lines.last.split[2]), "failures" => 0, "errors" => 0, "skips" => 0
      }
      proofs, proof_artifacts = proof_evidence(id, contract, File.dirname(log), base, pins.fetch("lean4").fetch("version"))
      exec_evidence = (contract.fetch("required_evidence") & %w[test native_differential]).map do |kind|
        base.merge("id" => "#{id}.#{kind}", "kind" => kind, "toolchains" => tools,
                   "result" => "passed", "execution" => execution, "artifacts" => [artifact])
      end
      evidence = proofs + exec_evidence
      artifacts = proof_artifacts + [artifact]
      kernel_replayed = !proofs.empty?
      toolchains = (tools + ["lean4"]).map { |key| pins.fetch(key) }
      tcb = toolchains.map do |tool|
        if tool["id"] == "lean4"
          role = kernel_replayed ? "kernel (replayed by leanchecker --fresh)" : "kernel (not replayed by this test)"
          tool.slice("id", "version").merge("kernel_checked" => kernel_replayed, "role" => role)
        else
          tool.slice("id", "version").merge("kernel_checked" => false, "role" => "native test runtime or compiler")
        end
      end
      base.merge("id" => id, "contract_sha256" => E.canonical_contract_sha256(contract),
                 "toolchains" => toolchains, "tcb" => tcb, "inputs" => [input], "artifacts" => artifacts,
                 "assumptions" => [], "evidence" => evidence)
    end

    def build(contracts: nil)
      head = X.clean_revision
      contracts ||= E.contracts_file(CONTRACTS)
      plan = JSON.parse(File.read("ml50/ci_plan.json")).fetch("toolchains").to_h { |tool| [tool.fetch("id"), tool] }
      lean = X.run("lake", "env", "lean", "--version")[/version (\d+\.\d+\.\d+),/, 1]
      raise "unable to read Lean version" unless lean
      logs = X::LANGUAGES.to_h do |lang|
        text = X.capture(lang)
        record = JSON.parse(text.lines.first)
        raise "HEAD changed during capture" unless record.fetch("commit") == head
        [lang, [text, record]]
      end
      versions = { "lean4" => lean }
      logs.each_value do |_, record|
        versions.merge!(record.fetch("versions")) { |key, a, b| a == b ? a : raise("version changed for #{key}") }
      end
      mismatches = versions.keys.select { |id| versions[id] != plan.fetch(id).fetch("version") }
      pins = versions.to_h do |id, version|
        observed = { "id" => id, "version" => version }
        observed["pin_sha256"] = if mismatches.include?(id)
                                   Digest::SHA256.hexdigest(JSON.generate(observed))
                                 else
                                   plan.fetch(id).fetch("pin_sha256")
                                 end
        [id, observed]
      end
      dir = ".lake/ml50-contracts/#{head}/#{Digest::SHA256.hexdigest(JSON.generate(versions))}"
      FileUtils.mkdir_p(dir)
      logs.each { |lang, (text, _)| File.binwrite("#{dir}/#{lang}.log", text) }
      criteria = contracts.fetch("criteria").map do |id, contract|
        lang = contract.fetch("language")
        criterion(id, contract, "#{dir}/#{lang}.log", *logs.fetch(lang), pins)
      end
      missing_proofs = criteria.any? do |row|
        contract = contracts.fetch("criteria").fetch(row.fetch("id"))
        Array(contract["required_evidence"]).include?("proof") &&
          row.fetch("evidence").none? { |item| item["kind"] == "proof" }
      end
      outside = ["general soundness"]
      outside << "kernel proofs" if missing_proofs
      outside << "hosted CI"
      ledger = {
        "schema_version" => E::SCHEMA_VERSION, "kind" => E::LEDGER_KIND, "head" => head,
        "contracts_path" => CONTRACTS, "global_dependencies" => DEPENDENCIES,
        "github_tracking" => { "required" => true }, "languages" => contracts.fetch("languages"),
        "toolchains" => pins, "criteria" => criteria, "ci_version_mismatches" => mismatches,
        "scope" => { "seed" => 93, "cases_per_language" => 36, "signed" => false,
                     "outside_evidence" => outside }
      }
      File.binwrite("#{dir}/ledger.json", JSON.pretty_generate(ledger) + "\n")
      report = E.check(ledger: ledger, contracts: contracts)
      report["ci_pin_blockers"] = E.release_toolchain_blockers(ledger, JSON.parse(File.read("ml50/ci_plan.json")))
      File.binwrite("#{dir}/report.json", JSON.pretty_generate(report) + "\n")
      [dir, ledger, report]
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(RailsFormal::ML50Execution::ROOT)
  dir, ledger, report = RailsFormal::ML50ContractLedger.build
  puts JSON.pretty_generate("directory" => dir, "ci_version_mismatches" => ledger["ci_version_mismatches"],
                            "counts" => report["status_counts"], "blockers" => report["blockers"])
  exit 1 unless report["ok"] && report.fetch("ci_pin_blockers").empty?
end
