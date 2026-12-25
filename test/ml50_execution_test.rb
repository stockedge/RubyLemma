# frozen_string_literal: true

require "minitest/autorun"
require "tempfile"
require_relative "../lib/rails_formal/ml50_evidence"

class ML50ExecutionTest < Minitest::Test
  E = RailsFormal::ML50Evidence
  X = RailsFormal::ML50Execution
  ID = "ML50.RUBY.M2S.C1"

  def test_native_log_is_replayed_and_cannot_be_relabelled
    contracts = E.contracts_file(File.join(X::ROOT, "ml50/evidence_contracts.json"))
    log = X.capture("ruby")
    record = JSON.parse(log.lines.first)
    input = record.fetch("criteria").fetch(ID)
    context = E::Context.new(root: X::ROOT, contracts: contracts, git: true,
                             head: record.fetch("commit"), file_cache: {})
    Tempfile.create(["execution", ".log"], X::ROOT) do |file|
      path = File.basename(file.path)
      file.close
      execution = {
        "command" => X.command("ruby"), "input" => input.fetch("input"), "input_sha256" => input.fetch("sha256"),
        "tests" => 1, "assertions" => Integer(log.lines.last.split[2]), "failures" => 0, "errors" => 0, "skips" => 0,
        "exit_code" => 0, "result" => "passed", "log" => path
      }
      item = { "execution" => execution, "result" => "passed", "toolchains" => ["ruby"] }
      binding = { language: "ruby", commit: context.head, toolchains: { "ruby" => { "version" => RUBY_VERSION } },
                  inputs: [{ "path" => input["input"], "sha256" => input["sha256"] }] }
      verify = lambda do |bytes|
        File.binwrite(file.path, bytes)
        execution["log_sha256"] = E.digest_file(file.path)
        binding[:artifacts] = [{ "path" => path, "sha256" => execution["log_sha256"] }]
        E.validate_execution!(ID, "ruby-run", item, "native_differential", binding, context)
      end
      assert verify.call(log).fetch("replayed")
      assert_equal 1, context.file_cache.size
      altered = log.sub(record.dig("trace", "values_sha256"), "0" * 64)
      assert_match(/differs from native replay/, assert_raises(E::InvalidEvidence) { verify.call(altered) }.message)
      execution["command"] = X.command("python")
      assert_match(/unbound execution/, assert_raises(E::InvalidEvidence) { verify.call(log) }.message)
      execution["command"] = X.command("ruby")
      binding[:toolchains]["ruby"]["version"] = "0.0.0"
      assert_match(/toolchain mismatch/, assert_raises(E::InvalidEvidence) { verify.call(log) }.message)
    end
  end
end
