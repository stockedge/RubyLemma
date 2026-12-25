require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen08"

class Gen08CliTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  SPEC = "test/fixtures/gen03/fee_spec.rb"
  AST = "test/fixtures/gen03/deepseek_fee.json"

  def invoke(*args)
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/spec_workflow.rb", "prove-rspec",
      *args, chdir: ROOT)
    assert_empty stderr, stderr
    [stdout, status.exitstatus]
  end

  def test_help_and_invalid_input
    text, code = invoke("--help")
    assert_equal 0, code
    assert_includes text, "--candidates"
    assert_includes text, "--provider"
    text, code = invoke("--json", "--spec", SPEC)
    assert_equal 2, code
    refute_equal "verified", JSON.parse(text)["formal_status"]
  end

  def test_provider_path_uses_typed_response_and_rechecks_proof
    require "stringio"
    io = StringIO.new
    provider = lambda do |request|
      JSON.parse(File.binread(AST)).merge(
        "id" => "proposal", "target" => request.fetch("target"),
        "input_type" => "Int", "output_type" => "Int", "evidence_ids" => request.fetch("allowed_evidence_ids"))
    end
    code = RailsFormal::Gen08.run(["--spec", SPEC, "--provider", "openai", "--json"],
      out: io, provider: provider)
    assert_equal 0, code, io.string[0, 250]
    assert_equal "verified", JSON.parse(io.string)["formal_status"]
  end

  def test_on_disk_proof_matches_report_and_reproposal_is_rechecked
    Dir.mktmpdir do |dir|
      text, code = invoke("--spec", SPEC, "--candidates", AST, "--json", "--out", dir)
      assert_equal 0, code, text[0, 200]
      result = JSON.parse(text)
      assert_equal "verified", result["formal_status"]
      record = result["candidates"].first
      assert_equal 3, record["evidence_ids"].size
      path = record.dig("proof_files", "lean")
      assert_equal record.dig("proof", "lean_sha256"), Digest::SHA256.file(path).hexdigest
      out, process = Open3.capture2e("lean", path)
      assert process.success?, out
      replacement = File.join(dir, "wrong.json")
      File.binwrite(replacement, JSON.generate(JSON.parse(File.read(AST)).merge(
        "id" => record["id"], "body" => { "op" => "const", "value" => 42 })))
      text, code = invoke("--spec", SPEC, "--candidates", AST, "--json", "--reproposal", replacement)
      assert_equal 1, code
      assert_equal %w[invalidated refuted], JSON.parse(text)["candidates"].map { |c| c["status"] }
    end
  end
end
