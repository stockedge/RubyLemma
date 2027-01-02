# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require "tempfile"
require_relative "../tools/assurance_candidate_replay"

class AssuranceCandidateReplayTest < Minitest::Test
  def candidate(overrides = {})
    {
      "kind" => "rails_formal_run_evidence",
      "schema_version" => 1,
      "input" => "test/dependency_registry_test.rb",
      "command" => "ruby -w test/dependency_registry_test.rb",
      "argv" => ["ruby", "-w", "test/dependency_registry_test.rb"],
      "result" => "passed",
      "exit_code" => 0,
      "dirty_worktree" => false,
      "inputs_unchanged" => true,
      "worktree" => { "before" => { "clean" => true }, "after" => { "clean" => true } },
      "structured_result" => { "status" => "passed", "skips" => 0 },
      "commit" => "0" * 40,
      "input_sha256" => "0" * 64,
      "dependencies" => { "lib/rails_formal/dependency_registry.rb" => "0" * 64 }
    }.merge(overrides)
  end

  def with_candidate(record)
    Tempfile.create(["candidate", ".json"]) do |file|
      file.write(JSON.generate(record))
      file.flush
      yield file.path
    end
  end

  def test_rejects_a_candidate_that_carries_signature_material
    with_candidate(candidate("signature" => "must-not-transfer")) do |path|
      error = assert_raises(RuntimeError) do
        AssuranceCandidateReplay.parse_candidate(path, case_name: "dependency_registry", root: Dir.pwd, head: "0" * 40)
      end
      assert_match(/signed candidates are not accepted/, error.message)
    end
  end

  def test_rejects_reuse_for_a_different_replay_case
    with_candidate(candidate) do |path|
      error = assert_raises(RuntimeError) do
        AssuranceCandidateReplay.parse_candidate(path, case_name: "native_evidence_reexecution", root: Dir.pwd, head: "0" * 40)
      end
      assert_match(/candidate input is wrong/, error.message)
    end
  end

  def test_rejects_changed_execution_command
    with_candidate(candidate("command" => "ruby test/other_test.rb")) do |path|
      error = assert_raises(RuntimeError) do
        AssuranceCandidateReplay.parse_candidate(path, case_name: "dependency_registry", root: Dir.pwd, head: "0" * 40)
      end
      assert_match(/candidate command or argv mismatch/, error.message)
    end
  end

  def test_rejects_non_integer_exit_code
    with_candidate(candidate("exit_code" => 0.0)) do |path|
      error = assert_raises(RuntimeError) do
        AssuranceCandidateReplay.parse_candidate(path, case_name: "dependency_registry", root: Dir.pwd, head: "0" * 40)
      end
      assert_match(/clean passed execution/, error.message)
    end
  end

  def test_rejects_a_changed_structured_result_count
    result = { "status" => "passed", "runs" => 53, "assertions" => 464, "failures" => 0, "errors" => 0, "skips" => 0 }
    error = assert_raises(RuntimeError) do
      AssuranceCandidateReplay.validate_summary!(result, case_name: "dependency_registry", label: "candidate")
    end
    assert_match(/independent dependency_registry expectation/, error.message)
  end

  def test_rejects_missing_or_non_integer_summary_fields
    [
      { "status" => "passed", "runs" => 53, "assertions" => 465, "errors" => 0, "skips" => 0 },
      { "status" => "passed", "runs" => "53", "assertions" => 465, "failures" => 0, "errors" => 0, "skips" => 0 },
      { "status" => "passed", "runs" => 53, "assertions" => 465, "failures" => "0", "errors" => 0, "skips" => 0 }
    ].each do |result|
      assert_raises(RuntimeError) do
        AssuranceCandidateReplay.validate_summary!(result, case_name: "dependency_registry", label: "candidate")
      end
    end
  end

  def test_rejects_a_truncated_or_extended_dependency_set
    expected = %w[lib/rails_formal/dependency_registry.rb lib/rails_formal/native_contract.rb]
    truncated = { expected.first => "a" * 64 }
    extended = expected.to_h { |path| [path, "a" * 64] }.merge("extra.rb" => "b" * 64)
    [truncated, extended].each do |dependencies|
      assert_raises(RuntimeError) do
        AssuranceCandidateReplay.validate_dependency_set!(dependencies, expected_paths: expected, label: "candidate")
      end
    end
  end

  def test_rejects_report_output_inside_the_repository
    error = assert_raises(RuntimeError) do
      AssuranceCandidateReplay.safe_output_path!(File.join(Dir.pwd, "candidate-report.json"), root: Dir.pwd)
    end
    assert_match(/outside the repository/, error.message)
  end

  def test_refuses_to_overwrite_an_existing_output
    Tempfile.create(["candidate-report", ".json"]) do |file|
      file.write("preserve this")
      file.flush
      path = file.path
      error = assert_raises(RuntimeError) do
        AssuranceCandidateReplay.safe_output_path!(path, root: Dir.pwd)
      end
      assert_match(/refusing to overwrite/, error.message)
      assert_equal "preserve this", File.read(path)
    end
  end

  def test_exclusive_report_write_does_not_replace_an_existing_file
    Tempfile.create(["candidate-report", ".json"]) do |file|
      file.write("preserve this")
      file.flush
      error = assert_raises(Errno::EEXIST) do
        AssuranceCandidateReplay.write_report_exclusive!(file.path, "kind" => "replacement")
      end
      assert_match(/File exists|already exists/i, error.message)
      assert_equal "preserve this", File.read(file.path)
    end
  end

  def test_resolves_a_symlinked_output_parent_before_repository_boundary_check
    external_path = File.join(Dir.tmpdir, "report-through-symlink.json")
    resolver = ->(_parent) { Dir.pwd }
    error = assert_raises(RuntimeError) do
      AssuranceCandidateReplay.safe_output_path!(external_path, root: Dir.pwd, parent_realpath: resolver)
    end
    assert_match(/outside the repository/, error.message)
  end

end
