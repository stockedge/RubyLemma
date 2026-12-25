# frozen_string_literal: true

require "minitest/autorun"
require_relative "../scripts/closed_test_replays"

class ClosedTestReplaysTest < Minitest::Test
  def setup
    @root = ClosedTestReplays::ROOT
    @commit = "a" * 40
    input = "test/closed_test_replays_test.rb"
    dep = "scripts/closed_test_replays.rb"
    argv = ["ruby", "-w", input]
    @ref = { "issue" => 1, "id" => "sample", "criteria" => ["1.C1"], "input" => input,
             "dependencies" => [dep], "command" => Shellwords.join(argv) }
    @record = {
      "commit" => @commit, "dirty_worktree" => false, "inputs_unchanged" => true,
      "worktree" => { "before" => { "clean" => true }, "after" => { "clean" => true } },
      "kind" => "rails_formal_run_evidence", "result" => "passed", "exit_code" => 0,
      "argv" => argv, "command" => @ref["command"], "input" => input,
      "input_sha256" => Digest::SHA256.file(__FILE__).hexdigest,
      "dependencies" => { dep => Digest::SHA256.file(File.join(@root, dep)).hexdigest },
      "stdout_tail" => "1 runs, 2 assertions, 0 failures, 0 errors, 0 skips\n"
    }
    @record["structured_result"] = RailsFormal::Assurance.structured_result(@record)
  end

  def summarize(changes = {})
    ClosedTestReplays.summarize(@record.merge(changes), [@ref], root: @root, commit: @commit)
  end

  def test_references_are_scoped_to_the_original_command
    assert_equal ["1.C1"], summarize.dig("references", 0, "criteria")
    filtered = @record["argv"] + ["-n", "small"]
    assert_raises(RuntimeError) { summarize("argv" => filtered, "command" => Shellwords.join(filtered)) }
  end

  def test_rejects_stale_dirty_and_contradictory_evidence
    [{ "dirty_worktree" => true }, { "inputs_unchanged" => false }, { "commit" => "b" * 40 },
     { "input_sha256" => "0" * 64 }, { "dependencies" => {} }, { "exit_code" => 1 },
     { "stdout_tail" => @record["stdout_tail"].sub("0 skips", "1 skips") }].each do |change|
      assert_raises(RuntimeError) { summarize(change) }
    end
  end
end
