# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/neutral_observation"

class NeutralObservationTest < Minitest::Test
  O = RailsFormal::NeutralObservation
  RUN = { "status" => "ok", "command_status" => 0, "stdout" => "[true,false]" }.freeze

  def test_only_complete_executions_support_mutation_outcomes
    assert_empty O.failures(RUN, [true, false])
    assert_equal [1], O.failures(RUN, [true, true]).map { |row| row.fetch("index") }
    ["[]", "[true]", "[true,false,null]", "null", "{}", "invalid"].each do |text|
      assert_raises(O::Incomplete) { O.failures(RUN.merge("stdout" => text), [true, false]) }
    end
    { "command_status" => 1, "status" => "failed", "timed_out" => true, "exception" => "error" }.each do |k, v|
      assert_raises(O::Incomplete) { O.failures(RUN.merge(k => v), [true, false]) }
    end
    assert_raises(O::Incomplete) { O.failures(RUN.merge("stdout" => "[]"), []) }
  end

  def test_authorization_symbols_survive_the_real_coverage_harness
    root = File.join(__dir__, "fixtures/evaluation/neutral")
    Dir.mktmpdir do |dir|
      path = File.join(dir, "vectors.json")
      args = O.encode_argument([:admin, "hr", "eng", false, :approve])
      File.write(path, JSON.generate(vectors: [{ id: "admin", args: args, expected: true }]))
      stdout, status = Open3.capture2(RbConfig.ruby, File.join(root, "harness.rb"),
        File.join(root, "authorization.rb"), "NeutralAuthorization", "decide", path)
      payload = JSON.parse(stdout)
      assert_equal true, payload.fetch("results").first.fetch("actual")
      command = { "success" => status.success? }
      O.check_harness!(command, payload, 1)
      assert_raises(O::Incomplete) { O.check_harness!(command, payload, 2) }
      assert_raises(O::Incomplete) { O.check_harness!(command, payload.merge("passed" => false), 1) }
      assert_raises(O::Incomplete) { O.check_harness!({ "success" => false }, payload, 1) }
    end
  end
end
