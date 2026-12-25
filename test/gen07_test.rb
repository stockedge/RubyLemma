# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen07"
require_relative "gen03_fee"

class Gen07Test < Minitest::Test
  RAILS_FIXTURE = File.expand_path("fixtures/gen07/rails_app", __dir__)
  Gen07 = RailsFormal::Gen07

  def setup
    @group, = Gen03Fee.inputs
  end

  def var
    { "op" => "var", "name" => "x" }
  end

  def const(value)
    { "op" => "const", "value" => value }
  end

  def candidate(id, body, pre: nil)
    {
      "id" => id,
      "target" => @group.fetch("target"),
      "input_type" => @group.fetch("input_type"),
      "output_type" => @group.fetch("output_type"),
      "pre" => pre || { "op" => "const", "value" => true },
      "body" => body,
      "evidence_ids" => @group.fetch("expectations").map { |row| row.fetch("id") }
    }
  end

  def floor_candidate
    candidate("floor10", { "op" => "div", "args" => [var, const(10)] },
              pre: { "op" => "le", "args" => [const(0), var] })
  end

  def ceil_candidate
    candidate("ceil10", { "op" => "div", "args" => [{ "op" => "add", "args" => [var, const(9)] }, const(10)] },
              pre: { "op" => "le", "args" => [const(0), var] })
  end

  def test_distinguishes_floor_and_ceil_at_unobserved_input_and_records_hashes
    seen = []
    replay = lambda do |input|
      seen << input
      (input + 9).div(10)
    end

    result = Gen07.distinguish(@group, floor_candidate, ceil_candidate, domain: 100..500, replay: replay)

    assert_equal "distinguished", result.fetch("status")
    assert_equal 101, result.fetch("input")
    assert_equal 10, result.fetch("left")
    assert_equal 11, result.fetch("right")
    assert_equal 11, result.fetch("observed")
    assert_equal [101], seen
    assert_equal RailsFormal::Gen04.compile(@group, floor_candidate).fetch("payload_sha256"),
                 result.fetch("left_payload_sha256")
    assert_equal RailsFormal::Gen04.compile(@group, ceil_candidate).fetch("payload_sha256"),
                 result.fetch("right_payload_sha256")
    assert_equal result.fetch("left_payload_sha256"), result.dig("payload_hashes", "left")
    assert_equal result.fetch("right_payload_sha256"), result.dig("payload_hashes", "right")
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("input_sha256"))
    assert(result.keys.all? { |key| key.is_a?(String) })
  end

  def test_skips_observed_inputs_and_reports_non_equivalence_when_none_remain
    result = Gen07.distinguish(@group, floor_candidate, ceil_candidate,
                               domain: [100, 200, 500], replay: ->(_input) { flunk "observed input replayed" })

    assert_equal "unknown", result.fetch("status")
    assert_nil result.fetch("input")
    assert_nil result.fetch("left")
    assert_nil result.fetch("right")
    assert_nil result.fetch("observed")
    refute_equal "equivalent_over_allowed_domain", result.fetch("status")
    assert_equal "no_distinguishing_input_in_domain", result.fetch("reason")
    assert_equal true, result.fetch("search_is_exhaustive")
    assert_equal 3, result.fetch("trials_used")
  end

  def test_search_budget_exhaustion_is_unknown_not_equivalence
    calls = 0
    result = Gen07.distinguish(@group, floor_candidate, ceil_candidate,
                               domain: 0..1000, max_trials: 1, replay: ->(_input) { calls += 1; 0 })

    assert_equal "unknown", result.fetch("status")
    assert_equal "search_limit_exhausted", result.fetch("reason")
    assert_equal false, result.fetch("search_is_exhaustive")
    assert_equal 1, result.fetch("trials_used")
    assert_equal 0, calls
  end

  def test_applicability_mismatch_is_skipped_and_not_treated_as_equivalence
    narrow = candidate("narrow", { "op" => "div", "args" => [var, const(10)] },
                       pre: { "op" => "le", "args" => [var, const(50)] })
    calls = 0
    result = Gen07.distinguish(@group, narrow, ceil_candidate,
                               domain: 100..200, replay: ->(_input) { calls += 1; 10 })

    assert_equal "unknown", result.fetch("status")
    assert_equal "no_distinguishing_input_in_domain", result.fetch("reason")
    assert_equal 0, calls
  end

  def test_replay_failure_fails_closed
    result = Gen07.distinguish(@group, floor_candidate, ceil_candidate,
                               domain: 100..500, replay: ->(_input) { raise "replay exploded" })

    assert_equal "unknown", result.fetch("status")
    assert_equal "replay_failure", result.fetch("reason")
    assert_equal 101, result.fetch("input")
    assert_equal 10, result.fetch("left")
    assert_equal 11, result.fetch("right")
    assert_nil result.fetch("observed")
    assert_includes result.fetch("detail"), "replay exploded"
  end

  def test_invalid_candidate_operation_is_not_loaded_or_executed
    bad = floor_candidate.merge("body" => { "op" => "system", "args" => [const("calc")] })
    result = Gen07.distinguish(@group, bad, ceil_candidate,
                               domain: [101], replay: ->(_input) { 10 })

    assert_equal "unknown", result.fetch("status")
    assert_equal "invalid_candidate_or_group", result.fetch("reason")
  end

  def test_reproposal_with_new_id_invalidates_old_proofs_and_requests_recheck
    old = floor_candidate
    replacement = old.merge("id" => "floor10_v2")
    proof = { "candidate_id" => old.fetch("id"), "status" => "proved", "theorem" => "Candidate" }

    result = Gen07.repropose(@group, old, replacement, old_proofs: [proof])

    assert_equal "reproposed", result.fetch("status")
    assert_equal old.fetch("id"), result.fetch("old_candidate_id")
    assert_equal "floor10_v2", result.fetch("new_candidate_id")
    assert_equal "invalidated", result.fetch("old_proof_status")
    assert_equal "invalidated", result.fetch("invalidated_proofs").first.fetch("status")
    assert_equal "floor10_v2", result.fetch("invalidated_proofs").first.fetch("invalidated_by")
    request = result.fetch("recheck_request")
    assert_equal true, request.fetch("required")
    assert_equal "stale_candidate_id", request.fetch("reason")
    assert_equal old.fetch("id"), request.fetch("old_candidate_id")
    assert_equal "floor10_v2", request.fetch("new_candidate_id")
    assert_equal true, request.fetch("recheck_required")
    assert_raises(ArgumentError) { Gen07.repropose(@group, old, old) }
  end

  def test_actual_isolated_rails_8_callable_replay
    Dir.mktmpdir("gen07-rails-") do |parent|
      app = File.join(parent, "app")
      FileUtils.cp_r(RAILS_FIXTURE, app)
      script = <<~'RUBY'
        require "json"
        require File.expand_path("config/environment", Dir.pwd)
        require File.expand_path("app/services/neutral_rate", Dir.pwd)
        input = JSON.parse(ARGV.fetch(0))
        puts JSON.generate(
          "rails_version" => Rails.version,
          "ruby_version" => RUBY_VERSION,
          "observed" => NeutralRate.fee(input)
        )
      RUBY
      env = { "RAILS_ENV" => "test", "BUNDLE_GEMFILE" => nil }
      seen_versions = []
      replay = lambda do |input|
        stdout, stderr, status = Open3.capture3(
          env, RbConfig.ruby, "-e", script, JSON.generate(input), chdir: app
        )
        raise "rails replay failed: #{stderr}" unless status.success?

        line = stdout.lines.reverse.find { |candidate| candidate.lstrip.start_with?("{") }
        payload = JSON.parse(line)
        seen_versions << payload.fetch("rails_version")
        payload.fetch("observed")
      end

      result = Gen07.distinguish(@group, floor_candidate, ceil_candidate,
                                 domain: 100..500, replay: replay)

      assert_equal "distinguished", result.fetch("status")
      assert_equal 101, result.fetch("input")
      assert_equal 10, result.fetch("left")
      assert_equal 11, result.fetch("right")
      assert_equal 10, result.fetch("observed")
      assert_equal 1, seen_versions.length
      assert_match(/\A8\./, seen_versions.first)
    end
  end
end
