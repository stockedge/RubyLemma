# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "pathname"
require "tmpdir"
require_relative "../tools/rails_formal"

class Rf33RequestReplayTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  APP = File.join(ROOT, "rails_example")
  MODEL = File.join(APP, "quint/request_retries.qnt")

  def test_ordinary_retry_example
    Dir.mktmpdir("rf33-normal", APP) do |dir|
      database = Pathname.new(File.join(dir, "requests.sqlite3")).relative_path_from(Pathname.new(APP))
      env = { "RAILS_ENV" => "test", "DATABASE_URL" => "sqlite3:#{database}",
              "BUNDLE_GEMFILE" => File.join(APP, "Gemfile") }
      path = File.join(dir, "normal.json")
      name = "creates an idempotent request without duplicating its database row"
      out, err, code = RailsFormalCLI.capture(
        [RbConfig.ruby, "-S", "bundle", "exec", "rspec", "spec/rails_leave_approval_spec.rb",
         "--example", name, "--format", "json", "--out", path, "--seed", "33"],
        chdir: APP, timeout: 90, env: env
      )
      assert_equal 0, code, "#{out.lines.last(20).join}\n#{err}"
      assert File.file?(File.join(dir, "requests.sqlite3"))
      result = JSON.parse(File.read(path))
      assert_equal [[name, "passed"]], result.fetch("examples").map { |e| e.fetch_values("description", "status") }
      assert_equal [1, 0, 0, 0], result.fetch("summary").fetch_values(
        "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
      )
    end
  end

  def live_requests(dir)
    database = Pathname.new(File.join(dir, "requests.sqlite3")).relative_path_from(Pathname.new(APP))
    env = { "RAILS_ENV" => "test", "RF33_TRACE" => dir, "DATABASE_URL" => "sqlite3:#{database}",
            "BUNDLE_GEMFILE" => File.join(APP, "Gemfile") }
    out, err, code = RailsFormalCLI.capture(
      [RbConfig.ruby, "-S", "bundle", "exec", "rspec", "spec/request_idempotency_property_spec.rb",
       "--format", "json", "--out", File.join(dir, "pbt.json"), "--seed", "33"], chdir: APP, timeout: 90, env: env
    )
    assert_equal 0, code, "#{out.lines.last(20).join}\n#{err}"
    assert File.file?(File.join(dir, "requests.sqlite3"))
    result = JSON.parse(File.read(File.join(dir, "pbt.json")))
    assert_equal [32, 0, 0, 0], result.fetch("summary").fetch_values(
      "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
    )
    assert_equal ["passed"], result.fetch("examples").map { |example| example.fetch("status") }.uniq
    Array.new(32) do |trial|
      trace = JSON.parse(File.read(File.join(dir, "#{trial}.json")))
      assert_equal 5, trace.size
      trace
    end
  end

  def simulate(dir, traces, source)
    calls = traces.flat_map do |trace|
      trace.each_with_index.map do |row, i|
        key = row.fetch("key")
        assert_match(/\A[A-Za-z0-9_-]{1,64}\z/, key)
        "{ fresh: #{i.zero?}, key: #{key.inspect}, days: #{Integer(row.fetch('days'))} }"
      end
    end
    model = File.join(dir, "request_retries.qnt")
    assert_equal 1, source.scan("/* calls */").size
    File.write(model, source.sub("/* calls */", calls.join(",\n")))
    quint = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint"))
    out, err, code = RailsFormalCLI.capture(
      [quint, "run", model, "--backend=typescript", "--seed=33", "--max-samples=1",
       "--max-steps=#{calls.size}", "--out-itf", File.join(dir, "requests-{seq}.itf.json")],
      chdir: ROOT, timeout: 60
    )
    assert_equal 0, code, "#{out}\n#{err}"
    files = Dir.children(dir).grep(/\Arequests-\d+\.itf\.json\z/)
    assert_equal 1, files.size
    states = JSON.parse(File.read(File.join(dir, files.first))).fetch("states")
    assert_equal calls.size + 1, states.size
    states.drop(1).map do |state|
      numbers = %w[status stored_days audits used].map { |k| Integer(state.fetch(k).fetch("#bigint")) }
      [state.fetch("stored_key"), *numbers]
    end
  end

  def test_replay_live_rails_requests_in_quint
    Dir.mktmpdir("rf33", APP) do |dir|
      traces = live_requests(dir)
      expected = traces.flatten.map { |r| r.fetch_values("stored_key", "status", "stored_days", "audits", "used") }
      assert_equal({ 201 => 32, 200 => 64, 409 => 64 }, expected.map { |row| row.fetch(1) }.tally)
      source = File.read(MODEL)
      observed = simulate(dir, traces, source)
      expected.each_with_index do |row, i|
        assert_equal row, observed.fetch(i), "trial #{i / 5}, step #{i % 5}"
      end

      if (path = ENV["RF33_RESULTS"])
        File.open(path, "wx") do |file|
          file.write(JSON.generate("traces" => traces, "quint" => observed))
        end
      end

      # Ignore payload differences in a separate physical model. Every conflict
      # must be detected, with all other observations still matching.
      assert_equal 1, source.scan("200 else 409").size
      Dir.mktmpdir("mutant", dir) do |mutant|
        broken = simulate(mutant, traces, source.sub("200 else 409", "200 else 200"))
        conflicts = expected.each_index.select { |i| expected[i][1] == 409 }
        assert_equal conflicts, expected.each_index.select { |i| expected[i] != broken[i] }
        conflicts.each do |i|
          assert_equal 200, broken[i][1]
          assert_equal expected[i].values_at(0, 2, 3, 4), broken[i].values_at(0, 2, 3, 4)
        end
      end
    end
  end
end
