# frozen_string_literal: true

require "json"
require "digest"
require "minitest/autorun"
require "pathname"
require "tmpdir"
require_relative "../tools/rails_formal"
require_relative "../lib/rails_formal/request_trials"

class Rf33RequestReplayTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  APP = File.join(ROOT, "rails_example")
  MODEL = File.join(APP, "quint/request_retries.qnt")

  def local_replay_timeout(raw = ENV["RAILS_REPLAY_TIMEOUT_SECONDS"])
    return 90 if raw.nil?
    raise ArgumentError, "RAILS_REPLAY_TIMEOUT_SECONDS must be an integer in 90..600" unless /\A[0-9]+\z/.match?(raw)

    seconds = raw.to_i
    raise ArgumentError, "RAILS_REPLAY_TIMEOUT_SECONDS must be an integer in 90..600" unless (90..600).cover?(seconds)

    seconds
  end

  def test_local_replay_timeout_override_is_bounded
    assert_equal 90, local_replay_timeout(nil)
    assert_equal 90, local_replay_timeout("90")
    assert_equal 480, local_replay_timeout("480")
    assert_equal 600, local_replay_timeout("600")
    ["", "89", "601", "90.0", "slow"].each do |value|
      assert_raises(ArgumentError) { local_replay_timeout(value) }
    end
  end

  def capture_command(argv, **options)
    @commands ||= []
    out, err, code = RailsFormalCLI.capture(argv, **options)
    @commands << { "argv" => argv, "cwd" => options.fetch(:chdir), "exit_code" => code,
                   "stdout_sha256" => Digest::SHA256.hexdigest(out),
                   "stderr_sha256" => Digest::SHA256.hexdigest(err) }
    [out, err, code]
  end

  def test_ordinary_retry_example
    Dir.mktmpdir("rf33-normal", APP) do |dir|
      database = Pathname.new(File.join(dir, "requests.sqlite3")).relative_path_from(Pathname.new(APP))
      env = { "RAILS_ENV" => "test", "DATABASE_URL" => "sqlite3:#{database}",
              "BUNDLE_GEMFILE" => File.join(APP, "Gemfile") }
      path = File.join(dir, "normal.json")
      name = "creates an idempotent request without duplicating its database row"
      out, err, code = capture_command(
        rspec_command("spec/rails_leave_approval_spec.rb") + [
         "--example", name, "--format", "json", "--out", path, "--seed", "33"],
        chdir: APP, timeout: local_replay_timeout, env: env
      )
      assert_equal 0, code, "#{out.lines.last(20).join}\n#{err}"
      assert File.file?(File.join(dir, "requests.sqlite3"))
      result = JSON.parse(File.read(path))
      if (output = ENV["RF33_NORMAL_RESULTS"])
        @commands.last["version"] = result.fetch("version")
        File.open(output, "wx") { |file| file.write(JSON.generate(@commands)) }
      end
      assert_equal [[name, "passed"]], result.fetch("examples").map { |e| e.fetch_values("description", "status") }
      assert_equal [1, 0, 0, 0], result.fetch("summary").fetch_values(
        "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
      )
    end
  end

  def test_json_key_adapter_contract
    Dir.mktmpdir("rf33-contract", APP) do |dir|
      database = Pathname.new(File.join(dir, "requests.sqlite3")).relative_path_from(Pathname.new(APP))
      env = { "RAILS_ENV" => "test", "DATABASE_URL" => "sqlite3:#{database}",
              "BUNDLE_GEMFILE" => File.join(APP, "Gemfile") }
      path = File.join(dir, "contract.json")
      trace = env["RF33_JSON_TRACE"] = File.join(dir, "calls.jsonl")
      spec = "spec/request_key_json_spec.rb"
      out, err, code = capture_command(
        rspec_command(spec) + ["--format", "json", "--out", path, "--seed", "33"],
        chdir: APP, timeout: local_replay_timeout, env: env
      )
      assert_equal 0, code, "#{out.lines.last(20).join}\n#{err}"
      assert File.size?(File.join(dir, "requests.sqlite3"))
      result = JSON.parse(File.binread(path))
      assert_equal [15, 0, 0, 0], result.fetch("summary").fetch_values(
        "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
      )
      examples = result.fetch("examples")
      assert_equal (1..15).map { |i| "./#{spec}[1:#{i}]" }.sort, examples.map { |e| e.fetch("id") }.sort
      assert_equal ["passed"], examples.map { |e| e.fetch("status") }.uniq
      calls = File.readlines(trace, encoding: "UTF-8").map { |line| JSON.parse(line) }
      assert_equal examples.map { |e| e.fetch("id") }.sort, calls.map { |call| call.fetch("example") }.uniq.sort
      assert_equal({ 400 => 42, 201 => 4, 200 => 3 }, calls.map { |call| call.fetch("status") }.tally)
      if (output = ENV["RF33_CONTRACT_RESULTS"])
        if (export = ENV["RF33_SAMPLE_EXPORT"])
          File.open(File.join(export, "key_contract.json"), "wbx") { |file| IO.copy_stream(path, file) }
        end
        @commands.last["version"] = result.fetch("version")
        receipt = { "commands" => @commands, "calls" => calls, "report_sha256" => Digest::SHA256.file(path).hexdigest,
                    "examples" => examples.map { |e| e.slice("id", "description", "status") } }
        File.open(output, "wx") { |file| file.write(JSON.generate(receipt)) }
      end
    end
  end

  def live_requests(dir)
    database = Pathname.new(File.join(dir, "requests.sqlite3")).relative_path_from(Pathname.new(APP))
    env = { "RAILS_ENV" => "test", "RF33_TRACE" => dir, "DATABASE_URL" => "sqlite3:#{database}",
            "BUNDLE_GEMFILE" => File.join(APP, "Gemfile") }
    out, err, code = capture_command(
      rspec_command("spec/request_idempotency_property_spec.rb") + [
       "--format", "json", "--out", File.join(dir, "pbt.json"), "--seed", "33"],
      chdir: APP, timeout: local_replay_timeout, env: env
    )
    assert_equal 0, code, "#{out.lines.last(20).join}\n#{err}"
    assert File.file?(File.join(dir, "requests.sqlite3"))
    result = RailsFormal::RequestTrials.parse(File.binread(File.join(dir, "pbt.json")))
    @commands.last["version"] = result.fetch("version")
    assert_equal [32, 0, 0, 0], result.fetch("summary").fetch_values(
      "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
    )
    examples = result.fetch("examples")
    assert_equal ["passed"], examples.map { |example| example.fetch("status") }.uniq
    expected_ids = (1..32).map { |i| "./spec/request_idempotency_property_spec.rb[1:#{i}]" }
    assert_equal expected_ids.sort, examples.map { |example| example.fetch("id") }.sort
    Array.new(32) do |trial|
      trace = RailsFormal::RequestTrials.parse(File.binread(File.join(dir, "#{trial}.json")))
      assert_equal 5, trace.size
      trace
    end
  end

  # Load the locked bundle in this Ruby process and invoke the exact installed
  # RSpec executable. This avoids the extra Ruby started by `bundle exec` on
  # Windows while keeping the command and its full RSpec arguments auditable.
  def rspec_command(spec)
    [RbConfig.ruby, "-rbundler/setup", "-e",
     'load Gem.bin_path("rspec-core", "rspec")', spec]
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
    out, err, code = capture_command(
      [quint, "run", model, "--backend=typescript", "--seed=33", "--max-samples=1",
       "--max-steps=#{calls.size}", "--out-itf", File.join(dir, "requests-{seq}.itf.json")],
      chdir: ROOT, timeout: 60
    )
    assert_equal 0, code, "#{out}\n#{err}"
    version, err, code = RailsFormalCLI.capture([quint, "--version"], chdir: ROOT, timeout: 30)
    assert_equal 0, code, err
    refute_empty version.strip
    @commands.last.merge!("version" => version.strip, "generated_model_sha256" => Digest::SHA256.file(model).hexdigest)
    files = Dir.children(dir).grep(/\Arequests-\d+\.itf\.json\z/)
    assert_equal 1, files.size
    states = RailsFormal::RequestTrials.parse(File.binread(File.join(dir, files.first))).fetch("states")
    assert_equal calls.size + 1, states.size
    states.each_with_index.map do |state, index|
      assert index.eql?(state.dig("#meta", "index"))
      assert_equal({ "#bigint" => index.to_s }, state.fetch("cursor"))
      numbers = %w[status stored_days audits used].map do |k|
        encoded = state.fetch(k)
        number = Integer(encoded.fetch("#bigint"), 10)
        assert_equal({ "#bigint" => number.to_s }, encoded)
        number
      end
      row = [state.fetch("stored_key"), *numbers]
      assert_equal ["", 0, 0, 0, 0], row if index.zero?
      row
    end.drop(1)
  end

  def test_replay_live_rails_requests_in_quint
    Dir.mktmpdir("rf33", APP) do |dir|
      traces = live_requests(dir)
      RailsFormal::RequestTrials.verify!(traces)
      expected = traces.flatten.map { |r| r.fetch_values("stored_key", "status", "stored_days", "audits", "used") }
      assert_equal({ 201 => 32, 200 => 64, 409 => 64 }, expected.map { |row| row.fetch(1) }.tally)
      source = File.read(MODEL)
      observed = simulate(dir, traces, source)
      expected.each_with_index do |row, i|
        assert_equal row, observed.fetch(i), "trial #{i / 5}, step #{i % 5}"
      end

      if (path = ENV["RF33_RESULTS"])
        File.open(path, "wx") do |file|
          file.write(JSON.generate("traces" => traces, "quint" => observed, "commands" => @commands))
        end
      end

      # Ignore payload differences in a separate physical model. Every conflict
      # must be detected, with all other observations still matching.
      assert_equal 1, source.scan("200 else 409").size
      Dir.mktmpdir("mutant", dir) do |mutant|
        changed = source.sub("200 else 409", "200 else 200")
        broken = simulate(mutant, traces, changed)
        conflicts = expected.each_index.select { |i| expected[i][1] == 409 }
        assert_equal conflicts, expected.each_index.select { |i| expected[i] != broken[i] }
        conflicts.each do |i|
          assert_equal 200, broken[i][1]
          assert_equal expected[i].values_at(0, 2, 3, 4), broken[i].values_at(0, 2, 3, 4)
        end
        export = ENV["RF33_SAMPLE_EXPORT"]
        if export && path
          # Pick an observed create/conflict pair. A single fresh call can
          # only create a row, so it cannot expose this particular mutation.
          trial = traces.index { |trace| trace.fetch(1).fetch("status") == 409 }
          refute_nil trial
          start = traces.take(trial).sum(&:length)
          Dir.mktmpdir("prefix", dir) do |prefix|
            calls = traces.fetch(trial).take(2)
            states = simulate(prefix, [calls], changed)
            assert_equal broken.slice(start, 2), states
            model = File.binread(File.join(prefix, "request_retries.qnt"))
            replay = { start_index: start, prefix_states: states, conflict_indices: conflicts,
                       mutant_states: broken, model_sha256: Digest::SHA256.hexdigest(model),
                       close_allowed: false }
            # Export only the arguments sent to the model, never its answers.
            inputs = calls.map { |row| { key: row.fetch("key"), days: row.fetch("days") } }
            File.open(File.join(export, "conflict_inputs.json"), "wbx") { |f| f.write(JSON.generate(inputs)) }
            File.open(File.join(export, "conflict.qnt"), "wbx") { |f| f.write(model) }
            File.open(File.join(export, "conflict_replay.json"), "wbx") { |f| f.write(JSON.generate(replay)) }
            File.open(File.join(export, "observations.json"), "wbx") { |f| IO.copy_stream(path, f) }
          end
        end
      end
    end
  end
end
