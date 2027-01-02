# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/request_sample"

class Rf33RequestKeyTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  MODEL = "test/rf33_request_key.lean"
  LEAN = ENV.fetch("LEAN_BIN", "lean")

  # Pass only JSON inputs to each runtime. Observe the HTTP and SQLite boundaries.
  PROBE = <<~'RUBY'
    require_relative "spec/rails_helper"
    include LeaveApprovalRSpecDSL
    rack = Rack::MockRequest.new(Rails.application)
    loaded, = RailsLeaveRequestsController.instance_method(:create).source_location
    abort "unexpected controller" unless File.identical?(loaded, "app/controllers/rails_leave_requests_controller.rb")
    rows = JSON.parse(STDIN.read).map do |fields|
      initial(total: 4, request_days: 1)
      payload = fields.merge("employee_id" => @owner.id, "requested_days" => 1)
      response = rack.post("/leave/requests", "CONTENT_TYPE" => "application/json",
                           input: JSON.generate(payload), "example.current_user" => @owner)
      [response.status, LeaveRequestRecord.pluck(:request_key), LeaveAuditRecord.count, @owner.reload.leave_used]
    end
    File.binwrite("observed.json", JSON.generate(rows))
  RUBY

  ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-"

  def key_inputs
    keys = (0..127).map(&:chr) + [nil, false, true, 0, -1, 1.5, [], {}, "", "false",
                                  "a" * 64, "a" * 65, "x\n", "\uFF21", "a\u200Bb"]
    [{}] + keys.map { |key| { "idempotency_key" => key } }
  end

  def expected_decision(fields)
    key = fields["idempotency_key"]
    return "unkeyed" if key.nil?
    return "reject" unless key.is_a?(String) && key.length.between?(1, 64)
    return "reject" unless key.each_char.all? { |char| ALPHABET.include?(char) }

    { "keyed" => key }
  end

  def test_json_key_domain
    inputs = key_inputs
    decisions, observations = run_batch(inputs)
    assert_equal ALPHABET.chars.sort, decisions.slice(1, 128).grep(Hash).map { |row| row.fetch("keyed") }.sort
    assert_equal "unkeyed", decisions.first
    assert_equal ["unkeyed", "reject", "reject"], decisions.slice(129, 3)
    inputs.each_with_index do |fields, index|
      expected = expected_decision(fields)
      assert_equal expected, decisions.fetch(index), fields.inspect
      assert_equal http_observation(expected), observations.fetch(index), fields.inspect
    end
  end

  def http_observation(decision)
    case decision
    when "reject" then [400, [], 0, 0]
    when "unkeyed" then [201, [nil], 1, 0]
    else [201, [decision.fetch("keyed")], 1, 0]
    end
  end

  def test_shared_false_as_absent_error_survives_runtime_agreement
    inputs = key_inputs
    controls = inputs.map { |fields| expected_decision(fields) }
    decisions, observed = run_batch(inputs, mutate: :false_as_absent)
    assert_equal decisions.map { |decision| http_observation(decision) }, observed
    lean_errors = controls.each_index.select { |i| decisions.fetch(i) != controls.fetch(i) }
    rails_errors = controls.each_index.select { |i| observed.fetch(i) != http_observation(controls.fetch(i)) }
    assert_equal [{ "idempotency_key" => false }], inputs.values_at(*lean_errors)
    assert_equal lean_errors, rails_errors
    witness = lean_errors.fetch(0)
    assert_equal [400, [], 0, 0], http_observation(controls.fetch(witness))
    assert_equal [201, [nil], 1, 0], observed.fetch(witness)
  end

  def test_shared_truncation_collapses_distinct_keys_before_validation
    random = Random.new(33)
    key = Array.new(96) { ALPHABET[random.rand(ALPHABET.size)] }.join
    # Replay every prefix, including the empty key, to establish prefix minimality.
    keys = (0..key.size).map { |length| key[0, length] }
    prefix = key[0, 64]
    keys.concat([prefix + "!", "!" + prefix, prefix + "0", prefix + "1"])
    inputs = keys.map { |value| { "idempotency_key" => value } }
    expected = inputs.map { |fields| expected_decision(fields) }
    clean, clean_http = run_batch(inputs)
    assert_equal expected, clean
    assert_equal expected.map { |decision| http_observation(decision) }, clean_http

    decisions, observed = run_batch(inputs, mutate: :truncate)
    assert_equal decisions.map { |decision| http_observation(decision) }, observed
    errors = inputs.each_index.select { |i| decisions.fetch(i) != expected.fetch(i) }
    assert_equal keys[65..96] + [prefix + "!", prefix + "0", prefix + "1"], keys.values_at(*errors)
    witness = errors.min_by { |i| keys.fetch(i).size }
    assert_equal key[0, 65], keys.fetch(witness)
    assert_equal [400, [], 0, 0], clean_http.fetch(witness)
    assert_equal [201, [prefix], 1, 0], observed.fetch(witness)
    assert_equal [[201, [prefix], 1, 0]] * 2, observed.last(2)
  end

  def run_batch(inputs, mutate: nil)
    bytes = JSON.generate(inputs)
    Dir.mktmpdir("rf33-keys") do |dir|
      app = File.join(dir, "app")
      FileUtils.mkdir_p(app)
      RailsFormal::RequestSample::FILES.grep(%r{^rails_example/}).each do |path|
        dest = File.join(app, path.delete_prefix("rails_example/"))
        FileUtils.mkdir_p(File.dirname(dest))
        FileUtils.cp(File.join(ROOT, path), dest)
      end
      model = MODEL
      if mutate
        # Corrupt both adapters before validation. The classifier proofs remain intact.
        model = File.join(dir, "Mutant.lean")
        source = File.read(File.join(ROOT, MODEL), encoding: "UTF-8")
        lookup = 'fields.get? "idempotency_key"'
        assert_equal 1, source.scan(lookup).size
        lean_change, ruby_change = case mutate
        when :false_as_absent
          ["if #{lookup} == some (.bool false) then none else #{lookup}", " || nil"]
        when :truncate
          ["match #{lookup} with | some (.str s) => some (.str (s.take 64).toString) | other => other",
           "\n    key = key[0, 64] if key.is_a?(String)"]
        else
          raise ArgumentError, "unknown mutation"
        end
        File.binwrite(model, source.sub(lookup, lean_change))
        controller = File.join(app, "app/controllers/rails_leave_requests_controller.rb")
        ruby = File.read(controller)
        assignment = "key = params[:idempotency_key]"
        assert_equal 1, ruby.scan(assignment).size
        File.write(controller, ruby.sub(assignment, assignment + ruby_change))
      end
      out, err, status = Open3.capture3(LEAN, "--run", model, chdir: ROOT, stdin_data: bytes, binmode: true)
      assert status.success?, "#{out} #{err}"
      decisions = JSON.parse(out)
      assert_equal inputs.size, decisions.size
      env = { "RAILS_ENV" => "test", "DATABASE_URL" => "sqlite3:keys.sqlite3",
              "BUNDLE_GEMFILE" => File.join(app, "Gemfile") }
      log, status = Open3.capture2e(env, RbConfig.ruby, "-S", "bundle", "exec", "ruby", "-e", PROBE,
                                    chdir: app, stdin_data: bytes, binmode: true)
      assert status.success?, log.lines.last(15).join
      assert File.size?(File.join(app, "keys.sqlite3"))
      observations = JSON.parse(File.binread(File.join(app, "observed.json")))
      assert_equal inputs.size, observations.size
      [decisions, observations]
    end
  end

  def test_boolean_mutant_breaks_the_statement
    source = File.read(File.join(ROOT, MODEL), encoding: "UTF-8")
    names = %w[boolean_rejected unkeyed_iff keyed_iff]
    checks = names.map { |name| "#print axioms Rails.RequestKey.#{name}" }
    out, status = Open3.capture2e(LEAN, "--stdin", stdin_data: ([source] + checks).join("\n"), chdir: ROOT)
    assert status.success?, out
    names.each { |name| assert_includes out, "Rails.RequestKey.#{name}" }
    refute_includes out, "sorryAx"
    changed = source.sub("  | _ => .reject", "  | some (.bool false) => .unkeyed\n  | _ => .reject")
    refute_equal source, changed
    out, status = Open3.capture2e(LEAN, "--stdin", stdin_data: changed, chdir: ROOT)
    refute status.success?, out
    assert_includes out, "classify (some (Json.bool b))"
  end
end
