# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"

# W95.5: trusted local checkout and separately pinned original run.json.
# Never dispatch a submitted command or open a path named by the submission.
module PaymentRecheck
  module_function

  RUNNER = File.expand_path("ml50_payment_packets.rb", __dir__)
  IDS = %w[W95.2.ruby W95.2.rust W95.2.kotlin W95.2.python].freeze
  # Issue #95 routes completed W95.2 consumer work to W95.3 (native and
  # framework evaluation). Existing consumer reports use `next_task`; the
  # packet schema names this same value `next_work_id`.
  NEXT_WORK_IDS = IDS.to_h { |id| [id, "W95.3"] }.freeze
  RUBY_RAILS_ID = "W95.7.ruby_rails"
  SHA = /\A[0-9a-f]{64}\z/

  # Only locally defined codes and inputs from the fresh run can reach stderr.
  class Rejection < ArgumentError
    attr_reader :input

    def initialize(reason, input = nil)
      @input = input
      super(reason)
    end
  end

  class UniqueKeys < Hash
    def []=(key, value)
      raise Rejection, "invalid_json" if key?(key)

      super
    end
  end

  def parse(bytes)
    JSON.parse(bytes, object_class: UniqueKeys, allow_duplicate_key: false, create_additions: false)
  rescue JSON::ParserError
    raise Rejection, "invalid_json"
  end

  def read(dir, name, digest)
    path = File.join(dir, name)
    raise Rejection, "invalid_packet_file" unless File.lstat(path).file? && File.size(path).between?(1, 16 * 1024 * 1024)

    bytes = File.binread(path)
    unless Digest::SHA256.hexdigest(bytes) == digest
      reason = { "run.json" => "record_digest_mismatch", "evidence.json" => "record_digest_mismatch",
                 "run.log" => "log_digest_mismatch" }
      raise Rejection, reason.fetch(name, "artifact_digest_mismatch")
    end

    bytes
  end

  def execute(id, output)
    raise Rejection, "unknown_task" unless IDS.include?(id)

    out, _, status = Open3.capture3(RbConfig.ruby, RUNNER, id, File.realpath(output))
    raise Rejection, "local_replay_failed" unless status.success?

    parse(out)
  end

  def next_work_id(id, result)
    raise Rejection, "unknown_task" unless IDS.include?(id)

    case result
    when "executed" then NEXT_WORK_IDS.fetch(id)
    when "failed" then id
    else raise Rejection, "invalid_packet_result"
    end
  end

  def observations(data, lang)
    return data if lang == "ruby"

    runs = data.fetch("runs").map.with_index do |run, index|
      unless run.is_a?(Hash) && run.keys.sort == %w[argv exit stderr_sha256 stdin_sha256 stdout_sha256]
        raise Rejection, "invalid_execution_fields"
      end
      argv = run["argv"]
      unless argv.is_a?(Array) && !argv.empty? && argv.all? { |arg| arg.is_a?(String) }
        raise Rejection, "invalid_execution_fields"
      end
      unless %w[stdin_sha256 stdout_sha256 stderr_sha256].all? do |key|
               run[key].is_a?(String) && SHA.match?(run[key])
             end
        raise Rejection, "missing_execution_digest"
      end
      argv = argv.map { |arg| arg.gsub(%r{/w95-#{lang}-\d{8}-\d+-[a-z0-9]+/}, "/WORK/") }
      # Build/install diagnostics may contain fresh paths and timings. Do not
      # claim those transient bytes were replayed; retain stderr binding for
      # toolchain, oracle, Lean, and every consumer invocation.
      fields = run.slice("exit", "stdin_sha256").merge("argv" => argv)
      fields["stderr_sha256"] = run.fetch("stderr_sha256") unless transient_build_stderr?(argv, lang)
      if index < 2 || run.fetch("stdin_sha256") != Digest::SHA256.hexdigest("")
        fields["stdout_sha256"] = run.fetch("stdout_sha256")
      end
      fields
    end
    data.except("artifact_sha256", "runs").merge("runs" => runs)
  end

  def transient_build_stderr?(argv, lang)
    case lang
    when "rust"
      argv[0] && File.basename(argv[0]).match?(/\Acargo(?:\.exe)?\z/i) && argv[1] == "build"
    when "kotlin"
      argv[1] == "--offline" && argv.include?("installDist")
    when "python"
      (argv[1..3] == %w[-I -m venv]) ||
        (argv.include?("pip") && (argv.include?("wheel") || argv.include?("install")))
    else
      false
    end
  end

  def complete_domain?(data, lang)
    rows = data["rows"]
    return false unless rows.is_a?(Array) && rows.size == 4 * 752
    return false unless rows.each_with_index.all? do |row, index|
      row.is_a?(Array) && row.size == 6 && row.all?(Integer) && row.take(2) == index.divmod(752)
    end
    return true unless lang == "ruby"

    calls = data["generated"]
    return false unless data["seed"].eql?(125) && calls.is_a?(Array) && calls.size == 4096

    random = Random.new(125)
    calls.all? { |row| rows.fetch(random.rand(4) * 752 + random.rand(752)).eql?(row) }
  end

  def compare(data, fresh, lang)
    raise Rejection, "invalid_replay_domain" unless complete_domain?(fresh, lang)

    expected = observations(fresh, lang)
    supplied = observations(data, lang)
    batches = lang == "ruby" ? %w[rows generated] : %w[rows]
    unless supplied.eql?(expected)
      if supplied["source_sha256"] != expected["source_sha256"]
        raise Rejection, "source_digest_mismatch"
      end
      minimum = batches.flat_map do |key|
        rows = expected.fetch(key)
        submitted = supplied[key]
        unless submitted.is_a?(Array) && submitted.size == rows.size
          raise Rejection, "domain_size_mismatch"
        end
        rows.each_index.filter_map { |i| rows[i].take(2) unless rows[i].eql?(submitted[i]) }
      end.min
      raise Rejection.new("decision_mismatch", minimum) if minimum
      raise Rejection, "observation_mismatch"
    end

    return "generated_lean_compared" if lang == "ruby"

    artifacts = data.fetch("artifact_sha256")
    rebuilt = fresh.fetch("artifact_sha256")
    names = ->(files) { files.keys.reject { |name| name.include?("/debug/incremental/") }.sort }
    unless !artifacts.empty? && artifacts.values.all? { |sha| SHA.match?(sha) } && names.call(artifacts) == names.call(rebuilt)
      raise Rejection, "build_inventory_mismatch"
    end
    artifacts == rebuilt ? "identical" : "different_build_bytes_or_paths"
  end

  # These packets use the non-verbose Minitest reporter. Match the entire
  # receipt so a success line cannot hide a second, contradictory outcome.
  def test_receipt(log)
    lines = log.gsub("\r\n", "\n").split("\n", -1)
    summary = /\A([1-9]\d*) runs?, [1-9]\d* assertions?, 0 failures?, 0 errors?, 0 skips?\z/
    timing = %r{\AFinished in \d+\.\d+s, \d+\.\d+ runs/s, \d+\.\d+ assertions/s\.\z}
    unless lines.size == 10 && lines.values_at(1, 3, 5, 7, 9).all?(&:empty?) &&
           lines.first.start_with?("Run options: -n ") && lines[2] == "# Running:" &&
           lines[4].match?(/\A\.+\z/) && timing.match?(lines[6]) &&
           (counts = summary.match(lines[8])) && counts[1] == lines[4].size.to_s
      raise Rejection, "test_summary_mismatch"
    end
    lines.values_at(0, 4, 8)
  end

  def check(id, folder, pin, output)
    return check_ruby_rails(folder, pin, output) if id == RUBY_RAILS_ID
    raise Rejection, "unknown_task" unless IDS.include?(id)

    lang = id.split(".").last
    run = parse(read(folder, "run.json", pin))
    raise Rejection, "task_mismatch" unless run.fetch("id") == id
    expected_next_work_id = next_work_id(id, run["result"])
    unless run["next_work_id"].eql?(expected_next_work_id)
      raise Rejection, "next_work_mismatch"
    end

    unless run.fetch("result").eql?("executed") && run.fetch("exit").eql?(0)
      raise Rejection, "unsuccessful_submission"
    end
    log = read(folder, "run.log", run.fetch("log_sha256"))
    data = parse(read(folder, "#{lang}.json", run.fetch("artifact_sha256")))
    receipt = test_receipt(log)
    replay = execute(id, output)
    fresh_log = read(File.dirname(replay.fetch("record")), "run.log", replay.fetch("log_sha256"))
    raise Rejection, "test_summary_mismatch" unless receipt == test_receipt(fresh_log)

    volatile = %w[log record artifact log_sha256 artifact_sha256]
    unless run.except(*volatile).eql?(replay.except(*volatile))
      raise Rejection, "execution_metadata_mismatch"
    end
    fresh = parse(read(File.dirname(replay.fetch("record")), "#{lang}.json", replay.fetch("artifact_sha256")))
    build = compare(data, fresh, lang)
    { result: "observations_reproduced", id: id, original_sha256: pin, replay: replay.fetch("record"),
      next_work_id: expected_next_work_id, build: build,
      original_execution_authenticated: false, close_allowed: false }
  end

  def ruby_rails_record(record)
    normalized = record.to_h { |key, value| [key.to_sym, value] }
    normalized[:dependency_evidence] = record.fetch("dependency_evidence").map do |entry|
      entry.to_h { |key, value| [key.to_sym, value] }
    end
    normalized[:negative_evidence] = record.fetch("negative_evidence").to_h do |key, value|
      [key.to_sym, value]
    end
    if (comparison = record["comparison"]).is_a?(Hash)
      normalized[:comparison] = comparison.to_h do |key, value|
        [key.to_sym, key == "negatives" && value.is_a?(Hash) ? value.to_h { |name, result| [name.to_sym, result] } : value]
      end
    end
    normalized
  rescue KeyError, TypeError, NoMethodError
    {}
  end

  def valid_ruby_rails_outputs?(folder, outputs)
    return false unless outputs.is_a?(Hash) && !outputs.empty? &&
                        outputs.all? do |name, digest|
                          next false unless name.is_a?(String) && !name.empty? && !name.match?(/[\\:]/) &&
                                            name.split("/").none? { |part| part.empty? || part == "." || part == ".." } &&
                                            digest.is_a?(String) && SHA.match?(digest)

                          parent = folder
                          name.split("/")[0...-1].all? do |part|
                            parent = File.join(parent, part)
                            File.lstat(parent).directory?
                          end
                        end

    listed = Dir.glob("**/*", base: folder).select do |name|
      name != "evidence.json" && File.file?(File.join(folder, name))
    end.sort
    return false unless listed == outputs.keys.sort

    outputs.all? { |name, digest| read_ruby_rails_output(folder, name, digest) }
    true
  rescue Rejection, SystemCallError, TypeError
    false
  end

  def read_ruby_rails_output(folder, name, digest)
    path = File.join(folder, name)
    raise Rejection, "invalid_packet_file" unless File.lstat(path).file? && File.size(path) <= 16 * 1024 * 1024

    bytes = File.binread(path)
    raise Rejection, "artifact_digest_mismatch" unless Digest::SHA256.hexdigest(bytes) == digest

    bytes
  end

  def same_or_nested_path?(parent, candidate)
    root = File.realpath(parent).tr("\\", "/").downcase
    path = File.realpath(candidate).tr("\\", "/").downcase
    path == root || path.start_with?("#{root}/")
  end

  def ruby_rails_observations(comparison)
    comparison.except("loaded_library_sha256")
  end

  def ruby_rails_libraries(outputs)
    outputs.select do |name, _digest|
      name.match?(%r{\Aruby-rails/(?:fee|wrong-fee|wrong-symbol)\.(?:dll|so)\z})
    end.sort.to_h
  end

  def ruby_rails_replay_matches?(record, fresh)
    record.fetch("dirty_at_start") == false && record.fetch("clean_at_end") == true &&
      fresh.fetch("dirty_at_start") == false && fresh.fetch("clean_at_end") == true &&
      fresh.fetch("task") == RUBY_RAILS_ID && fresh.fetch("result") == "observed" &&
      fresh.fetch("exit").eql?(0) && fresh.fetch("head") == record.fetch("head") &&
      fresh.fetch("input_sha256") == record.fetch("input_sha256") &&
      ruby_rails_observations(fresh.fetch("comparison")) == ruby_rails_observations(record.fetch("comparison"))
  rescue KeyError, TypeError, NoMethodError
    false
  end

  def check_ruby_rails(folder, pin, output)
    require_relative "ml50_payment_boundary_evidence"
    raise Rejection, "invalid_output_directory" unless File.directory?(output)
    raise Rejection, "invalid_output_directory" if same_or_nested_path?(folder, output)

    record = parse(read(folder, "evidence.json", pin))
    raise Rejection, "task_mismatch" unless record.fetch("task") == RUBY_RAILS_ID
    raise Rejection, "unsuccessful_submission" unless record.fetch("result") == "observed" &&
                                                       record.fetch("exit").eql?(0) &&
                                                       record.fetch("close_allowed") == false
    raise Rejection, "invalid_ruby_rails_evidence" unless
      ::PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(ruby_rails_record(record))

    outputs = record.fetch("output_sha256")
    raise Rejection, "artifact_inventory_mismatch" unless valid_ruby_rails_outputs?(folder, outputs)
    observed = ::PaymentBoundaryEvidence.ruby_rails_comparison(folder, outputs)
    unless observed && JSON.parse(JSON.generate(observed)) == record.fetch("comparison")
      raise Rejection, "native_observation_mismatch"
    end

    fresh_root = Dir.mktmpdir("w95-ruby-rails-recheck-", File.realpath(output))
    fresh_destination = File.join(fresh_root, "run")
    raise Rejection, "local_replay_failed" unless ::PaymentBoundaryEvidence.run_ruby_rails(fresh_destination)

    fresh = parse(File.binread(File.join(fresh_destination, "evidence.json")))
    unless ruby_rails_replay_matches?(record, fresh)
      raise Rejection, "observation_mismatch"
    end

    original_library = record.fetch("comparison").fetch("loaded_library_sha256")
    replay_library = fresh.fetch("comparison").fetch("loaded_library_sha256")
    original_libraries = ruby_rails_libraries(outputs)
    replay_libraries = ruby_rails_libraries(fresh.fetch("output_sha256"))
    build = original_libraries == replay_libraries ? "identical_library_bytes" : "different_build_bytes_or_paths"
    { result: "observations_reproduced", id: RUBY_RAILS_ID, original_sha256: pin,
      replay: File.join(fresh_destination, "evidence.json"),
      build: build, native_library_sha256: { submitted: original_library, replay: replay_library },
      native_libraries_sha256: { submitted: original_libraries, replay: replay_libraries },
      original_execution_authenticated: false, close_allowed: false }
  rescue KeyError, TypeError, NoMethodError, ArgumentError, SystemCallError => error
    raise error if error.is_a?(Rejection)

    raise Rejection, "invalid_ruby_rails_evidence"
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    raise PaymentRecheck::Rejection, "invalid_arguments" unless ARGV.size == 4

    puts JSON.generate(PaymentRecheck.check(*ARGV))
  rescue ArgumentError, JSON::ParserError, KeyError, TypeError, NoMethodError, SystemCallError => e
    reason = e.is_a?(PaymentRecheck::Rejection) ? e.message : "invalid_packet_or_io"
    diagnostic = { result: "rejected", reason: reason, close_allowed: false }
    diagnostic[:input] = e.input if e.is_a?(PaymentRecheck::Rejection) && e.input
    warn JSON.generate(diagnostic)
    exit 1
  end
end
