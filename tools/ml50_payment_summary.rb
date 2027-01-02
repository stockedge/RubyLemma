# frozen_string_literal: true

require_relative "ml50_payment_recheck"

# W95.4 local public projection. The only inputs are a fixed task ID and
# private destination. Never print child output, paths or submitted data.
module PaymentSummary
  module_function

  # W95.7 reports observations from the payment consumer only. The W191
  # range error is a contract expectation, never a native execution claim.
  # The caller has already matched the complete ordered domain and oracle.
  def fee_boundary(rows)
    last_shared = rows.select { |row| row[1] == 750 }
    outside = rows.select { |row| row[1] == 751 }
    [last_shared, outside].each do |batch|
      raise ArgumentError unless batch.map(&:first) == [0, 1, 2, 3]
      raise ArgumentError unless batch.all? { |row| row.size == 6 && row.all?(Integer) }
    end
    { shared_domain_rows: rows.count { |row| row[1].between?(0, 750) }, payment_only_rows: outside.size,
      at_750: last_shared, at_751: outside, w191_expected_at_751: "range_error", w191_execution: "not_run" }
  end

  def run(id, output)
    start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    run = PaymentRecheck.execute(id, output)
    record = run.fetch("record")
    checked = PaymentRecheck.check(id, File.dirname(record), Digest::SHA256.file(record).hexdigest, output)
    raise ArgumentError unless checked.fetch(:result) == "observations_reproduced"

    replay = checked.fetch(:replay)
    language = id.split(".").last
    packet = PaymentRecheck.parse(File.binread(replay))
    bytes = PaymentRecheck.read(File.dirname(replay), "#{language}.json", packet.fetch("artifact_sha256"))
    data = PaymentRecheck.parse(bytes)
    oracle = File.expand_path("../test/fixtures/ml50/dogfood/ruby/oracle.py", __dir__)
    out, _, status = Open3.capture3(ENV.fetch("ML50_DOGFOOD_PYTHON", "python3"), oracle)
    raise ArgumentError unless status.success?

    expected = JSON.parse(out)
    domain = (0..3).to_a.product((0..751).to_a)
    rows = data.fetch("rows")
    raise ArgumentError unless [expected, rows].all? { |batch| batch.map { |r| r.take(2) }.eql?(domain) }

    failures = rows.zip(expected).count { |actual, want| !actual.eql?(want) }
    raise ArgumentError unless failures.zero?

    samples = data["generated"]&.size
    inputs = if language == "ruby"
               data.fetch("mutants").map { |row| row.fetch("minimum") }
             else
               data.fetch("mutant_differences").map { |want, _got| want.take(2) }
             end
    raise ArgumentError if inputs.empty? || !inputs.all? { |pair| domain.include?(pair) }

    elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start
    { schema_version: 1, task: id, feature: "payment_policy", status: "tested",
      contract: "W95.7", fee_boundary: fee_boundary(rows), domain_size: domain.size, executed: rows.size, failures: failures,
      coverage: "exhaustive_finite_domain", random_calls: samples, mutation_inputs: inputs,
      replay: "observations_reproduced", model_theorem: "ML50.DogfoodPolicy.correct",
      runtime_equivalence: "unknown", local_elapsed_ms: (elapsed * 1000).round,
      setup_ms: nil, interventions: nil, ci: "not_run", production: "not_run",
      close_allowed: false }
  end
end

if $PROGRAM_NAME == __FILE__
  failure = { schema_version: 1, status: "error", close_allowed: false }
  unless ARGV.size == 2 && PaymentRecheck::IDS.include?(ARGV.first) && File.directory?(ARGV.last)
    puts JSON.generate(failure.merge(reason: "invalid_arguments"))
    exit 2
  end
  begin
    puts JSON.generate(PaymentSummary.run(*ARGV))
  rescue StandardError
    puts JSON.generate(failure.merge(reason: "local_comparison_incomplete"))
    exit 1
  end
end
