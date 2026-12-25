# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require "fileutils"
require "digest"
require "timeout"
require "rbconfig"
require_relative "../lib/rails_formal/gen01"

# GEN-09.W1: independently fixed unary fee/authorization/validation cases are
# exercised through real Rails 8 + RSpec, the public prove-rspec CLI, and an
# independent audit of the generated Lean artifacts and negative mutations.
class Gen09W1Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  W1 = File.join(ROOT, "test/fixtures/gen09/w1")
  LEDGER_PATH = File.join(W1, "evaluation/expected_values.json")
  RAILS_APP = File.join(W1, "rails_app")
  CLI = File.join(ROOT, "tools/spec_workflow.rb")
  ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
  REQUIRED_THEOREMS = %w[
    applicable generalization_sound candidate_semantics candidate_exists
    fresh_pre fresh_not_observed pre_satisfiable strict_witness_original
    strict_witness_not_candidate strict_separation
  ].freeze
  COMMAND_TIMEOUT = 120
  LEAN_TIMEOUT = 300

  def ledger
    @ledger ||= JSON.parse(File.read(LEDGER_PATH, encoding: "utf-8"))
  end

  def case_row(case_id)
    ledger.fetch("cases").find { |row| row.fetch("case_id") == case_id }
  end

  def run_command(env, *command, chdir:, timeout:)
    stdin, stdout, stderr, wait = Open3.popen3(env, *command, chdir: chdir)
    stdin.close
    out_reader = Thread.new { stdout.read rescue "" }
    err_reader = Thread.new { stderr.read rescue "" }
    timed_out = false
    begin
      Timeout.timeout(timeout) { wait.join }
    rescue Timeout::Error
      timed_out = true
      begin
        Process.kill("KILL", wait.pid)
      rescue Errno::ESRCH
        nil
      end
      [stdout, stderr].each { |stream| stream.close unless stream.closed? }
    end
    [out_reader.value, err_reader.value, wait.value, timed_out]
  end

  def run_cli(spec:, candidates:, out: nil, extra: [], chdir: ROOT)
    command = [RbConfig.ruby, CLI, "prove-rspec", "--spec", spec,
               "--candidates", candidates, "--json"]
    command += ["--out", out] if out
    command += extra
    stdout, stderr, status, timed_out = run_command({}, *command, chdir: chdir, timeout: COMMAND_TIMEOUT)
    refute timed_out, "CLI timed out after #{COMMAND_TIMEOUT}s: #{command.inspect}"
    doc = JSON.parse(stdout)
    [doc, status.exitstatus, stderr]
  end

  def copy_rails_app
    Dir.mktmpdir("gen09-w1-") do |tmp|
      app = File.join(tmp, "rails_app")
      FileUtils.cp_r(RAILS_APP, app)
      yield app, tmp
    end
  end

  def expected_evidence_id(path, index, line)
    "#{path}:L#{line}:exp#{index}"
  end

  def expected_rows(row, path: row.fetch("spec"))
    row.fetch("expectations").each_with_index.map do |entry, index|
      entry.merge(
        "target" => row.fetch("target"),
        "id" => expected_evidence_id(path, index + 1, entry.fetch("line"))
      )
    end
  end

  def compare_extracted_to_ledger(evidence, row)
    return "exclusions_present" unless Array(evidence["exclusions"]).empty?

    actual = Array(evidence["expectations"])
    expected = expected_rows(row)
    matches = lambda do |left, right|
      %w[target input expected positive line].all? { |key| left[key] == right[key] }
    end

    missing = expected.reject { |entry| actual.any? { |found| matches.call(found, entry) } }
    unless missing.empty?
      changed = missing.any? do |entry|
        actual.any? do |found|
          %w[target input positive line].all? { |key| found[key] == entry[key] } &&
            found["expected"] != entry["expected"]
        end
      end
      return changed ? "expectation_mismatch" : "missing_expectation"
    end
    return "unexpected_expectation" if actual.any? { |found| expected.none? { |entry| matches.call(found, entry) } }
    return "source_hash_mismatch" unless evidence["source_sha256"] == row.fetch("source_sha256")

    "matched"
  end

  def run_real_rspec(app, spec_name)
    result_path = File.join(app, "rspec-#{spec_name}.json")
    stdout, stderr, status, timed_out = run_command(
      { "BUNDLE_GEMFILE" => nil, "RAILS_ENV" => "test" },
      RbConfig.ruby, "-S", "rspec", "--format", "json", "--out", result_path,
      File.join("spec", "#{spec_name}_spec.rb"), chdir: app, timeout: COMMAND_TIMEOUT
    )
    refute timed_out, "RSpec timed out for #{spec_name}"
    assert status.success?, "RSpec failed for #{spec_name}: #{stderr}\n#{stdout}"
    result = JSON.parse(File.read(result_path, encoding: "utf-8"))
    assert_equal "3.13", result.fetch("version").split(".")[0, 2].join(".")
    summary = result.fetch("summary")
    assert_equal 4, summary.fetch("example_count")
    assert_equal 0, summary.fetch("failure_count")
    assert_equal 0, summary.fetch("pending_count")
    assert_equal 0, summary.fetch("errors_outside_of_examples_count")
    assert result.fetch("examples").all? { |example| example.fetch("status") == "passed" }
    result
  end

  def run_rails_observation(app, tmp, row)
    rows = expected_rows(row).map { |entry| entry.slice("target", "input", "expected", "positive") }
    rows_path = File.join(tmp, "ledger-rows.json")
    File.write(rows_path, JSON.generate(rows), encoding: "utf-8")
    script_path = File.join(tmp, "observe.rb")
    File.write(script_path, <<~'RUBY', encoding: "utf-8")
      require "json"
      require File.expand_path("config/environment", Dir.pwd)
      require File.expand_path("app/services/gen09_w1_fee", Dir.pwd)
      require File.expand_path("app/services/gen09_w1_authorization", Dir.pwd)
      require File.expand_path("app/services/gen09_w1_validation", Dir.pwd)
      rows = JSON.parse(File.read(ARGV.fetch(0), encoding: "utf-8"))
      results = rows.map do |row|
        klass_name, method_name = row.fetch("target").split(".", 2)
        observed = Object.const_get(klass_name).public_send(method_name, *row.fetch("input"))
        holds = row.fetch("positive") ? observed == row.fetch("expected") : observed != row.fetch("expected")
        { "input" => row.fetch("input"), "expected" => row.fetch("expected"),
          "positive" => row.fetch("positive"), "observed" => observed, "holds" => holds }
      end
      puts JSON.generate(
        "rails_version" => Rails.version,
        "ruby_version" => RUBY_VERSION,
        "results" => results
      )
    RUBY
    stdout, stderr, status, timed_out = run_command(
      { "BUNDLE_GEMFILE" => nil, "RAILS_ENV" => "test" },
      RbConfig.ruby, script_path, rows_path, chdir: app, timeout: COMMAND_TIMEOUT
    )
    refute timed_out, "Rails observation timed out"
    assert status.success?, "Rails observation failed: #{stderr}\n#{stdout}"
    observation = JSON.parse(stdout.lines.reverse.find { |line| line.lstrip.start_with?("{") })
    assert_match(/\A8\./, observation.fetch("rails_version"))
    assert_match(/\A3\.4\./, observation.fetch("ruby_version"))
    observation.fetch("results").each do |entry|
      assert_equal true, entry.fetch("holds"), "runtime mismatch: #{entry.inspect}"
    end
  end

  def parse_axiom_reports(stdout)
    reports = {}
    stdout.scan(/'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])/) do |name, line, list|
      axioms = line.start_with?("does not") ? [] : list.split(",").map(&:strip).reject(&:empty?).sort
      reports[name] = (reports[name] || []) | axioms
    end
    reports
  end

  def assert_axiom_audit(stdout, required_names)
    reports = parse_axiom_reports(stdout)
    required_names.each do |name|
      assert reports.key?(name), "missing Lean axiom report for #{name}"
      forbidden = reports.fetch(name) - ALLOWED_AXIOMS
      assert_empty forbidden, "unapproved axiom for #{name}: #{forbidden.inspect}"
    end
    union = reports.values.flatten.uniq.sort
    assert_empty union - ALLOWED_AXIOMS, "unapproved axiom union: #{union.inspect}"
    refute_includes union, "sorryAx"
    reports
  end

  def independent_lean_audit(lean_path, proof_meta, row, tmp)
    source = File.binread(lean_path).force_encoding("UTF-8")
    assert_equal proof_meta.fetch("lean_sha256"), Digest::SHA256.hexdigest(source)
    refute_match(/\bsorry\b|\badmit\b/, source)
    refute_match(/^\s*axiom\b/m, source)
    assert_includes source, "-- payload_sha256: #{proof_meta.fetch('payload_sha256')}"

    stdout, stderr, status, timed_out = run_command(
      {}, "lake", "env", "lean", lean_path, chdir: ROOT, timeout: LEAN_TIMEOUT
    )
    refute timed_out, "lake env lean timed out for #{lean_path}"
    assert status.success?, "lake env lean failed: #{stderr}\n#{stdout}"
    assert_axiom_audit(stdout, REQUIRED_THEOREMS)

    audit_path = File.join(tmp, "independent_audit_#{row.fetch('case_id')}.lean")
    audit_source = +source
    audit_source << "\n-- independent GEN09.W1 type and axiom audit\n"
    audit_source << "example : #{row.fetch('type_expr')} := generalization_sound\n"
    audit_source << "#print axioms generalization_sound\n"
    audit_source << "#print axioms strict_separation\n"
    audit_source << "#print axioms strict_witness_not_candidate\n"
    File.write(audit_path, audit_source, encoding: "utf-8")
    audit_out, audit_err, audit_status, audit_timeout = run_command(
      {}, "lake", "env", "lean", audit_path, chdir: ROOT, timeout: LEAN_TIMEOUT
    )
    refute audit_timeout, "independent Lean audit timed out"
    assert audit_status.success?, "independent Lean audit failed: #{audit_err}\n#{audit_out}"
    assert_axiom_audit(audit_out, %w[generalization_sound strict_separation strict_witness_not_candidate])
  end

  def verify_positive_case(case_id)
    row = case_row(case_id)
    copy_rails_app do |app, tmp|
      spec_path = File.join(app, "spec", "#{case_id}_spec.rb")
      assert_equal row.fetch("source_sha256"), Digest::SHA256.file(spec_path).hexdigest
      assert_equal row.fetch("source_sha256"), Digest::SHA256.hexdigest(File.binread(File.join(ROOT, row.fetch("spec"))))

      run_real_rspec(app, case_id)
      run_rails_observation(app, tmp, row)

      evidence = RailsFormal::Gen01.extract(source: File.binread(spec_path), path: spec_path)
      assert_equal "matched", compare_extracted_to_ledger(evidence, row)
      assert_equal "extracted", evidence.fetch("status")
      assert_equal 4, evidence.dig("counts", "expectations")
      assert_equal 0, evidence.dig("counts", "exclusions")
      assert_empty evidence.fetch("exclusions")
      actual_rows = expected_rows(row, path: spec_path)
      assert_equal actual_rows.map { |entry| entry.fetch("id") }.sort,
                   evidence.fetch("expectations").map { |entry| entry["id"] }.sort
      actual_rows.each do |entry|
        line_text = File.read(spec_path, encoding: "utf-8").lines.fetch(entry.fetch("line") - 1)
        assert_includes line_text, "expect("
        assert_includes line_text, entry.fetch("positive") ? ".to" : ".not_to"
      end

      out_dir = File.join(tmp, "out-#{case_id}")
      candidate_path = File.join(ROOT, row.fetch("candidate"))
      doc, exit_code, stderr = run_cli(
        spec: spec_path, candidates: candidate_path, out: out_dir
      )
      assert_equal 0, exit_code, "CLI failed for #{case_id}: #{stderr}\n#{doc.inspect}"
      assert_equal "underspecified", doc.fetch("status")
      assert_equal "verified", doc.fetch("formal_status")
      assert_nil doc["reason"]
      assert_equal 1, doc.dig("counts", "total_targets")
      assert_equal 4, doc.dig("counts", "total_expectations")
      assert_equal 0, doc.dig("counts", "excluded")
      assert_equal 1, doc.dig("counts", "passed")
      assert_equal 0, doc.dig("counts", "failed")
      assert_equal spec_path, doc.dig("source", "path")
      assert_equal row.fetch("source_sha256"), doc.dig("source", "sha256")
      assert_equal row.fetch("source_sha256"), doc.dig("provenance", "source_sha256")
      assert_equal row.fetch("target"), doc.dig("group", "target")
      assert_equal row.fetch("input_type"), doc.dig("group", "input_type")
      assert_equal row.fetch("output_type"), doc.dig("group", "output_type")
      expected_ids = expected_rows(row, path: spec_path).map { |entry| entry.fetch("id") }.sort
      assert_equal expected_ids, doc.dig("group", "expectation_ids").sort
      assert_equal expected_ids, doc.dig("provenance", "evidence_ids").sort
      assert_equal "proved", doc.dig("dimensions", "entailment", "status")
      assert_equal "proved", doc.dig("dimensions", "strictness", "status")
      assert_equal "proved", doc.dig("dimensions", "satisfiability", "status")
      assert_equal "unknown", doc.dig("dimensions", "rails_observation", "status")
      assert_equal "unknown", doc.dig("dimensions", "implementation_equivalence", "status")

      record = doc.fetch("candidates").find { |entry| entry["id"] == row.fetch("candidate_id") }
      refute_nil record
      assert_equal "proved", record.fetch("status")
      assert_nil record["reason"]
      assert_equal row.fetch("candidate_id"), doc.fetch("active_candidate_ids").first
      assert_equal expected_ids, record.fetch("evidence_ids").sort
      assert_equal row.fetch("theorem_decl"), record.dig("proof", "theorem")
      assert_equal record.fetch("payload_sha256"), record.dig("proof", "payload_sha256")
      assert_equal row.fetch("source_sha256"), record.dig("proof", "source_sha256")
      assert_equal %w[proved proved proved], %w[entailment strictness satisfiability].map { |key| record.dig("formal", key, "status") }
      assert_equal expected_ids, record.dig("formal", "coverage", "expectation_ids").sort
      assert_equal "all_original_expectations", record.dig("formal", "coverage", "status")
      assert record.fetch("proof").fetch("axioms").all? { |axiom| ALLOWED_AXIOMS.include?(axiom) }

      report_path = File.join(out_dir, "report.json")
      assert File.file?(report_path)
      report = JSON.parse(File.read(report_path, encoding: "utf-8"))
      assert_equal "verified", report.fetch("formal_status")
      assert_equal row.fetch("source_sha256"), report.dig("source", "sha256")

      safe_id = row.fetch("candidate_id")
      lean_path = File.join(out_dir, "#{safe_id}.lean")
      proof_meta_path = File.join(out_dir, "#{safe_id}.proof.json")
      assert File.file?(lean_path)
      assert File.file?(proof_meta_path)
      assert_equal Digest::SHA256.hexdigest(File.binread(lean_path)),
                   record.dig("proof", "lean_sha256")
      proof_meta = JSON.parse(File.read(proof_meta_path, encoding: "utf-8"))
      assert_equal "proved", proof_meta.fetch("status")
      assert_nil proof_meta["reason"]
      assert_equal row.fetch("candidate_id"), proof_meta.fetch("candidate_id")
      assert_equal row.fetch("source_sha256"), proof_meta.fetch("source_sha256")
      assert_equal spec_path, proof_meta.fetch("source_path")
      assert_equal row.fetch("theorem_decl"), proof_meta.fetch("theorem")
      assert_equal record.fetch("payload_sha256"), proof_meta.fetch("payload_sha256")
      assert_equal false, proof_meta.fetch("proof_reused")
      assert_equal record.dig("proof", "lean_sha256"), proof_meta.fetch("lean_sha256")

      independent_lean_audit(lean_path, proof_meta, row, tmp)
    end
  end

  def test_fee_case_runs_rails8_rspec_cli_and_independent_lean_audit
    verify_positive_case("fee")
  end

  def test_authorization_case_runs_rails8_rspec_cli_and_independent_lean_audit
    verify_positive_case("authorization")
  end

  def test_validation_case_runs_rails8_rspec_cli_and_independent_lean_audit
    verify_positive_case("validation")
  end

  def test_train_eval_split_is_disjoint_and_held_out
    ledger.fetch("cases").each do |row|
      train = row.fetch("expectations").select { |entry| entry.fetch("split") == "train" }
      eval_rows = row.fetch("expectations").select { |entry| entry.fetch("split") == "eval" }
      refute_empty train
      refute_empty eval_rows
      assert_empty train & eval_rows
      assert_equal row.fetch("expectations"), (train + eval_rows)
    end
  end

  def test_tampered_expectation_is_detected_at_extract_and_cli_proof
    row = case_row("fee")
    copy_rails_app do |app, _tmp|
      spec_path = File.join(app, "spec/fee_spec.rb")
      source = File.binread(spec_path)
      mutated = source.sub("Gen09W1Fee.fee(100)).to eq(13)", "Gen09W1Fee.fee(100)).to eq(14)")
      refute_equal source, mutated
      File.binwrite(spec_path, mutated)

      evidence = RailsFormal::Gen01.extract(source: File.binread(spec_path), path: spec_path)
      assert_equal "expectation_mismatch", compare_extracted_to_ledger(evidence, row)

      doc, exit_code, = run_cli(
        spec: spec_path, candidates: File.join(ROOT, row.fetch("candidate"))
      )
      refute_equal 0, exit_code
      refute_equal "verified", doc.fetch("formal_status")
      assert_equal "partial_failure", doc.fetch("status")
      record = doc.fetch("candidates").first
      assert_equal "refuted", record.fetch("status")
      assert_equal "expectation_value_mismatch", record.fetch("reason")
    end
  end

  def test_dropped_expectation_is_detected_and_not_counted_as_full_success
    row = case_row("validation")
    copy_rails_app do |app, _tmp|
      spec_path = File.join(app, "spec/validation_spec.rb")
      lines = File.binread(spec_path).lines
      start = lines.index { |line| line.include?("rejects the held out quantity above the limit") }
      refute_nil start
      dropped = lines[0...(start - 1)].join + "end\n"
      File.binwrite(spec_path, dropped)

      evidence = RailsFormal::Gen01.extract(source: File.binread(spec_path), path: spec_path)
      assert_equal 3, evidence.dig("counts", "expectations")
      assert_equal "missing_expectation", compare_extracted_to_ledger(evidence, row)

      doc, exit_code, = run_cli(
        spec: spec_path, candidates: File.join(ROOT, row.fetch("candidate"))
      )
      assert_equal 0, exit_code
      assert_equal 3, doc.dig("counts", "total_expectations")
      assert_equal 3, doc.dig("group", "expectations")
      refute_equal expected_rows(row).length, doc.dig("group", "expectation_ids").length
    end
  end

  def test_contradiction_is_rejected_before_proof
    doc, exit_code, = run_cli(
      spec: File.join(W1, "negative/contradiction_spec.rb"),
      candidates: File.join(ROOT, case_row("fee").fetch("candidate"))
    )
    assert_equal 2, exit_code
    assert_equal "invalid_input", doc.fetch("status")
    assert_equal "unverified", doc.fetch("formal_status")
    assert_equal "conflicts_present", doc.fetch("reason")
    assert_empty doc.fetch("candidates")
  end

  def test_overfit_candidate_passes_training_only_but_fails_held_out_eval
    row = case_row("fee")
    copy_rails_app do |app, tmp|
      spec_path = File.join(app, "spec/fee_spec.rb")
      lines = File.binread(spec_path).lines
      start = lines.index { |line| line.include?("charges the held out evaluation amount") }
      refute_nil start
      training_path = File.join(tmp, "fee_training_only_spec.rb")
      File.binwrite(training_path, lines[0...start].join + "end\n")
      overfit_candidate = File.join(ROOT, "test/fixtures/gen09/w1/candidates/fee_overfit_candidate.json")

      train_doc, train_exit, train_err = run_cli(
        spec: training_path, candidates: overfit_candidate
      )
      assert_equal 0, train_exit, "#{train_err}\n#{train_doc.inspect}"
      assert_equal "verified", train_doc.fetch("formal_status")
      assert_equal 2, train_doc.dig("counts", "total_expectations")
      assert_equal "proved", train_doc.fetch("candidates").first.fetch("status")

      full_doc, full_exit, = run_cli(
        spec: spec_path, candidates: overfit_candidate
      )
      refute_equal 0, full_exit
      assert_equal "partial_failure", full_doc.fetch("status")
      assert_equal "unverified", full_doc.fetch("formal_status")
      record = full_doc.fetch("candidates").first
      assert_equal "refuted", record.fetch("status")
      assert_equal "target_input_outside_precondition", record.fetch("reason")
      assert_equal row.fetch("source_sha256"), full_doc.dig("source", "sha256")
    end
  end

  def test_unsupported_matcher_is_explicit_exclusion_and_cli_rejects_it
    spec_path = File.join(W1, "negative/unsupported_matcher_spec.rb")
    evidence = RailsFormal::Gen01.extract(source: File.binread(spec_path), path: spec_path)
    assert_equal 1, evidence.fetch("expectations").length
    assert_equal 1, evidence.fetch("exclusions").length
    exclusion = evidence.fetch("exclusions").first
    assert_equal "unsupported", exclusion.fetch("kind")
    assert_includes exclusion.fetch("reason"), "unsupported matcher"
    assert_includes exclusion.fetch("reason"), "satisfy"
    refute_equal "extracted", evidence.fetch("status")

    doc, exit_code, = run_cli(
      spec: spec_path, candidates: File.join(ROOT, case_row("fee").fetch("candidate"))
    )
    assert_equal 2, exit_code
    assert_equal "invalid_input", doc.fetch("status")
    assert_equal "unverified", doc.fetch("formal_status")
    assert_equal "exclusions_present", doc.fetch("reason")
    assert_empty doc.fetch("candidates")
  end

  def test_stale_proof_is_detected_by_source_lean_digest_and_reproposal_invalidation
    row = case_row("fee")
    copy_rails_app do |app, tmp|
      spec_path = File.join(app, "spec/fee_spec.rb")
      out_dir = File.join(tmp, "out")
      doc, exit_code, err = run_cli(
        spec: spec_path,
        candidates: File.join(ROOT, row.fetch("candidate")),
        out: out_dir
      )
      assert_equal 0, exit_code, err
      assert_equal "verified", doc.fetch("formal_status")
      proof_path = File.join(out_dir, "#{row.fetch('candidate_id')}.proof.json")
      proof_meta = JSON.parse(File.read(proof_path, encoding: "utf-8"))
      lean_path = File.join(out_dir, "#{row.fetch('candidate_id')}.lean")

      stale_source_spec = File.join(tmp, "changed_spec.rb")
      File.binwrite(stale_source_spec, File.binread(spec_path) + "# changed after proof\n")
      assert_equal "evidence_stale_source", reverify(stale_source_spec, lean_path, proof_meta)

      original_lean = File.binread(lean_path)
      File.binwrite(lean_path, original_lean + "\n-- tampered after proof\n")
      assert_equal "evidence_stale_lean", reverify(spec_path, lean_path, proof_meta)
      File.binwrite(lean_path, original_lean)

      replacement = JSON.parse(File.read(File.join(ROOT, row.fetch("candidate")), encoding: "utf-8"))
      replacement["id"] = "#{row.fetch('candidate_id')}-reproposed"
      replacement_path = File.join(tmp, "replacement.json")
      File.write(replacement_path, JSON.generate(replacement), encoding: "utf-8")
      reproposed, reproposal_exit, reproposal_err = run_cli(
        spec: spec_path,
        candidates: File.join(ROOT, row.fetch("candidate")),
        extra: ["--reproposal", replacement_path]
      )
      assert_equal 0, reproposal_exit, reproposal_err
      assert_equal "invalidated", reproposed.fetch("status")
      assert_equal "verified", reproposed.fetch("formal_status")
      assert_equal "invalidated", reproposed.dig("reproposal", "old_proof_status")
      assert_equal false, reproposed.dig("reproposal", "proof_reused")
      assert_equal "gen09-fee-div10-plus3", reproposed.dig("reproposal", "old_candidate_id")
      assert_equal "#{row.fetch('candidate_id')}-reproposed", reproposed.dig("reproposal", "new_candidate_id")
      old_record = reproposed.fetch("candidates").find { |entry| entry["id"] == row.fetch("candidate_id") }
      new_record = reproposed.fetch("candidates").find { |entry| entry["id"] == "#{row.fetch('candidate_id')}-reproposed" }
      assert_equal "invalidated", old_record.fetch("status")
      assert_equal "invalidated", old_record.dig("proof", "status")
      assert_equal "proved", new_record.fetch("status")
      assert_equal false, JSON.parse(File.read(File.join(out_dir, "#{row.fetch('candidate_id')}.proof.json"), encoding: "utf-8"))["proof_reused"]
    end
  end

  def reverify(spec_path, lean_path, proof_meta)
    current_source = Digest::SHA256.file(spec_path).hexdigest
    return "evidence_stale_source" unless current_source == proof_meta.fetch("source_sha256")
    current_lean = Digest::SHA256.file(lean_path).hexdigest
    return "evidence_stale_lean" unless current_lean == proof_meta.fetch("lean_sha256")

    "fresh"
  end
end
