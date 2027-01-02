# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50ProfileEvidenceTest < Minitest::Test
  def replay
    JSON.parse(File.read(File.expand_path("../audit/ml50-java-113.json", __dir__)))
  end

  def test_reject_incomplete_differential
    ML50::ProfileEvidence.validate_domain!(replay, 113)
    [
      ->(r) { r["inputs"].clear },
      ->(r) { r["observations"].delete("reverse") },
      ->(r) { r["observations"]["lean"][0] = "unknown" },
      ->(r) { r["invalid"].pop },
      ->(r) { r["mutants"][1] = r["mutants"][0] },
      ->(r) { m = r["mutants"].first; m["actual"] = m["expected"] },
      ->(r) { r["mutants"].first["input"] = [] },
      ->(r) { r["mutants"].last["actual"] = "forged" },
      ->(r) { r["rejected"].pop },
      ->(r) { r["log"][12]["argv"].delete("-proc:none") },
      ->(r) { r["log"][13]["stdout"] = r["log"][15]["stdout"] },
      ->(r) { r["log"].find { |l| l["diagnostic"] }["exit"] = 0 },
      ->(r) { r["seed"] = 114 },
      ->(r) { r["java"] = "openjdk 17" },
      ->(r) { r["ir"]["plan"][0] = 99 },
      lambda do |r|
        r["expected"][-1] = "bad"
        r["observations"].each_value { |lane| lane[-1] = "bad" }
      end,
      ->(r) { r["ir"]["profile"] = "other" }
    ].each do |tamper|
      report = replay
      tamper.call(report)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 113) }
    end
  end

  def test_java_signed_arithmetic_and_dispatch_boundaries
    policy = ML50::JavaPolicyEvidence
    pair = [0xd83d, 0xde00]
    assert_equal "NullPointerException", policy.decision([1, -1, [], 1, 0, 0])
    assert_equal "deny", policy.decision([1, 0, pair, 1, 0, 0])
    assert_equal "ArithmeticException", policy.decision([1, 1, pair, 1, 0, 0])
    assert_equal "deny", policy.decision([1, 1, pair, 1, 0, 0], "r.name().length()")
    assert_equal "deny -2 -2", policy.decision([1, 1, pair, -8, 3, 0])
    assert_equal "deny -1 -1", policy.decision([1, 1, pair, -8, 3, 0], " / ")
    assert_equal "deny -2147483648 -2147483648", policy.decision([1, 1, pair, 2**31 - 1, -1, 0])
    assert_equal "deny 1 -9223372036854775808", policy.decision([1, 1, pair, 0, 1, 2**63 - 1])
  end

  def test_roslyn_arithmetic_boundaries
    oracle = ML50::RoslynEvidence
    assert_equal "null", oracle.payroll([nil, 2**31 - 1, 1, nil, 5])
    assert_equal "-100 1", oracle.payroll([-1005, 0, 0, nil, 0, 10])
    assert_equal "102 -2147483648", oracle.payroll([1015, 2**31 - 1, 0])
    assert_equal "OverflowException", oracle.payroll([0, 2**31 - 1, 1])
    assert_equal "missing", oracle.decision(["-", 0, 0, 0])
    assert_equal "deny", oracle.decision(["ok", 5, 0, 0])
    assert_equal "deny -2", oracle.decision(["OK", -5, 0, 2])
    assert_equal "allow 1", oracle.decision(["OK", 5, 0, 4])
    assert_equal "OverflowException", oracle.decision(["OK", -2**31, 0, -1])
  end

  def test_javascript_numeric_types_and_short_circuit
    js = ML50::JavaScriptEvidence
    nan = "n9221120237041090560"
    assert_equal "deny", js.authorize([1, nan, nan, "malformed", 0])
    assert_equal "allow", js.authorize([1, "n0", "n9223372036854775808", "space", 0])
    assert_equal "deny", js.authorize([1, "n0", "b0", "zero", 0])
    assert_equal "allow", js.authorize([1, "n0", "b0", "zero", 0], "id == expected")
    assert_equal "deny", js.authorize([1, "b1", "b1", "b0", 10])
    assert_equal "deny", js.authorize([0, "b1", "b1", "malformed", 0])
    assert_equal "SyntaxError", js.authorize([1, "b1", "b1", "malformed", 0])
    assert_equal "revoked", js.authorize([1, "null", "b1", "malformed", 0])
    assert_equal "missing", js.authorize([1, "undef", "b1", "malformed", 0])
  end

  def test_javascript_replay_detects_coordinated_edits
    original = File.read(File.expand_path("../audit/ml50-javascript-115-e3d24c1.json", __dir__))
    report = JSON.parse(original)
    ML50::ProfileEvidence.validate_domain!(report, 115)
    assert_condition_bindings(report, 115)
    assert_includes report.fetch("criterion_bindings").fetch("inputs"), "lib/ml50/javascript_evidence.rb"
    [
      ->(r) { r["inputs"].reverse! },
      ->(r) { r["seed"] += 1 },
      ->(r) { r["invalid"].reverse! },
      ->(r) { r["ir"]["compiler"] = "unknown" },
      ->(r) { r["rejected"].pop },
      ->(r) { r["mutants"].last["actual"] = "allow" },
      ->(r) { r["log"][9]["stdout"] = r["log"][10]["stdout"] },
      ->(r) { r["log"].find { |entry| entry["diagnostic"] }["exit"] = 0 },
      lambda do |r|
        r["expected"][0] = "deny"
        r["observations"].each_value { |lane| lane[0] = "deny" }
      end
    ].each do |mutate|
      candidate = JSON.parse(original)
      mutate.call(candidate)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(candidate, 115) }
    end
  end

  def test_roslyn_replays_reject_forged_observations_guards_and_mutants
    { 114 => "csharp", 116 => "vb" }.each do |number, language|
      file = File.expand_path("../audit/ml50-#{language}-#{number}-c833c4b.json", __dir__)
      original = File.read(file)
      report = JSON.parse(original)
      ML50::ProfileEvidence.validate_domain!(report, number)
      assert_condition_bindings(report, number)
      assert_includes report.fetch("criterion_bindings").fetch("inputs"), "lib/ml50/roslyn_evidence.rb"
      [
        ->(r) { r["sdk"] = "9.0.100" },
        ->(r) { r["runtime"] = "8.0.29" },
        ->(r) { r["seed"] += 1 },
        ->(r) { r["inputs"].reverse! },
        ->(r) { r["invalid"].pop },
        ->(r) { r["rejected"].clear },
        ->(r) { r["ir"]["plan"].clear },
        ->(r) { r["mutants"].first["actual"] = "forged" },
        ->(r) { r["mutants"].last["input"] = [] },
        ->(r) { r["log"][0]["stdout"] = "0" * 64 },
        ->(r) { r["log"].find { |l| l["diagnostic"] }["exit"] = 0 },
        ->(r) { r["log"].find { |l| l["argv"].include?("reverse") }["stdout"] = "0" * 64 },
        ->(r) { r["log"].last(3).first["argv"][2] = "8.0.29" },
        lambda do |r|
          r["expected"][-1] = "forged"
          r["observations"].each_value { |lane| lane[-1] = "forged" }
        end
      ].each do |mutate|
        candidate = JSON.parse(original)
        mutate.call(candidate)
        assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(candidate, number) }
      end
    end
  end

  def test_java_replay_binds_the_checker_and_all_five_conditions
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-java-113-3dbe5c1.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 113)
    assert_condition_bindings(report, 113)
    assert_includes report.fetch("criterion_bindings").fetch("inputs"), "lib/ml50/java_policy_evidence.rb"
    assert_equal 12, report.fetch("statements").length
  end

  def test_postgres_replay_binds_both_clusters
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-sql-117-b53b076.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 117)
    assert_condition_bindings(report, 117)
    bindings = report.fetch("criterion_bindings")
    assert_includes bindings.fetch("inputs"), "lib/ml50/sql_evidence.rb"
    mutation = bindings.fetch("conditions").find { |c| c["id"] == "117.C3" }
    assert_empty %w[db replay log inputs expected mutants] - mutation.fetch("artifact_digests").keys
  end

  def test_r_vector_execution_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-r-118-dfe7c4b.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 118)
    assert_condition_bindings(report, 118)
    bindings = report.fetch("criterion_bindings")
    assert_includes bindings.fetch("inputs"), "lib/ml50/r_vector_evidence.rb"
    bindings.fetch("conditions").each { |c| assert_includes c.fetch("artifact_digests"), "log" }
  end

  def test_rust_compiler_mode_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-rust-119-43ea835.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 119)
    assert_condition_bindings(report, 119)
    bindings = report.fetch("criterion_bindings")
    assert_includes bindings.fetch("inputs"), "lib/ml50/rust_fee_evidence.rb"
    bindings.fetch("conditions").each { |c| assert_includes c.fetch("artifact_digests"), "log" }
  end

  def test_pascal_build_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-pascal-120-efd9e6c.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 120)
    assert_condition_bindings(report, 120)
    bindings = report.fetch("criterion_bindings")
    assert_includes bindings.fetch("inputs"), "lib/ml50/pascal_evidence.rb"
    assert_equal "unverified", report.fetch("delphi")
    assert_empty %w[compiler replay log mutants] - bindings.fetch("conditions")[2].fetch("artifact_digests").keys
  end

  def test_scratch_browser_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-scratch-121-4424ef1.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 121)
    assert_condition_bindings(report, 121)
    bindings = report.fetch("criterion_bindings")
    assert_includes bindings.fetch("inputs"), "lib/ml50/scratch_evidence.rb"
    assert_empty %w[guard invalid log reverse] - bindings.fetch("conditions")[3].fetch("artifact_digests").keys
  end

  def test_kotlin_compiler_and_jvm_rejections
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-kotlin-137-de726a8.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 137)
    assert_condition_bindings(report, 137)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/kotlin_evidence.rb"
    assert_equal 8, report.fetch("log").count { |entry| entry.key?("diagnostic") }
    [[4, "stdin"], [22, "source"], [23, "diagnostic"], [24, "stdin"], [29, "stdout"]].each do |i, key|
      entry = report.fetch("log").fetch(i)
      original = entry.fetch(key)
      entry[key] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 137) }
      entry[key] = original
    end
    report.fetch("log").delete_at(25)
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 137) }
  end

  def test_ada_optimization_levels_and_replays
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-ada-130-d5dd111.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 130)
    assert_condition_bindings(report, 130)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/ada_evidence.rb"
    assert_equal({ 1808 => 12, 1 => 8 }, report.fetch("runs").map { |run| run.fetch("count") }.tally)
    [[0, "argv"], [3, "source"], [4, "stdout"], [19, "stdin"]].each do |i, key|
      run = report.fetch("runs").fetch(i)
      original = run.fetch(key)
      run[key] = key == "argv" ? original - ["-gnata"] : "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 130) }
      run[key] = original
    end
    report.delete("runs")
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 130) }
  end

  def test_assembly_full_mutation_and_flag_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-assembly-129-2a926b6.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 129)
    assert_condition_bindings(report, 129)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/assembly_evidence.rb"
    assert_equal 65_536, report.dig("add_flags", "native", "count")
    report.fetch("add_flags").each_value { |lane| lane["sha256"] = "0" * 64 }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 129) }
  end

  def test_cobol_full_enumeration_and_counterexample_logs
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-cobol-128-5e01327.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 128)
    assert_condition_bindings(report, 128)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/cobol_evidence.rb"
    assert_equal 1_999_999, report.dig("log", 0, "count")
    report.fetch("log").first(5).each do |entry|
      %w[stdin stdout].each do |key|
        original = entry.fetch(key)
        entry[key] = "0" * 64
        assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 128) }
        entry[key] = original
      end
    end
    report.fetch("log").delete_at(1)
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 128) }
  end

  def test_perl_context_batches_and_canonical_ppi
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-perl-127-e3f2b4a.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 127)
    assert_condition_bindings(report, 127)
    %w[perl_evidence native_json].each do |name|
      assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/#{name}.rb"
    end
    report.fetch("ir").fetch("nodes").first["span"] = [2, 1]
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 127) }
  end

  def test_swift_stable_ast_and_optimized_replay
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-swift-126-ddb3a07.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 126)
    assert_condition_bindings(report, 126)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/swift_evidence.rb"
    assert_equal 168, report.fetch("builds").sum { |build| build.fetch("signals").size }
    report["ir"]["ast"] = "0" * 64
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 126) }
  end

  def test_historical_path_edits_leave_stale_execution_log_digests
    { 123 => "ml50-go-123-8ad05d9.json", 125 => "ml50-ruby-125-2b689fc.json" }.each do |number, file|
      report = JSON.parse(File.binread(File.expand_path("../audit/#{file}", __dir__)))
      ML50::ProfileEvidence.validate_domain!(report, number)
      mismatches = report.fetch("criterion_bindings").fetch("conditions").flat_map do |condition|
        condition.fetch("artifact_digests").filter_map do |key, stored|
          digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report.fetch(key) })
          key unless digest == stored
        end
      end
      assert_equal ["log"], mismatches.uniq, file
      assert_raises(Minitest::Assertion) { assert_condition_bindings(report, number) }
    end
  end

  def test_ruby_leave_typed_rejections_and_migration
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-ruby-125-db0cd16e.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 125)
    assert_condition_bindings(report, 125)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/ruby_leave_evidence.rb"
    assert_equal ["invalid approval signature", "dynamic send", "exception", "unresolved policy method"],
                 report.fetch("rejected")
    report["rejected"][0] = "unreviewed method or type"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 125) }
  end

  def test_fortran_optimized_and_unoptimized_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-fortran-124-1267962.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 124)
    assert_condition_bindings(report, 124)
    %w[fortran_evidence native_json].each do |name|
      assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/#{name}.rb"
    end
  end

  def test_go_fee_both_architectures
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-go-123-db0cd16e.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 123)
    assert_condition_bindings(report, 123)
    assert_includes report.dig("criterion_bindings", "inputs"), "lib/ml50/go_fee_evidence.rb"
    assert_equal({ "386" => 18, "amd64" => 18 }, report["log"].filter_map { |entry| entry["arch"] }.tally)
  end

  def test_php_parser_and_runtime_bindings
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-php-122-dfe0ede.json", __dir__)))
    ML50::ProfileEvidence.validate_domain!(report, 122)
    assert_condition_bindings(report, 122)
    bindings = report.fetch("criterion_bindings")
    %w[php_evidence native_json].each { |name| assert_includes bindings.fetch("inputs"), "lib/ml50/#{name}.rb" }
    assert_empty %w[compiler rejected log] - bindings.fetch("conditions").first.fetch("artifact_digests").keys
  end

  def test_cannot_bind_stale_or_self_declared_commit
    report = replay
    report["commit"] = "a" * 40
    error = assert_raises(RuntimeError) { ML50::ProfileEvidence.bind!(report, 113) }
    assert_equal "commit mismatch", error.message
  end

  def test_python_differential_rejects_coordinated_and_mutant_tampering
    original = File.read(File.expand_path("../audit/ml50-python-110-125074b.json", __dir__))
    fixture = -> { JSON.parse(original) }
    ML50::ProfileEvidence.validate_domain!(fixture.call, 110)
    [
      ->(r) { r["seed"] = 111 },
      ->(r) { r["python"] = "3.11.0" },
      ->(r) { r["ir"]["nodes"][0]["span"] = [0, 0, 0, 0] },
      ->(r) { r["generated_sha256"] = "0" * 64 },
      ->(r) { r["inputs"][0][1] = 1 },
      ->(r) { r["invalid"][0] = [] },
      ->(r) { r["frontend_rejections"].pop },
      ->(r) { r.delete("guard_results") },
      ->(r) { r["guard_results"][0] = "None" },
      ->(r) { r["mutants"][0]["observed"] = "wrong" },
      ->(r) { r["mutants"][0]["change"] = ["//", "+"] },
      lambda do |r|
        r["reverse"] << "# changed"
        r["reverse_sha256"] = Digest::SHA256.hexdigest(r["reverse"])
      end,
      lambda do |r|
        r["expected"][-1] = "424242"
        r["observations"].each_value { |results| results[-1] = "424242" }
      end
    ].each do |mutate|
      report = fixture.call
      mutate.call(report)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 110) }
    end
  end

  def test_python_replay_binds_all_five_condition_hashes_without_granting_approval
    report = JSON.parse(File.read(File.expand_path("../audit/ml50-python-110-125074b.json", __dir__)))
    assert_condition_bindings(report, 110)
  end

  def test_c_packet_replay_and_negative_controls
    original = File.read(File.expand_path("../audit/ml50-c-111-f05db73.json", __dir__))
    packet = JSON.parse(original)
    ML50::ProfileEvidence.validate_domain!(packet, 111)
    assert_condition_bindings(packet, 111)
    [
      ->(r) { r["versions"]["clang"] = "clang version 12.0.0" },
      ->(r) { r["ir"]["plan"][0] = 7 },
      ->(r) { r["seed"] = 1 },
      ->(r) { r["inputs"][0][4] = -1 },
      ->(r) { r["invalid"][0][0] = 0 },
      ->(r) { r["faults"].pop },
      ->(r) { r["guards"]["clang"].delete("null") },
      ->(r) { r["guards"]["gcc"]["short"] = ["4294967296"] },
      ->(r) { r["observations"].delete("clang_reverse") },
      ->(r) { r["log"].find { |l| l["diagnostic"] }["exit"] = 0 },
      ->(r) { r["log"].find { |l| l["diagnostic"] }["stderr"] = Digest::SHA256.hexdigest("") },
      ->(r) { r["log"].find { |l| l["argv"].include?("-O2") && l["argv"].include?("-o") }["argv"].delete("-O2") },
      ->(r) { r["log"].reverse.find { |l| l["argv"].last == "{tmp}/probe" }["stdout"] = "0" * 64 },
      ->(r) { r["mutants"].first["actual"] = "1" },
      ->(r) { r["mutants"].last["change"] = ["+ delta", "- delta"] },
      lambda do |r|
        r["expected"][-1] = "1010101"
        r["observations"].each_value { |lane| lane[-1] = "1010101" }
      end
    ].each do |mutate|
      report = JSON.parse(original)
      mutate.call(report)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 111) }
    end
  end

  def test_cpp_exhaustive_mutant_replay
    original = File.read(File.expand_path("../audit/ml50-cpp-112-2676d9a.json", __dir__))
    order = JSON.parse(original)
    ML50::ProfileEvidence.validate_domain!(order, 112)
    assert_condition_bindings(order, 112)
    assert_equal [10, 131_072, 131_072, 512, 65_280, 127_136], order["mutants"].map { |m| m["differences"] }
    [
      ->(r) { r["mutants"][0]["input"] = [-1, 999, 5] },
      ->(r) { r["mutants"][0]["input"] = [250, 2, 0] },
      ->(r) { r["mutants"][1]["differences"] -= 1 },
      ->(r) { r["mutants"][2]["actual"] = "-9 31 2" },
      ->(r) { r["mutants"][3]["expected"] = "-9 21 1" },
      ->(r) { r["mutants"][4]["change"] = ["price(base)", "0"] },
      ->(r) { r["inputs_sha256"] = "0" * 64 },
      ->(r) { r["lifetime_probe"].clear },
      ->(r) { r["invalid"].first[0] = 0 },
      ->(r) { r["observations"].each_value { |lane| lane["sha256"] = "0" * 64 } },
      ->(r) { r["log"].find { |l| l["diagnostic"] }["exit"] = 0 },
      ->(r) { r["log"].find { |l| l["argv"].include?("-fexceptions") && l["argv"].include?("-o") }["argv"].delete("-fexceptions") },
      ->(r) { r["log"].reverse.find { |l| l["argv"].last == "{tmp}/main" }["stdout"] = "0" * 64 }
    ].each do |mutate|
      report = JSON.parse(original)
      mutate.call(report)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 112) }
    end
  end

  def assert_condition_bindings(report, number)
    snapshot = JSON.parse(File.read(File.expand_path("../ml50/github_conditions.json", __dir__)))
    issue = snapshot.fetch("issues").find { |item| item["number"] == number }
    bindings = report.fetch("criterion_bindings")
    assert_equal issue.fetch("body_sha256"), bindings.fetch("body_sha256")
    refute bindings.fetch("release_eligible")
    conditions = bindings.fetch("conditions")
    assert_equal (1..5).map { |n| "#{number}.C#{n}" }, conditions.map { |c| c["id"] }
    conditions.zip(issue.fetch("conditions")).each do |condition, source|
      assert_equal source.fetch("normalized_sha256"), condition.fetch("normalized_sha256")
      assert_equal "unverified", condition.fetch("status")
      refute_empty condition.fetch("artifact_digests")
      condition.fetch("artifact_digests").each do |key, actual|
        assert_equal RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report.fetch(key) }), actual
      end
    end
  end
end
