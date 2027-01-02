# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fiddle"
require_relative "../tools/ml50_payment_boundary_evidence"

class PaymentBoundaryEvidenceTest < Minitest::Test
  TOOL = File.expand_path("../tools/ml50_payment_boundary_evidence.rb", __dir__)

  def payment_fixture
    rows = (0..3).to_a.product((0..751).to_a).map do |role, amount|
      allowed = [1, 2].include?(role) && amount.between?(1, 750)
      approved = allowed && (role == 2 || amount <= 250)
      fee = amount.div(10) + (amount >= 375 ? 3 : 5)
      [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, approved ? amount + fee : 0]
    end
    calls = rows.map { |_, n, _, _, fee, _| n == 751 ? [751, 1, 0xA5A5A5A5] : [n, 0, fee] }
    calls << [nil, 2, nil]
    [rows, calls]
  end

  def test_matrix_requires_four_distinct_contracts_and_all_outside_rows
    rows, calls = payment_fixture
    reports = %w[ruby rust kotlin python].to_h do |language|
      [language, PaymentBoundaryEvidence.contracts(language, rows, calls, calls)]
    end
    result = PaymentBoundaryEvidence.matrix(reports)
    assert_equal 12_032, result.fetch(:inputs)
    refute result.fetch(:close_allowed)
    assert_equal %w[kotlin python ruby rust], result.fetch(:comparisons).keys.sort
    assert_equal [false, false, 0], result.dig(:comparisons, "ruby", :at_751, 0).values_at(:allowed, :approved, :net)
    assert_nil PaymentBoundaryEvidence.matrix(reports.except("ruby"))
    assert_nil PaymentBoundaryEvidence.matrix(reports.merge("rust" => reports.fetch("ruby")))
    original = reports.fetch("kotlin")
    [{ native_contract: "W95.7" }, { payment_contract: "W191.1" }, { shared_fee_matches: 3003 },
     { at_751: original.fetch(:at_751).drop(1) }, { range_errors: 0 }].each do |change|
      assert_nil PaymentBoundaryEvidence.matrix(reports.merge("kotlin" => original.merge(change)))
    end
    reports.fetch("python").fetch(:at_751).last[:approved] = true
    assert_nil PaymentBoundaryEvidence.matrix(reports)
  end

  def test_comparison_binds_both_observers_to_the_saved_library
    rows, calls = payment_fixture
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "ruby"))
      hashes = {}
      save = lambda do |name, bytes|
        File.binwrite(File.join(dir, name), bytes)
        hashes[name] = Digest::SHA256.hexdigest(bytes)
      end
      library = Gem.win_platform? ? "ruby/fee.dll" : "ruby/fee.so"
      digest = save.call(library, "original bytes")
      artifact = save.call("ruby/ruby.json", JSON.generate(rows: rows))
      save.call("ruby/oracle.json", JSON.generate(rows))
      save.call("ruby/run.json", JSON.generate(id: "W95.2.ruby", language: "ruby", contract: "W95.7",
                                              head: "revision", result: "executed", exit: 0, artifact_sha256: artifact))
      compare = lambda do |ctypes, fiddle|
        native = { observations: { calls: calls, library_sha256: ctypes },
                   fiddle: { observations: { calls: calls, library_sha256: fiddle } } }
        save.call("ruby/native.json", JSON.generate(native))
        PaymentBoundaryEvidence.comparison(dir, "ruby", "ruby/run.json", hashes, "revision")
      end
      assert compare.call(digest, digest)
      refute compare.call(digest, "0" * 64)
      refute compare.call("0" * 64, digest)
      refute compare.call("0" * 64, "0" * 64)
      refute compare.call(nil, nil)
      File.binwrite(File.join(dir, library), "different bytes")
      refute compare.call(digest, digest)
      hashes.delete(library)
      refute compare.call(nil, nil)
    end
  end

  def test_ruby_rails_comparison_binds_loaded_binary_and_negative_witnesses
    rows, _ = payment_fixture
    Dir.mktmpdir do |dir|
      root = File.join(dir, "ruby-rails")
      Dir.mkdir(root)
      hashes = {}
      save = lambda do |name, value|
        path = File.join(root, name)
        File.binwrite(path, value)
        hashes["ruby-rails/#{name}"] = Digest::SHA256.file(path).hexdigest
      end
      library = Gem.win_platform? ? "fee.dll" : "fee.so"
      save.call(library, "loaded native bytes")
      loaded_path = File.realpath(File.join(root, library)).tr("\\", "/")
      wrong_library = Gem.win_platform? ? "wrong-fee.dll" : "wrong-fee.so"
      wrong_symbol = Gem.win_platform? ? "wrong-symbol.dll" : "wrong-symbol.so"
      data_symbol = Gem.win_platform? ? "data-symbol.dll" : "data-symbol.so"
      save.call(wrong_library, "mutated native bytes")
      wrong_library_path = File.realpath(File.join(root, wrong_library)).tr("\\", "/")
      save.call(wrong_symbol, "renamed symbol bytes")
      save.call(data_symbol, "binary data contains ml50_fee_v1 but exports ml50_fee_v2")
      calls = rows.map do |role, amount, _allowed, _approved, fee, _net|
        amount == 751 ? [role, amount, 1, 0xA5A5A5A5] : [role, amount, 0, fee]
      end
      native = { library_path: loaded_path, loaded_module_path: loaded_path,
                 library_sha256: hashes.fetch("ruby-rails/#{library}"),
                 loaded_module_sha256: hashes.fetch("ruby-rails/#{library}"), calls: calls }
      events = rows.map do |role, amount, *_|
        event = [role, amount, "allowed?", "approved?", "quote_fee", "observe"]
        event << "fee" if amount == 751
        event << "net"
      end
      save.call("rails.json", JSON.generate(decisions: rows, native: native, method_events: events,
                                                rejections: [422] * 7,
                                                database: { changes: 0, statements: [] }))
      w191_calls = calls.map { |_role, amount, status, value| [amount, status, value] } + [[nil, 2, nil]]
      save.call("native.json", JSON.generate(
        observer: ["python3", "native/call_fee.py"],
        observations: { library_sha256: hashes.fetch("ruby-rails/#{library}"), calls: w191_calls },
        fiddle: { ruby: RUBY_DESCRIPTION, version: Fiddle::VERSION,
                  observations: { library_sha256: hashes.fetch("ruby-rails/#{library}"), calls: w191_calls } }
      ))
      save.call("oracle.json", JSON.generate(rows))
      save.call("negative.json", JSON.generate(
        wrong_library: { detected: true, sha256: hashes.fetch("ruby-rails/#{wrong_library}"),
                         loaded_module_path: wrong_library_path, loaded_module_sha256: hashes.fetch("ruby-rails/#{wrong_library}"),
                         observed: [2, 375, 1, 1, 42, 417] },
        wrong_symbol: { exit: 1, stdout_empty: true, missing_symbol: true, sha256: hashes.fetch("ruby-rails/#{wrong_symbol}") },
        symbol_data_only: { exit: 1, stdout_empty: true, missing_symbol: true, ruby_missing_symbol: true,
                            has_name_bytes: true, sha256: hashes.fetch("ruby-rails/#{data_symbol}") },
        bypass: { quote_fee_called: false, decision: [2, 375, 1, 1, 40, 415],
                  method_events: %w[allowed? approved? fee observe net], native_calls: 1 }
      ))

      comparison = PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      assert_equal ["Ruby/Rails", 3008, 3004, 4, true],
                   comparison.fetch_values(:consumer, :input_pairs, :common_fee_matches, :range_errors, :loaded_path_verified)
      assert_equal [false, false, 78, 0, 1], comparison.fetch(:at_751).map { |r| r.values_at(:allowed, :approved, :payment_fee, :net, :native_status) }.first

      valid_negative = JSON.parse(File.binread(File.join(root, "negative.json")))
      wrong_type_negative = Marshal.load(Marshal.dump(valid_negative))
      wrong_type_negative.fetch("symbol_data_only")["missing_symbol"] = "true"
      File.binwrite(File.join(root, "negative.json"), JSON.generate(wrong_type_negative))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      wrong_type_negative = Marshal.load(Marshal.dump(valid_negative))
      wrong_type_negative.fetch("wrong_library")["detected"] = "true"
      File.binwrite(File.join(root, "negative.json"), JSON.generate(wrong_type_negative))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      wrong_type_negative = Marshal.load(Marshal.dump(valid_negative))
      wrong_type_negative.fetch("bypass")["quote_fee_called"] = "false"
      File.binwrite(File.join(root, "negative.json"), JSON.generate(wrong_type_negative))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      File.binwrite(File.join(root, "negative.json"), JSON.generate(valid_negative))

      # A valid file digest alone is not enough: bind both independent native
      # observers to the complete actual payment sequence and the same library.
      tampered_native = { observer: ["python3", "native/call_fee.py"],
                          observations: { library_sha256: hashes.fetch("ruby-rails/#{library}"), calls: w191_calls.map(&:dup) },
                          fiddle: { observations: { library_sha256: hashes.fetch("ruby-rails/#{library}"), calls: w191_calls.map(&:dup) } } }
      tampered_native[:observations][:calls][1500][1] = 1
      assert_equal w191_calls, tampered_native[:fiddle][:observations][:calls]
      save.call("native.json", JSON.generate(tampered_native))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      tampered_native[:observations][:calls][1500][1] = 0
      tampered_native[:fiddle][:observations][:calls][1500][2] += 1
      assert_equal w191_calls, tampered_native[:observations][:calls]
      save.call("native.json", JSON.generate(tampered_native))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      tampered_native[:fiddle][:observations][:calls][1500][2] -= 1
      tampered_native[:fiddle][:observations][:library_sha256] = "0" * 64
      save.call("native.json", JSON.generate(tampered_native))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      save.call("native.json", JSON.generate(
        observer: ["python3", "native/call_fee.py"],
        observations: { library_sha256: hashes.fetch("ruby-rails/#{library}"), calls: w191_calls },
        fiddle: { ruby: RUBY_DESCRIPTION, version: Fiddle::VERSION,
                  observations: { library_sha256: hashes.fetch("ruby-rails/#{library}"), calls: w191_calls } }
      ))

      inputs = { "#{PaymentBoundaryEvidence::FIXTURE}/native/fee.c" => Digest::SHA256.hexdigest("C source") }
      g102 = { criteria: %w[95.G101 95.G102], comparison: comparison, input_sha256: inputs,
               dirty_at_start: false, clean_at_end: true,
               output_sha256: hashes, result: "observed", close_allowed: false }
             .merge(PaymentBoundaryEvidence.ruby_rails_g102_details(inputs: inputs, outputs: hashes,
                                                                     complete: true, comparison: comparison))
      assert PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102)
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(dirty_at_start: true))
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(clean_at_end: false))
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(dependency_evidence: []))
      duplicate_dependency = g102.fetch(:dependency_evidence) + g102.fetch(:dependency_evidence)
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(dependency_evidence: duplicate_dependency))
      wrong_dependency = g102.fetch(:dependency_evidence).map { |entry| entry.merge(observation_path: "ruby-rails/rails.json") }
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(dependency_evidence: wrong_dependency))
      nil_dependency_hash = g102.fetch(:dependency_evidence).map { |entry| entry.merge(observation_sha256: nil) }
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(dependency_evidence: nil_dependency_hash))
      incomplete_negatives = g102.fetch(:negative_evidence).merge(cases: %w[bypass wrong_symbol])
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(negative_evidence: incomplete_negatives))
      false_negative = g102.fetch(:comparison).merge(negatives: { bypass: true, wrong_library: false, wrong_symbol: true,
                                                                  symbol_data_only: true })
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(comparison: false_negative))
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(g102.merge(unmet: %w[unrelated_claim], next_task: nil))

      partial_outputs = hashes.except("ruby-rails/native.json", "ruby-rails/negative.json")
      partial = { criteria: %w[95.G101 95.G102], comparison: nil, input_sha256: inputs,
                  dirty_at_start: true, clean_at_end: false, output_sha256: partial_outputs,
                  result: "incomplete", close_allowed: false }
                .merge(PaymentBoundaryEvidence.ruby_rails_g102_details(inputs: inputs, outputs: partial_outputs,
                                                                        complete: false, comparison: nil))
      assert PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(partial)
      refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(partial.merge(output_sha256: hashes))

      native[:loaded_module_sha256] = "0" * 64
      save.call("rails.json", JSON.generate(decisions: rows, native: native, method_events: events,
                                                rejections: [422] * 7,
                                                database: { changes: 0, statements: [] }))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
      native[:loaded_module_sha256] = hashes.fetch("ruby-rails/#{library}")
      native[:calls][375 * 4 + 2][2] = 1
      save.call("rails.json", JSON.generate(decisions: rows, native: native, method_events: events,
                                                rejections: [422] * 7,
                                                database: { changes: 0, statements: [] }))
      refute PaymentBoundaryEvidence.ruby_rails_comparison(dir, hashes)
    end
  end

  def test_contracts_require_both_observers_and_the_entire_ordered_domain
    rows, calls = payment_fixture
    compare = -> { PaymentBoundaryEvidence.contracts("ruby", rows, calls, calls.map(&:dup)) }
    result = compare.call
    assert_equal ["W95.2.ruby", "W95.7", "W191.1", 3004, 4],
                 result.fetch_values(:consumer, :payment_contract, :native_contract, :shared_fee_matches, :range_errors)
    assert_equal [0, 1, 2, 3], result.fetch(:at_751).map { |row| row.fetch(:role) }
    assert_nil PaymentBoundaryEvidence.contracts("ruby", rows, calls, calls.drop(1))
    # A consumer and its saved oracle can share the same wrong decision.
    { [1, 251] => { 2 => 0, 3 => 1, 5 => 281 }, [2, 750] => { 3 => 0, 5 => 0 },
      [0, 1] => { 2 => 1 }, [1, 0] => { 2 => 1 }, [1, 250] => { 3 => 0 } }.each do |key, changes|
      row = rows.fetch(key.first * 752 + key.last)
      changes.each do |column, value|
        original = row.fetch(column)
        row[column] = value
        assert_nil compare.call, "#{key.inspect} column #{column}"
        row[column] = original
      end
    end
    calls[751] = [751, 0, 78]
    assert_nil compare.call
    calls[751] = [751, 1, 0xA5A5A5A5]
    rows[375][4] += 1
    calls[375][2] += 1
    assert_nil compare.call
    rows[375][4] -= 1
    calls[375][2] -= 1
    rows.delete_at(751)
    calls.delete_at(751)
    assert_nil compare.call
  end

  def test_dirty_ruby_rails_record_cannot_claim_observed
    input_path = "#{PaymentBoundaryEvidence::FIXTURE}/native/fee.c"
    inputs = { input_path => Digest::SHA256.hexdigest("native source") }
    outputs = { "ruby-rails/native.json" => Digest::SHA256.hexdigest("native observations"),
                "ruby-rails/negative.json" => Digest::SHA256.hexdigest("negative observations") }
    comparison = { negatives: { bypass: true, symbol_data_only: true, wrong_library: true, wrong_symbol: true } }
    record = lambda do |dirty_at_start, clean_at_end|
      { criteria: %w[95.G101 95.G102], comparison: comparison, input_sha256: inputs,
        output_sha256: outputs, dirty_at_start: dirty_at_start, clean_at_end: clean_at_end,
        result: "observed", close_allowed: false }
        .merge(PaymentBoundaryEvidence.ruby_rails_g102_details(inputs: inputs, outputs: outputs,
                                                                complete: true, comparison: comparison))
    end

    assert PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(record.call(false, true))
    refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(record.call(true, false))
    refute PaymentBoundaryEvidence.valid_ruby_rails_g102_record?(record.call(false, false))
  end

  def test_workspace_rejects_removed_changed_and_unrelated_files
    outputs = { "rust/rows.json" => "a" * 64, "rust/run.log" => "b" * 64 }
    digest = Digest::SHA256.hexdigest(JSON.generate([["rows.json", "a" * 64], ["run.log", "b" * 64]]))
    log = "workspace rust #{digest}\n"
    assert PaymentBoundaryEvidence.workspace_matches?(log, outputs, "rust")
    refute PaymentBoundaryEvidence.workspace_matches?(log, outputs.except("rust/run.log"), "rust")
    refute PaymentBoundaryEvidence.workspace_matches?(log, outputs.merge("rust/run.log" => "c" * 64), "rust")
    refute PaymentBoundaryEvidence.workspace_matches?(log, outputs, "python")
    refute PaymentBoundaryEvidence.workspace_matches?(log * 2, outputs, "rust")
  end

  def test_failed_compile_retains_diagnostics_without_native_observations
    Dir.mktmpdir do |dir|
      env = { "ML50_BOUNDARY_EVIDENCE" => dir, "CC" => RbConfig.ruby }
      stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, File.join(PaymentBoundaryEvidence::ROOT, PaymentBoundaryEvidence::TEST),
                                              "-n", "/native_mutations/", "--seed", "95")
      refute status.success?
      mutant = File.join(dir, "mutant-375")
      assert File.file?(File.join(mutant, "compile.json")), "child did not record failed build: #{stdout}\n#{stderr}"
      build = JSON.parse(File.binread(File.join(mutant, "compile.json")))
      refute_equal 0, build.fetch("exit")
      assert File.size?(File.join(mutant, "compile.stderr"))
      refute File.exist?(File.join(mutant, "native.json"))
    end
  end

  def test_bad_task_existing_directory_and_checkout_are_rejected
    Dir.mktmpdir do |dir|
      missing = File.join(dir, "unused")
      inside = File.join(PaymentBoundaryEvidence::ROOT, File.basename(dir))
      [["other", missing], ["ruby", dir], ["ruby", inside]].each do |language, path|
        _, _, status = Open3.capture3(RbConfig.ruby, TOOL, language, path)
        assert_equal 2, status.exitstatus
      end
      refute File.exist?(inside)
      assert_empty Dir.children(dir)
    end
  end

  def test_missing_python_keeps_failure_log_without_claiming_a_comparison
    Dir.mktmpdir do |dir|
      path = File.join(dir, "failed")
      env = { "ML50_DOGFOOD_PYTHON" => File.join(dir, "missing") }
      _, _, status = Open3.capture3(env, RbConfig.ruby, TOOL, "python", path)
      assert_equal 1, status.exitstatus
      record = JSON.parse(File.binread(File.join(path, "evidence.json")))
      assert_equal ["incomplete", false, "W95.7"], record.fetch_values("result", "close_allowed", "next_task")
      refute_equal 0, record.fetch("exit")
      assert_equal Digest::SHA256.file(File.join(path, "test.log")).hexdigest, record.dig("output_sha256", "test.log")
      refute record.fetch("output_sha256").key?("python/native.json")
    end
  end
end
