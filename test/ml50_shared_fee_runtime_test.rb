# frozen_string_literal: true

require "digest"
require "fiddle"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class ML50SharedFeeRuntimeTest < Minitest::Test
  ROOT = File.expand_path("fixtures/ml50/dogfood", __dir__)
  SERVICE = File.expand_path("fixtures/extraction_candidates/neutral_rails_app/app/services/fee_service.rb", __dir__)
  PYTHON = ENV.fetch("PYTHON_BIN", "python3")
  SENTINEL = 0xA5A5A5A5
  AMOUNTS = (0..751).to_a + [0xFFFFFFFF]

  def test_one_binary_two_runtimes_and_independent_oracle
    source = File.join(ROOT, "native/fee.c")
    with_library(source) do |path, flags|
      build = c_fee_build(source, path, flags)
      report = compare_runtime(path)
      assert_equal build.fetch(:shared_library_sha256), report.fetch(:library_sha256)
      assert_equal build.fetch(:linked_dependencies).uniq, build.fetch(:loaded_dependencies).keys
      if (output = ENV["ML50_C_FEE_REPORT"])
        File.open(output, "wbx") { |file| file.write(JSON.generate(report.merge(build: build))) }
      end
    end
  end

  def test_kotlin_jvm_loads_the_same_fee_binaries
    require_relative "../lib/ml50/kotlin_runtime"
    Dir.mktmpdir do |dir|
      src = File.join(ROOT, "native/CallFee.kt")
      compiler, runner = ML50::KotlinRuntime.commands("java", src, File.join(dir, "classes"))
      _, err, status = Open3.capture3(*compiler)
      assert status.success?, err
      runner.insert(1, "--enable-preview", "--enable-native-access=ALL-UNNAMED")
      run = lambda do |path, record = nil|
        out, errors, result = Open3.capture3(*runner, path, stdin_data: AMOUNTS.join("\n") + "\n")
        assert result.success?, errors
        data = out.lines
        observed_sha = data.shift&.strip
        assert_equal Digest::SHA256.file(path).hexdigest, observed_sha
        record[:kotlin_library_sha256] = observed_sha if record
        data.map { |line| JSON.parse(line) }
      end
      extension = Gem.win_platform? ? ".dll" : ".so"
      c = File.join(dir, "original_c" + extension)
      compile(File.join(ROOT, "native/fee.c"), c)
      rust_source = File.read(File.join(ROOT, "native/fee.rs"))
      rust = compile_rust(dir, "original_rust", rust_source)
      observations = {}
      { c: c, rust: rust }.each do |language, path|
        report = compare_runtime(path)
        report[:kotlin] = run.call(path, report)
        assert_equal report[:ruby], report[:kotlin]
        observations[language] = report
      end
      changed = File.join(dir, "changed.c")
      File.write(changed, File.read(File.join(ROOT, "native/fee.c")).sub("< 375U", "<= 375U"))
      mutant = File.join(dir, "mutant" + extension)
      compile(changed, mutant)
      expected = observations[:c][:kotlin].map(&:dup)
      assert_equal [375, 0, 40], expected[375]
      expected[375] = [375, 0, 42]
      actual = run.call(mutant)
      assert_equal expected, actual
      observations[:mutant] = { library_sha256: Digest::SHA256.file(mutant).hexdigest, kotlin: actual }
      renamed = File.join(dir, "renamed" + extension)
      File.write(changed, File.read(File.join(ROOT, "native/fee.c")).gsub("ml50_fee_v1", "ml50_fee_v2"))
      compile(changed, renamed)
      failures = {}
      [[renamed, "375", "NoSuchElementException"], [c, "-1", "NumberFormatException"],
       [rust, "4294967296", "NumberFormatException"]].each do |path, input, error|
        out, err, result = Open3.capture3(*runner, path, stdin_data: "0\n#{input}\n")
        refute result.success?
        assert_empty out
        assert_includes err, error
        failures[input] = { library_sha256: Digest::SHA256.file(path).hexdigest,
                            exit: result.exitstatus, error: error }
      end
      changed_rust = rust_source.sub("< 375", "<= 375")
      refute_equal rust_source, changed_rust
      rust_mutant = compile_rust(dir, "changed_rust", changed_rust)
      drift = compare_rust_drift(rust_mutant, observations.fetch(:rust))
      drift[:source_sha256] = Digest::SHA256.hexdigest(changed_rust)
      drift[:kotlin] = run.call(rust_mutant)
      assert_equal drift[:ruby], drift[:kotlin]
      observations[:rust_mutant] = drift

      # Keep the Rust identifier used by the compile-time ABI check intact.
      renamed_source = rust_source.sub('#[no_mangle]', '#[export_name = "ml50_fee_v2"]')
      refute_equal rust_source, renamed_source
      renamed_rust = compile_rust(dir, "renamed_rust", renamed_source)
      handle = Fiddle::Handle.new(renamed_rust)
      begin
        assert_operator handle["ml50_fee_v2"], :>, 0
      ensure
        handle.close
      end
      failures[:rust_export] = check_missing_export(renamed_rust, runner).merge(
        source_sha256: Digest::SHA256.hexdigest(renamed_source)
      )
      observations[:failures] = failures
      output = ENV.fetch("ML50_KOTLIN_FEE_REPORT") { File.join(dir, "fee-contracts.json") }
      File.open(output, "wbx") { |file| file.write(JSON.generate(observations)) }
      cli = ENV.fetch("ML50_FEE_CLI", File.expand_path("../bin/rubylemma", __dir__))
      out, err, code = Open3.capture3(RbConfig.ruby, cli, "fee-contracts", output)
      assert_equal 1, code.exitstatus, err
      summary = JSON.parse(out)
      assert_equal false, summary.fetch("normative_approved")
      %w[c rust].each do |name|
        backend = summary.fetch("backends").fetch(name)
        assert_equal backend.fetch("library_sha256"), backend.fetch("kotlin_library_sha256")
        %w[ruby python rails].each do |caller|
          policy = backend.fetch("policy").fetch(caller)
          assert_equal 3008, policy.fetch("count")
          assert_empty policy.fetch("differences")
          assert_equal (0..3).map { |role| [role, 751, 0, 0, 78, 0] }, policy.fetch("at_751")
        end
        %w[ruby python kotlin_jvm rails].each do |caller|
          abi = backend.fetch("abi").fetch(caller)
          assert_empty abi.fetch("differences")
          assert_equal (caller == "rails" ? 3008 : 754), abi.fetch("count")
          assert_equal [751, 1, SENTINEL], abi.fetch("at_751").first.last(3)
        end
      end

      require_relative "../lib/rails_formal/fee_contract_review"
      review = RailsFormal::FeeContractReview
      data = JSON.parse(File.binread(output))
      assert_raises(ArgumentError) { review.run(data.merge("rust" => data.fetch("c"))) }
      rust = data.fetch("rust")
      rust.delete("ruby_policy")
      rust.fetch("kotlin")[751] = [751, 0, 78]
      drift = review.run(data).fetch(:backends)
      assert_equal "not_recorded", drift.dig("rust", :policy, :ruby, :status)
      assert_empty drift.dig("c", :abi, :kotlin_jvm, :differences)
      assert_equal [{ expected: [751, 1, SENTINEL], observed: [751, 0, 78] }],
                   drift.dig("rust", :abi, :kotlin_jvm, :differences)
      rust.fetch("kotlin").pop
      assert_raises(ArgumentError) { review.run(data) }
    end
  end

  def test_c_fee_rejects_abi_drift_before_loading
    source = File.binread(File.join(ROOT, "native/fee.c"))
    compiler = ENV.fetch("CC", "gcc")
    variants = {
      "result_sign" => source.sub("int32_t ml50_fee_v1", "uint32_t ml50_fee_v1"),
      "input_width" => source.sub("uint32_t amount", "uint64_t amount"),
      "input_sign" => source.sub("uint32_t amount", "int32_t amount"),
      "output_width" => source.sub("uint32_t *fee_out", "uint64_t *fee_out")
    }
    target, err, status = Open3.capture3(compiler, "-dumpmachine")
    assert status.success?, err
    if target.start_with?("x86_64-")
      alternate = target.match?(/mingw|windows/) ? "sysv_abi" : "ms_abi"
      variants["calling_convention"] = source.sub("int32_t ml50_fee_v1", "int32_t __attribute__((#{alternate})) ml50_fee_v1")
    end
    Dir.mktmpdir do |dir|
      variants.each do |name, changed|
        refute_equal source, changed
        file = File.join(dir, "#{name}.c")
        File.binwrite(file, changed)
        _, diagnostics, result = Open3.capture3(compiler, "-std=c11", "-fsyntax-only", file)
        refute result.success?, name
        assert_includes diagnostics, "fee ABI mismatch", name
      end
    end
  end

  def test_rust_fee_rejects_abi_drift_before_loading
    source = File.binread(File.join(ROOT, "native/fee.rs"))
    variants = {
      "calling_convention" => source.sub('extern "C" fn ml50_fee_v1', 'extern "Rust" fn ml50_fee_v1'),
      "result_sign" => source.sub("-> i32 {", "-> u32 {"),
      "input_width" => source.sub("amount: u32", "amount: u64").sub("amount / 10", "(amount as u32) / 10"),
      "pointer" => source.sub("output: *mut u32", "output: *const u32").sub("output.write", "output.cast_mut().write")
    }
    Dir.mktmpdir do |dir|
      variants.each do |name, changed|
        refute_equal source, changed
        file = File.join(dir, "#{name}.rs")
        File.binwrite(file, changed)
        _, err, result = Open3.capture3(ENV.fetch("RUSTC", "rustc"), "--edition=2021", "--crate-type=cdylib",
                                        "--emit=metadata", "--out-dir", dir, file)
        refute result.success?, name
        assert_includes err, "E0308", name
        assert_includes err, "ml50_fee_v1", name
      end
    end
  end

  def test_rust_cdylib_and_changed_threshold
    source = File.join(ROOT, "native/fee.rs")
    Dir.mktmpdir do |dir|
      original = File.read(source)
      report = rust_fee_run(dir, "original", original) { |path| compare_runtime(path) }
      mutant = original.sub("< 375", "<= 375")
      refute_equal original, mutant
      drift = rust_fee_run(dir, "changed", mutant) { |path| compare_rust_drift(path, report) }
      refute_equal report[:source_sha256], drift[:source_sha256]
      assert_equal report[:build][:target], drift[:build][:target]
      assert_equal report[:build][:compiler], drift[:build][:compiler]
      assert_equal report[:build][:rust_archives_sha256], drift[:build][:rust_archives_sha256]
      assert_equal report[:build][:loaded_dependencies], drift[:build][:loaded_dependencies]
      report[:changed] = drift
      if (output = ENV["ML50_RUST_FEE_REPORT"])
        File.open(output, "wbx") { |file| file.write(JSON.generate(report)) }
      end
    end
  end

  %w[c rs].each do |extension|
    define_method("test_#{extension}_null_output_precedes_range_error") do
      Dir.mktmpdir do |dir|
        source = File.binread(File.join(ROOT, "native/fee.#{extension}"))
        # Both branches return before touching the pointer, including in the mutant.
        if extension == "c"
          wrong = source.sub("return 2;", "return amount > 750U ? 1 : 2;")
          src = File.join(dir, "wrong.c")
          File.binwrite(src, wrong)
          path = File.join(dir, Gem.win_platform? ? "wrong.dll" : "wrong.so")
          compile(src, path)
        else
          wrong = source.sub("return 2;", "return if amount > 750 { 1 } else { 2 };")
          path = compile_rust(dir, "wrong_priority", wrong)
        end
        refute_equal source, wrong
        failure = assert_raises(Minitest::Assertion) { ruby_calls(path) }
        assert_includes failure.message, "NULL output at 751"
      end
    end
  end

  def test_lean_abi_model_and_native_binaries
    root = File.expand_path("..", __dir__)
    model = "formal/ML50/DogfoodPolicy.lean"
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", model, "--abi", chdir: root)
    assert status.success?, out + err
    refute_includes out, "sorryAx"
    %w[null_output range_preserves shared_fee incompatible_751 fallback_correct word_refines].each do |name|
      assert_includes out, "'ML50.DogfoodPolicy.#{name}'"
    end
    expected = out.lines.grep(/^\[/).map { |line| JSON.parse(line) }
    assert_equal AMOUNTS + [nil], expected.map(&:first)
    assert_equal [[374, 0, 42], [375, 0, 40]], expected[374, 2]
    assert_equal [[751, 1, SENTINEL], [0xFFFFFFFF, 1, SENTINEL], [nil, 2, nil]], expected.last(3)

    with_library(File.join(ROOT, "native/fee.c")) { |path| assert_equal expected, ruby_calls(path) }
    Dir.mktmpdir do |dir|
      rust = File.read(File.join(ROOT, "native/fee.rs"))
      assert_equal expected, ruby_calls(compile_rust(dir, "rust_abi", rust))
      mutant = ruby_calls(compile_rust(dir, "wrong_abi", rust.sub("< 375", "<= 375")))
      assert_equal [[375, 0, 42]], mutant - expected
      assert_equal [[375, 0, 40]], expected - mutant
    end
    source = File.read(File.join(root, model), encoding: "UTF-8")
    wrong = source.sub("amount \u2264 374", "amount \u2264 375")
    refute_equal source, wrong
    errors, diagnostics, result = Open3.capture3("lake", "env", "lean", "--stdin",
                                                  stdin_data: wrong, chdir: root)
    refute result.success?
    assert_match(/error:.*(?:omega|unsolved goals|failed)/i, errors + diagnostics)
  end

  def test_751_is_a_contract_difference_for_every_role
    inputs = (0..3).map { |role| [role, 751] }
    expected = inputs.map { |role, amount| [role, amount, 0, 0, 78, 0] }
    assert_equal expected, rows(PYTHON, "ruby/oracle.py", inputs)
    assert_equal expected, rows(RbConfig.ruby, "ruby/run_policy.rb", inputs)
    with_library(File.join(ROOT, "native/fee.c")) do |path|
      assert_equal [751, 1, SENTINEL], ruby_calls(path).fetch(751)
      assert_equal [751, 1, SENTINEL], rows(PYTHON, "native/call_fee.py", [751], path).fetch("calls").first
      rails = rows(RbConfig.ruby, "rails_payment.rb", inputs, SERVICE, path)
      assert_equal expected, rails.fetch("decisions")
      assert_equal inputs.map { |role, amount| [role, amount, 1, SENTINEL] }, rails.dig("native", "calls")
      assert_equal 0, rails.dig("database", "changes")
      assert_empty rails.dig("database", "statements")
    end
  end

  def test_rails_observes_native_drift_without_changing_the_ruby_quote
    Dir.mktmpdir do |dir|
      source = File.join(dir, "fee.c")
      File.write(source, File.read(File.join(ROOT, "native/fee.c")).sub("< 375U", "<= 375U"))
      with_library(source) do |path|
        rails = rows(RbConfig.ruby, "rails_payment.rb", [[2, 375]], SERVICE, path)
        assert_equal [[2, 375, 1, 1, 40, 415]], rails.fetch("decisions")
        assert_equal [[2, 375, 0, 42]], rails.dig("native", "calls")
        assert_equal Digest::SHA256.file(path).hexdigest, rails.dig("native", "library_sha256")
      end
    end
  end

  def test_python_rejects_values_before_ctypes_can_wrap_them
    with_library(File.join(ROOT, "native/fee.c")) do |path|
      [-1, 0x100000000, true, 1.5].each do |invalid|
        out, err, status = Open3.capture3(PYTHON, File.join(ROOT, "native/call_fee.py"), path,
                                         stdin_data: JSON.generate([0, invalid]))
        refute status.success?
        assert_empty out
        assert_includes err, "expected uint32 amounts"
      end
    end
  end

  def test_both_consumers_reject_a_renamed_export
    Dir.mktmpdir do |dir|
      source = File.join(dir, "fee.c")
      File.write(source, File.read(File.join(ROOT, "native/fee.c")).gsub("ml50_fee_v1", "ml50_fee_v2"))
      with_library(source) do |path|
        assert_raises(Fiddle::DLError) { ruby_calls(path) }
        out, err, status = Open3.capture3(PYTHON, File.join(ROOT, "native/call_fee.py"), path,
                                         stdin_data: JSON.generate(AMOUNTS))
        refute status.success?
        assert_empty out
        assert_includes err, "ml50_fee_v1"
      end
    end
  end

  def test_native_quote_never_falls_back_on_abi_errors
    original = File.read(File.join(ROOT, "native/fee.c"))
    [
      ["return 0;", "return 1;", 375, "invalid native fee response"],
      ["*fee_out = amount / 10U + (amount < 375U ? 5U : 3U);", "(void)fee_out;", 375, "invalid native fee response"],
      ["return 1;", "*fee_out = 0; return 1;", 751, "invalid native range response"],
      ["return 1;", "return 0;", 751, "invalid native range response"]
    ].each do |before, after, amount, reason|
      Dir.mktmpdir do |dir|
        source = File.join(dir, "bad.c")
        assert_equal 1, original.scan(before).size
        File.write(source, original.sub(before, after))
        with_library(source) do |path|
          out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "rails_payment.rb"), "--native-quote",
                                           SERVICE, path, stdin_data: JSON.generate([[2, amount]]))
          refute status.success?
          assert_empty out
          assert_includes err, reason
        end
      end
    end
  end

  def test_same_front_with_replaced_rust_backend
    inputs = (0..3).to_a.product((0..751).to_a)
    oracle = rows(PYTHON, "ruby/oracle.py", inputs)
    assert_equal inputs, oracle.map { |row| row.take(2) }
    source = File.binread(File.join(ROOT, "native/fee.rs"))
    assert_equal 1, source.scan("fn ml50_fee_v1").size
    source = source.gsub(/\bml50_fee_v1\b/, "ml50_backend")
    assert_equal 1, source.scan("amount < 375").size
    forward = File.join(ROOT, "native/fee_forward.c")
    Dir.mktmpdir do |dir|
      front = File.join(dir, Gem.win_platform? ? "fee.dll" : "fee.so")
      flags = command = nil
      runs = [source, source.sub("amount < 375", "amount <= 375")].map.with_index do |code, index|
        build = {}
        stage = File.join(dir, "build#{index}")
        Dir.mkdir(stage)
        compiled = compile_rust(stage, "libml50_backend", code, build: build, symbol: "ml50_backend")
        backend = File.join(dir, File.basename(compiled))
        FileUtils.cp(compiled, backend)
        assert_equal build.fetch(:shared_library_sha256), Digest::SHA256.file(backend).hexdigest
        if index.zero?
          link = ["-L#{dir}", "-lml50_backend"]
          link << '-Wl,-rpath,$ORIGIN' unless Gem.win_platform?
          flags = compile(forward, front, *link) { |argv| command = argv }
        end
        begin
          handle = Fiddle.dlopen(backend)
          assert_operator handle[build.fetch(:exported_symbol)], :>, 0
          build[:loaded_dependencies] = loaded_fee_dependencies(build.fetch(:linked_dependencies))
          wrapper = c_fee_build(forward, front, flags).merge(command: command)
          assert_equal build.fetch(:shared_library_sha256),
                       wrapper.fetch(:loaded_dependencies).fetch(File.basename(backend)).fetch(:sha256)
          assert_includes wrapper.fetch(:linked_dependencies), File.basename(backend)
          sha = wrapper.fetch(:shared_library_sha256)
          ruby, python = observe_pair(front, backend, sha)
          assert_equal ruby, python
          assert_equal AMOUNTS + [nil], ruby.map(&:first)
          assert_equal [[751, 1, SENTINEL], [0xFFFFFFFF, 1, SENTINEL], [nil, 2, nil]], ruby.last(3)
          rails = native_quote(front, backend, inputs)
          expected = oracle.map do |row|
            role, amount, allowed, approved = row
            next row unless index == 1 && amount == 375

            [role, amount, allowed, approved, 42, approved == 1 ? 417 : 0]
          end
          assert_equal expected, rails.fetch("decisions")
          assert_equal [2, 751, 0, 0, 78, 0], rails.fetch("decisions").fetch(2 * 752 + 751)
          assert_equal expected.take(751).map { |row| [row[1], 0, row[4]] }, ruby.take(751)
          { front: wrapper, backend: build, ruby: ruby, python: python, rails: rails }
        ensure
          handle&.close
        end
      end
      assert_equal 1, runs.map { |run| run.dig(:front, :shared_library_sha256) }.uniq.size
      assert_equal 2, runs.map { |run| run.dig(:backend, :shared_library_sha256) }.uniq.size
      before, after = runs.map { |run| run[:rails].fetch("decisions") }
      differences = before.zip(after).reject { |a, b| a == b }
      assert_equal (0..3).map { |role| [role, 375] }, differences.map { |a, _| a.take(2) }
      assert_equal [[2, 375, 1, 1, 40, 415], [2, 375, 1, 1, 42, 417]], differences.fetch(2)
      return unless (output = ENV["ML50_RUST_DEPENDENCY_REPORT"])

      report = { task: "W95.3", runs: runs, oracle: oracle, differences: differences,
                 oracle_sha256: Digest::SHA256.file(File.join(ROOT, "ruby/oracle.py")).hexdigest }
      File.open(output, "wbx") { |file| file.write(JSON.generate(report)) }
    end
  end

  def test_same_front_library_changed_dependency
    oracle = rows(PYTHON, "ruby/oracle.py", (0..750).map { |amount| [2, amount] })
    expected = oracle.map { |_, amount, _, _, fee, _| [amount, 0, fee] }
    assert_equal (0..750).to_a, expected.map(&:first)
    Dir.mktmpdir do |dir|
      extension = Gem.win_platform? ? "dll" : "so"
      backend = File.join(dir, "libml50_backend.#{extension}")
      front = File.join(dir, "fee.#{extension}")
      original = File.join(ROOT, "native/fee.c")
      backend_flags = compile(original, backend, "-Dml50_fee_v1=ml50_backend")
      link = ["-L#{dir}", "-lml50_backend"]
      link << '-Wl,-rpath,$ORIGIN' unless Gem.win_platform?
      compile(File.join(ROOT, "native/fee_forward.c"), front, *link)
      imports, err, status = Open3.capture3(ENV.fetch("OBJDUMP", "objdump"), "-p", front)
      assert status.success?, err
      assert_includes imports.scan(/(?:DLL Name:|NEEDED)\s*(\S+)/).flatten, File.basename(backend)
      front_sha = Digest::SHA256.file(front).hexdigest
      backend_sha = Digest::SHA256.file(backend).hexdigest
      inputs = (0..3).to_a.product((0..751).to_a)
      policy = rows(PYTHON, "ruby/oracle.py", inputs)
      assert_equal inputs, policy.map { |row| row.take(2) }
      require_relative "../lib/rails_formal/rule_review"
      static = RailsFormal::RuleReview.run(File.expand_path("../..", File.dirname(SERVICE)))
      candidates = static.dig("extraction", "extracted_rules").select do |rule|
        rule["path"] == "app/services/fee_service.rb" && rule["symbol"] == "fee"
      end
      assert_equal 1, candidates.size
      rule = candidates.first
      require_relative "../lib/rails_formal/quote_recheck"
      original_quote, baseline_seconds = RailsFormal::QuoteRecheck.measured { native_quote(front, backend, inputs) }
      assert_equal policy, original_quote.fetch("decisions")
      if ENV.key?("ML50_ALTERNATE_RUBY")
        upgrade, upgrade_seconds = RailsFormal::QuoteRecheck.measured { alternate_replay(front, backend, inputs) }
        rollback_run, rollback_seconds = RailsFormal::QuoteRecheck.measured { native_quote(front, backend, inputs) }
        if ENV.key?("ML50_RUBY_REVISIONS")
          revisions = [original_quote, upgrade].map { |run| run.fetch("runtime").fetch("revision") }
          assert_equal ENV.fetch("ML50_RUBY_REVISIONS").split(","), revisions
        end
        refute_equal original_quote.dig("runtime", "revision"), upgrade.dig("runtime", "revision")
        assert_equal original_quote, rollback_run
        %w[decisions native method_events rejections].each do |field|
          assert_equal original_quote.fetch(field), upgrade.fetch(field), field
        end
        %w[before visible durable statements changes].each do |field|
          assert_equal original_quote.fetch("database").fetch(field), upgrade.fetch("database").fetch(field)
        end
      end
      # Move approval after the fee call in a separate controller process.
      script = File.read(File.join(ROOT, "rails_payment.rb")).gsub(/^require_relative "([^"]+)"/) do
        "require #{File.expand_path(Regexp.last_match(1), ROOT).dump}"
      end
      approval = script.lines.find { |line| line.include?("approved = RubyDogfood") }
      script = script.sub(approval, "").sub("    net = ", approval + "    net = ")
      reordered_path = File.join(dir, "reordered.rb")
      File.write(reordered_path, script)
      stdout, stderr, result = Open3.capture3(RbConfig.ruby, reordered_path, "--native-quote",
                                               SERVICE, front, backend, stdin_data: JSON.generate(inputs))
      assert result.success?, stderr
      reordered = JSON.parse(stdout)
      assert_equal policy, reordered.fetch("decisions")
      assert_equal original_quote.fetch("native"), reordered.fetch("native")
      before = observe_pair(front, backend, front_sha)
      baseline, original_rails = rails_dependency(front, backend, front_sha, oracle)
      assert_equal expected, baseline
      before.each { |calls| assert_equal expected, calls.take(751) }

      changed = File.join(dir, "changed.c")
      File.write(changed, File.read(original).sub("< 375U", "<= 375U"))
      compile(changed, backend, "-Dml50_fee_v1=ml50_backend")
      refute_equal backend_sha, Digest::SHA256.file(backend).hexdigest
      assert_equal front_sha, Digest::SHA256.file(front).hexdigest
      changed_quote = native_quote(front, backend, inputs)
      [original_quote, changed_quote].each do |quote|
        source = quote.dig("sources", "fee")
        assert_equal rule.dig("source", "sha256"), source.fetch("sha256")
        assert_equal rule.fetch("source").fetch_values("line", "end_line"), source.fetch("lines")
      end
      expected_quotes = policy.map do |role, amount, allowed, approved, fee, net|
        if amount == 375
          [role, amount, allowed, approved, 42, approved == 1 ? 417 : 0]
        else
          [role, amount, allowed, approved, fee, net]
        end
      end
      assert_equal expected_quotes, changed_quote.fetch("decisions")
      differences = policy.zip(changed_quote.fetch("decisions")).filter_map do |expected_row, observed|
        { expected: expected_row, observed: observed } unless expected_row == observed
      end
      assert_equal (0..3).map { |role| [role, 375] }, differences.map { |row| row[:expected].take(2) }
      assert_equal [2, 375, 1, 1, 40, 415], original_quote.fetch("decisions").fetch(2 * 752 + 375)
      assert_equal [2, 375, 1, 1, 42, 417], changed_quote.fetch("decisions").fetch(2 * 752 + 375)
      after = observe_pair(front, backend, front_sha)
      changed_calls, changed_rails = rails_dependency(front, backend, front_sha, oracle)
      assert_equal [[[375, 0, 42], [375, 0, 40]]], changed_calls.zip(baseline).reject { |a, b| a == b }
      after.each_with_index do |calls, index|
        abi_differences = calls.zip(before[index]).reject { |actual, prior| actual == prior }
        assert_equal [[[375, 0, 42], [375, 0, 40]]], abi_differences
      end

      changed_sha = Digest::SHA256.file(backend).hexdigest
      File.rename(backend, "#{backend}.absent")
      assert_equal front_sha, Digest::SHA256.file(front).hexdigest
      load_error = assert_raises(Fiddle::DLError) { ruby_calls(front) }
      out, err, status = Open3.capture3(PYTHON, File.join(ROOT, "native/call_fee.py"), front,
                                       stdin_data: JSON.generate([375]))
      refute status.success?
      assert_empty out
      assert_match(/OSError|FileNotFoundError/, err)
      python_exit = status.exitstatus
      out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "rails_payment.rb"), SERVICE, front,
                                       stdin_data: JSON.generate([[2, 375]]))
      refute status.success?
      assert_empty out
      assert_includes err, "Fiddle::DLError"
      out, err, missing_quote = Open3.capture3(RbConfig.ruby, File.join(ROOT, "rails_payment.rb"), "--native-quote",
                                                SERVICE, front, backend, stdin_data: "[[2,375]]")
      refute missing_quote.success?
      assert_empty out
      assert_match(/ENOENT|DLError/, err)
      output = ENV.fetch("ML50_DEPENDENCY_REPORT") { File.join(dir, "dependency-report.json") }

      report = {
        issue: 95, task: "W95.3", ruby: RUBY_DESCRIPTION, native_contract: "#191 W191.1",
        quote_contract: "#95 W95.7", oracle: oracle,
        source_sha256: Digest::SHA256.file(original).hexdigest,
        changed_source_sha256: Digest::SHA256.file(changed).hexdigest,
        oracle_sha256: Digest::SHA256.file(File.join(ROOT, "ruby/oracle.py")).hexdigest,
        forwarder_sha256: front_sha, imported_dependency: File.basename(backend),
        native_quote: { task: "W198.2", backend_flags: backend_flags, before: original_quote, after: changed_quote,
                        missing_exit: missing_quote.exitstatus, normative_approved: false,
                        differences: differences, static_rule: rule,
                        wrapper_sha256: Digest::SHA256.file(File.join(ROOT, "rails_payment.rb")).hexdigest,
                        forwarder_source_sha256: Digest::SHA256.file(File.join(ROOT, "native/fee_forward.c")).hexdigest,
                        symbol: "ml50_fee_v1", recheck_required: backend_sha != changed_sha,
                        unresolved: ["native refinement proof", "transitive system libraries", "provider attestation"] },
        before: { dependency_sha256: backend_sha, ruby: before.first, python: before.last, rails: original_rails },
        after: { dependency_sha256: changed_sha, ruby: after.first, python: after.last, rails: changed_rails },
        missing: { ruby_error: load_error.class.name, python_exit: python_exit, rails_exit: status.exitstatus }
      }
      if upgrade
        require_relative "../lib/rails_formal/quote_impact"
        runs = [original_quote, upgrade, rollback_run].map do |run|
          record = JSON.parse(JSON.generate(report))
          record["ruby"] = run.fetch("runtime").fetch("description")
          record.fetch("native_quote")["before"] = run
          record
        end
        comparisons = runs.each_cons(2).map do |base, head|
          delta = RailsFormal::QuoteImpact.compare(base, head)
          assert_empty delta.fetch(:differences)
          assert_empty delta.dig(:head, :reference, :differences)
          assert_equal 0, delta.dig(:recheck, :runtime_evidence_reused)
          assert_equal true, delta.dig(:recheck, :counterexamples_equal)
          changed = delta.dig(:recheck, :runtime, :changed_dependencies)
          assert_includes changed.keys, "runtime_revision"
          assert_includes changed.keys, "executable_sha256"
          refute_includes changed.keys, "backend"
          delta.fetch(:recheck)
        end
        report[:runtime_replay] = { task: "W195.2", upgrade: upgrade, rollback: rollback_run,
                                    elapsed_seconds: [baseline_seconds, upgrade_seconds, rollback_seconds],
                                    comparisons: comparisons }
      end
      File.open(output, "wbx") { |file| file.write(JSON.generate(report)) }
      parsed = JSON.parse(File.binread(output))
      saved = parsed.fetch("native_quote").fetch("differences")
      assert_equal (0..3).map { |role| [role, 375] }, saved.map { |row| row.fetch("expected").take(2) }

      cli = File.expand_path("../bin/rubylemma", __dir__)
      if upgrade
        text, errors, status = Open3.capture3(RbConfig.ruby, cli, "quote-impact", "--runtime-replay", output)
        assert_equal 1, status.exitstatus, errors
        review = JSON.parse(text)
        assert_empty review.fetch("issues")
        assert_equal %w[upgrade rollback restoration], review.fetch("comparisons").keys
        assert_empty review.dig("comparisons", "restoration", "recheck", "runtime", "changed_dependencies")
        review.fetch("comparisons").each_value do |step|
          assert_empty step.fetch("differences")
          assert_equal 0, step.dig("recheck", "runtime_evidence_reused")
        end

        altered = JSON.parse(File.binread(output))
        restored = altered.fetch("runtime_replay").fetch("rollback")
        restored.fetch("runtime")["executable_sha256"] = Digest::SHA256.hexdigest("different executable")
        restored.fetch("rejections")[0] = 200
        restored.fetch("decisions")[375][4] += 2
        drift = RailsFormal::QuoteImpact.runtime_replay(altered)
        assert_includes drift[:issues], "runtime_not_restored"
        assert_includes drift[:issues], "rollback_rejections_mismatch"
        assert_equal [[0, 375]], drift.dig(:comparisons, :restoration, :differences).map { |row| row[:input] }
        assert_includes drift.dig(:comparisons, :restoration, :reasons), "head_reference_mismatch"
      end
      stdout, stderr, result = Open3.capture3(RbConfig.ruby, cli, "quote-impact", output)
      assert_equal 1, result.exitstatus, stderr
      impact = JSON.parse(stdout)
      assert_equal "full_recheck_required", impact.fetch("status")
      assert_equal false, impact.fetch("normative_approved")
      assert_equal (0..3).map { |role| [role, 375] }, impact.fetch("differences").map { |row| row.fetch("input") }
      recheck = impact.fetch("recheck")
      runtime = recheck.fetch("runtime")
      assert_empty runtime.fetch("missing_dependencies")
      assert_equal %w[backend backend_source], runtime.fetch("changed_dependencies").keys.sort
      assert_equal runtime.fetch("rerun").sort, runtime.dig("changed_dependencies", "backend").sort
      assert_empty runtime.fetch("retained_runtime_properties")
      assert_equal 3004, recheck.fetch("reused_rows")
      assert_equal 3008, recheck.fetch("full_rows")
      assert_equal 0, recheck.fetch("runtime_evidence_reused")
      assert_equal (0..3).map { |role| [role, 375] }, recheck.fetch("recomputed_inputs")
      assert_equal true, recheck.fetch("counterexamples_equal")
      assert_includes impact.fetch("reasons"), "backend_changed"
      refute_includes impact.fetch("reasons"), "backend_observation_unresolved"
      refute_includes impact.fetch("reasons"), "dispatch_unresolved"

      require_relative "../lib/rails_formal/quote_impact"
      assert_empty impact.dig("base", "observations", "abi_differences")
      assert_empty impact.dig("base", "observations", "method_differences")
      assert_equal 4, impact.dig("head", "observations", "abi_differences").size
      boundaries = impact.dig("base", "observations", "boundaries").select { |row| row["input"].first == 2 }
      assert_equal [[0, 42], [0, 40], [1, SENTINEL]], boundaries.map { |row| row["abi"] }
      assert_equal [42, 40, 78], boundaries.map { |row| row["rails_fee"] }
      assert_equal %w[allowed? approved? quote_fee observe fee net], boundaries.last["methods"]
      assert_empty impact.dig("base", "reference", "differences")
      mismatch = impact.dig("head", "reference", "differences")
      assert_equal saved.map { |row| row.fetch("expected") }, mismatch.map { |row| row["input"] + row["expected"] }

      alternate = JSON.parse(File.binread(output))
      alternate.fetch("native_quote")["before"] = reordered
      alternate.fetch("native_quote")["wrapper_sha256"] = Digest::SHA256.file(reordered_path).hexdigest
      reordered_delta = RailsFormal::QuoteImpact.compare(parsed, alternate)
      assert_empty reordered_delta[:differences]
      assert_includes reordered_delta[:reasons], "method_sequence_changed"
      assert_includes reordered_delta[:reasons], "head_method_order_mismatch"
      assert_equal 3008, reordered_delta.dig(:head, :observations, :method_differences).size

      common = JSON.parse(File.binread(output))
      common["before"] = common.fetch("after")
      native = common.fetch("native_quote")
      native["before"] = native.fetch("after")
      shared = RailsFormal::QuoteImpact.compare(common, common)
      assert_empty shared[:differences]
      assert_equal 3008, shared.dig(:recheck, :reused_rows)
      assert_equal true, shared.dig(:recheck, :counterexamples_equal)
      rollback = RailsFormal::QuoteImpact.compare(common, parsed)
      assert_empty rollback.dig(:head, :reference, :differences)
      assert_equal 4, rollback.dig(:recheck, :recomputed_inputs).size
      assert_equal "full_recheck_required", rollback[:status]
      assert_includes shared[:reasons], "base_reference_mismatch"
      assert_includes shared[:reasons], "head_reference_mismatch"
      assert_equal 4, shared.dig(:head, :reference, :differences).size

      head = JSON.parse(File.binread(output))
      db = head.dig("native_quote", "before", "database")
      db.fetch("durable").fetch("items").first[1] += 1
      db["statements"] = %w[write rollback]
      parsed.dig("native_quote", "before", "database")["statements"] = %w[rollback write]
      run = head.fetch("native_quote").fetch("before")
      run.fetch("native").fetch("calls")[751][2, 2] = [0, 78]
      run.fetch("method_events")[751][-2, 2] = %w[net fee]
      events = parsed.fetch("native_quote").fetch("before").delete("method_events")
      assert_equal 3008, events.size
      run.fetch("sources").delete("fee")
      run.fetch("native").delete("dependency_sha256")
      delta = RailsFormal::QuoteImpact.compare(parsed, head)
      assert_empty delta[:differences]
      %w[head_abi_mismatch abi_sequence_changed head_method_order_mismatch base_method_events_missing database_effect database_frames_changed sql_sequence_changed dispatch_unresolved backend_observation_unresolved native_proof_unverified].each do |reason|
        assert_includes delta[:reasons], reason
      end
      rows = run.fetch("decisions")
      rows[0] = rows[1]
      assert_raises(ArgumentError) { RailsFormal::QuoteImpact.compare(parsed, head) }
    end
  end

  private

  def c_fee_build(source, path, flags)
    compiler = ENV.fetch("CC", "gcc")
    version, target = %w[--version -dumpmachine].map do |option|
      text, err, status = Open3.capture3(compiler, option)
      assert status.success?, err
      refute_empty text.strip
      text.strip
    end
    inspect_command = [ENV.fetch("OBJDUMP", "objdump"), "-f", "-p", path]
    imports, err, status = Open3.capture3(*inspect_command)
    assert status.success?, err
    architecture = imports[/architecture:\s*([^,]+)/, 1]
    refute_nil architecture
    dependencies = imports.scan(/(?:DLL Name:|NEEDED)\s*(\S+)/).flatten.sort
    # A freestanding arithmetic function can link without any ELF imports.
    refute_empty dependencies if Gem.win_platform?
    handle = Fiddle.dlopen(path)
    assert_operator handle["ml50_fee_v1"], :>, 0
    {
      task: "W191.1", compiler: version, target: target, architecture: architecture,
      compile_flags: flags, command: [compiler, *flags, source, "-o", path],
      inspect_command: inspect_command, imports_sha256: Digest::SHA256.hexdigest(imports),
      dependency_scope: "direct_import_names_and_ruby_process_modules",
      linked_dependencies: dependencies, loaded_dependencies: loaded_fee_dependencies(dependencies),
      dependency_list_sha256: Digest::SHA256.hexdigest(JSON.generate(dependencies)),
      abi: "C11 (uint32_t, uint32_t*) -> int32_t", exported_symbol: "ml50_fee_v1",
      source_sha256: Digest::SHA256.file(source).hexdigest, shared_library_sha256: Digest::SHA256.file(path).hexdigest
    }
  ensure
    handle&.close
  end

  def rust_fee_run(dir, name, source)
    build = {}
    path = compile_rust(dir, name, source, build: build)
    handle = Fiddle.dlopen(path)
    assert_operator handle[build.fetch(:exported_symbol)], :>, 0
    build[:loaded_dependencies] = loaded_fee_dependencies(build.fetch(:linked_dependencies))
    report = yield path
    assert_equal build.fetch(:shared_library_sha256), report.fetch(:library_sha256)
    assert_equal Digest::SHA256.hexdigest(source), build.fetch(:source_sha256)
    report.merge(build: build, source_sha256: build.fetch(:source_sha256))
  ensure
    handle&.close
  end

  # Resolve direct imports while the tested cdylib is loaded in the Ruby process.
  # Windows API-set aliases can resolve to the same backing DLL.
  def loaded_fee_dependencies(names)
    if Gem.win_platform?
      kernel = Fiddle.dlopen("kernel32.dll")
      ptr = Fiddle::TYPE_VOIDP
      lookup = Fiddle::Function.new(kernel["GetModuleHandleW"], [ptr], ptr)
      filename = Fiddle::Function.new(kernel["GetModuleFileNameW"], [ptr, ptr, Fiddle::TYPE_LONG], Fiddle::TYPE_LONG)
    else
      assert File.readable?("/proc/self/maps"), "Native dependency reporting requires Windows or Linux with /proc/self/maps"
      mapped = File.readlines("/proc/self/maps").filter_map { |line| line[%r{(/.*)$}, 1] }.uniq
    end
    names.to_h do |name|
      if kernel
        mod = lookup.call((name + "\0").encode("UTF-16LE"))
        refute mod.null?, name
        buffer = "\0".b * 65_536
        size = filename.call(mod, buffer, 32_768)
        assert_includes 1...32_768, size
        path = buffer.byteslice(0, size * 2).force_encoding("UTF-16LE").encode("UTF-8")
      else
        matches = mapped.select { |candidate| File.basename(candidate) == name }
        assert_equal 1, matches.size, "missing or ambiguous loaded dependency #{name}"
        path = matches.first
      end
      [name, { path: path, sha256: Digest::SHA256.file(path).hexdigest }]
    end
  ensure
    kernel&.close
  end

  def compile_rust(dir, name, source, build: nil, symbol: "ml50_fee_v1")
    src = File.join(dir, "#{name}.rs")
    File.binwrite(src, source)
    path = File.join(dir, name + (Gem.win_platform? ? ".dll" : ".so"))
    rustc = ENV.fetch("RUSTC", "rustc")
    flags = %w[--edition=2021 --crate-type=cdylib -O]
    if build
      refute File.exist?(path), "expected a clean Rust output path"
      version, err, status = Open3.capture3(rustc, "-vV")
      assert status.success?, err
      target = version[/^host: (\S+)/, 1]
      refute_nil target
      flags += ["--target", target, "--print", "link-args"]
    end
    link, err, status = Open3.capture3(rustc, *flags, src, "-o", path)
    assert status.success?, err
    return path unless build

    assert File.size?(path), "rustc must link the requested cdylib"

    # Inspect the cdylib actually used by Fiddle, ctypes and the Rails request.
    inspect_command = [ENV.fetch("OBJDUMP", "objdump"), "-p", path]
    imports, diagnostic, inspected = Open3.capture3(*inspect_command)
    assert inspected.success?, diagnostic
    dependencies = imports.scan(/(?:DLL Name:|NEEDED)\s*(\S+)/).flatten.sort
    refute_empty dependencies
    archives = link.scan(/"(?:\\.|[^"\\])*\.rlib"/).map { |quoted| JSON.parse(quoted) }
    refute_empty archives
    assert_equal link.scan(/\.rlib\b/).length, archives.length
    hashes = archives.uniq.to_h { |archive| [archive, Digest::SHA256.file(archive).hexdigest] }
    build.merge!(
      task: "W191.1", dependency_scope: "direct_import_names_and_ruby_process_modules",
      compiler: version.strip, target: target, compile_flags: flags,
      command: [rustc, *flags, src, "-o", path], exit: status.exitstatus,
      link_args: link, link_args_sha256: Digest::SHA256.hexdigest(link), rust_archives_sha256: hashes,
      inspect_command: inspect_command, inspect_exit: inspected.exitstatus, imports_sha256: Digest::SHA256.hexdigest(imports),
      linked_dependencies: dependencies, dependency_list_sha256: Digest::SHA256.hexdigest(JSON.generate(dependencies)),
      abi: "extern C (uint32_t, uint32_t*) -> int32_t", exported_symbol: symbol,
      source_sha256: Digest::SHA256.file(src).hexdigest, shared_library_sha256: Digest::SHA256.file(path).hexdigest
    )
    path
  end

  def compare_rust_drift(changed, report)
    sha = Digest::SHA256.file(changed).hexdigest
    refute_equal report[:library_sha256], sha
    expected = report[:ruby].map(&:dup)
    assert_equal [375, 0, 40], expected[375]
    expected[375] = [375, 0, 42]
    null_calls = nil
    actual = ruby_calls(changed) { |calls| null_calls = calls }
    assert_equal expected, actual
    python = rows(PYTHON, "native/call_fee.py", AMOUNTS, changed)
    assert_equal sha, python.fetch("library_sha256")
    assert_equal expected, python.fetch("calls")
    inputs = report[:oracle].map { |row| row.take(2) }
    rails = rows(RbConfig.ruby, "rails_payment.rb", inputs, SERVICE, changed)
    assert_equal sha, rails.dig("native", "library_sha256")
    assert_equal report[:oracle], rails.fetch("decisions")
    assert_equal inputs.map { |role, amount| [role, *expected.fetch(amount)] }, rails.dig("native", "calls")
    assert_equal 0, rails.dig("database", "changes")
    assert_empty rails.dig("database", "statements")
    assert_equal sha, Digest::SHA256.file(changed).hexdigest
    { library_sha256: sha, ruby: actual, ruby_null_calls: null_calls, python: python, rails: rails }
  end

  def check_missing_export(path, runner)
    sha = Digest::SHA256.file(path).hexdigest
    error = assert_raises(Fiddle::DLError) { ruby_calls(path) }
    assert_includes error.message, "ml50_fee_v1"
    record = { library_sha256: sha, ruby_error: error.class.name, ruby_message: error.message }
    {
      python: [[PYTHON, File.join(ROOT, "native/call_fee.py"), path], "[375]", "AttributeError"],
      rails: [[RbConfig.ruby, File.join(ROOT, "rails_payment.rb"), SERVICE, path], "[[2,375]]", "Fiddle::DLError"],
      kotlin: [[*runner, path], "375\n", "NoSuchElementException"]
    }.each do |language, (argv, input, reason)|
      out, err, status = Open3.capture3(*argv, stdin_data: input)
      assert_equal 1, status.exitstatus, language
      assert_empty out
      diagnostic = err.lines.find { |line| line.include?(reason) && line.include?("ml50_fee_v1") }
      assert diagnostic, err
      record[language] = { exit: status.exitstatus, diagnostic: diagnostic.strip,
                           stderr_sha256: Digest::SHA256.hexdigest(err) }
    end
    assert_equal sha, Digest::SHA256.file(path).hexdigest
    record
  end

  def compare_runtime(path)
    inputs = (0..3).to_a.product((0..751).to_a)
    oracle = rows(PYTHON, "ruby/oracle.py", inputs)
    assert_equal inputs, oracle.map { |row| row.take(2) }
    ruby_policy = rows(RbConfig.ruby, "ruby/run_policy.rb", inputs)
    assert_equal oracle, ruby_policy
    expected = oracle.first(751).map { |_, amount, _, _, fee, _| [amount, 0, fee] }
    expected.concat([[751, 1, SENTINEL], [0xFFFFFFFF, 1, SENTINEL], [nil, 2, nil]])
    sha = Digest::SHA256.file(path).hexdigest
    null_calls = nil
    actual = ruby_calls(path) { |calls| null_calls = calls }
    assert_equal expected, actual
    python = rows(PYTHON, "native/call_fee.py", AMOUNTS, path)
    assert_equal sha, python.fetch("library_sha256")
    assert_equal expected, python.fetch("calls")
    rails = rows(RbConfig.ruby, "rails_payment.rb", inputs, SERVICE, path)
    assert_equal sha, rails.dig("native", "library_sha256")
    assert_equal oracle, rails.fetch("decisions")
    assert_equal inputs.length, rails.dig("sources", "fee", "calls")
    assert_equal inputs.map { |role, amount| [role, *expected.fetch(amount)] }, rails.dig("native", "calls")
    assert_equal 0, rails.dig("database", "changes")
    assert_empty rails.dig("database", "statements")
    assert_equal sha, Digest::SHA256.file(path).hexdigest
    { library_sha256: sha, oracle: oracle, ruby_policy: ruby_policy, ruby: actual, ruby_null_calls: null_calls,
      python: python, rails: rails }
  end


  def alternate_replay(front, backend, inputs)
    ruby = File.realpath(ENV.fetch("ML50_ALTERNATE_RUBY"))
    env = { "PATH" => [File.dirname(ruby), ENV.fetch("PATH")].join(File::PATH_SEPARATOR),
            "GEM_HOME" => ENV["ML50_ALTERNATE_GEM_HOME"], "GEM_PATH" => ENV["ML50_ALTERNATE_GEM_PATH"],
            "RUBYOPT" => nil, "RUBYLIB" => nil, "BUNDLE_GEMFILE" => nil }
    out, err, status = Open3.capture3(env, ruby, File.join(ROOT, "rails_payment.rb"), "--native-quote",
                                      SERVICE, front, backend, stdin_data: JSON.generate(inputs))
    assert status.success?, err
    run = JSON.parse(out)
    assert_equal Digest::SHA256.file(ruby).hexdigest, run.dig("runtime", "executable_sha256")
    run
  end

  def native_quote(front, backend, inputs)
    report = rows(RbConfig.ruby, "rails_payment.rb", inputs, "--native-quote", SERVICE, front, backend)
    assert_equal Digest::SHA256.file(front).hexdigest, report.dig("native", "library_sha256")
    assert_equal Digest::SHA256.file(backend).hexdigest, report.dig("native", "dependency_sha256")
    assert_equal 4, report.dig("sources", "fee", "calls")
    assert_equal inputs.size, report.dig("sources", "quote_fee", "calls")
    assert report.fetch("rejections").eql?([422] * 7)
    calls = report.dig("native", "calls")
    assert_equal inputs, calls.map { |row| row.take(2) }
    report.fetch("decisions").zip(calls).each do |decision, call|
      expected = decision[1] == 751 ? [1, SENTINEL] : [0, decision[4]]
      assert_equal expected, call.last(2)
    end
    frame = report.fetch("database")
    assert_equal 0, frame.fetch("changes")
    assert_empty frame.fetch("statements")
    assert_equal frame.fetch("before"), frame.fetch("durable")
    report
  end

  def rails_dependency(front, backend, front_sha, oracle)
    inputs = oracle.map { |row| row.take(2) }
    rails = rows(RbConfig.ruby, "rails_payment.rb", inputs, SERVICE, front, backend)
    assert_equal front_sha, rails.dig("native", "library_sha256")
    assert_equal Digest::SHA256.file(backend).hexdigest, rails.dig("native", "dependency_sha256")
    assert_equal oracle, rails.fetch("decisions")
    frame = rails.fetch("database")
    assert_equal 0, frame.fetch("changes")
    assert_empty frame.fetch("statements")
    assert_equal frame.fetch("before"), frame.fetch("durable")
    calls = rails.dig("native", "calls")
    assert_equal inputs, calls.map { |row| row.take(2) }
    [calls.map { |row| row.drop(1) }, rails]
  end

  def observe_pair(front, backend, sha)
    # Windows Ruby does not search the caller DLL directory by default.
    dependency = Fiddle.dlopen(backend) if Gem.win_platform?
    python = rows(PYTHON, "native/call_fee.py", AMOUNTS, front)
    assert_equal sha, python.fetch("library_sha256")
    [ruby_calls(front), python.fetch("calls")]
  ensure
    dependency&.close
  end

  def compile(source, path, *extra)
    flags = %w[-std=c11 -shared -O2 -Wall -Werror]
    flags << "-fPIC" unless Gem.win_platform?
    argv = [ENV.fetch("CC", "gcc"), *flags, source, *extra, "-o", path]
    _, err, status = Open3.capture3(*argv)
    yield argv if block_given?
    assert status.success?, err
    flags + extra
  end

  def rows(runtime, script, inputs, *args)
    out, err, status = Open3.capture3(runtime, File.join(ROOT, script), *args, stdin_data: JSON.generate(inputs))
    assert status.success?, err
    JSON.parse(out)
  end

  def with_library(source)
    Dir.mktmpdir do |dir|
      path = File.join(dir, Gem.win_platform? ? "fee.dll" : "fee.so")
      flags = compile(source, path)
      yield path, flags
    end
  end

  def ruby_calls(path)
    handle = Fiddle.dlopen(path)
    function = Fiddle::Function.new(handle["ml50_fee_v1"], [Fiddle::TYPE_UINT, Fiddle::TYPE_VOIDP], Fiddle::TYPE_INT)
    value = Fiddle::Pointer.malloc(4, Fiddle::RUBY_FREE)
    null_calls = AMOUNTS.map do |amount|
      status = function.call(amount, Fiddle::Pointer.new(0))
      assert_equal 2, status, "NULL output at #{amount}"
      [amount, status]
    end
    yield null_calls if block_given?
    (AMOUNTS + [nil]).map do |amount|
      value[0, 4] = [SENTINEL].pack("L")
      status = function.call(amount || 0, amount ? value : Fiddle::Pointer.new(0))
      [amount, status, amount && value[0, 4].unpack1("L")]
    end
  ensure
    handle&.close
  end
end
