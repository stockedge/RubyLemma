# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

class ML50RubyDogfoodConsumerTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test/fixtures/ml50/dogfood/ruby")
  PYTHON = ENV.fetch("ML50_DOGFOOD_PYTHON", "python3")

  def consumer_env(consumer)
    { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile"), "BUNDLE_FROZEN" => "true" }
  end

  def test_frozen_consumer_rejects_unlocked_dependency_before_running_policy
    Dir.mktmpdir("ml50-frozen-consumer-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      lock = File.join(consumer, "Gemfile.lock")
      original = File.binread(lock)
      assert_equal File.binread(File.join(FIXTURE, "Gemfile.lock")), original
      assert_match(/^    logger \(1\.7\.0\)\r?$/, original)
      dependencies = original[/^DEPENDENCIES\r?\n(?:  [^\n]+\n)+/]
      refute_nil dependencies
      refute_match(/^  logger\b/, dependencies)
      env = consumer_env(consumer)
      command = ["bundle", "exec", "ruby", "run_policy.rb"]
      out, err, status = Open3.capture3(env, *command, stdin_data: "[[2,375]]", chdir: consumer)
      assert status.success?, err
      assert_equal [[2, 375, 1, 1, 40, 415]], JSON.parse(out)
      assert_equal original, File.binread(lock)

      File.open(File.join(consumer, "Gemfile"), "a") { |file| file.puts "", 'gem "logger", "= 1.7.0"' }
      out, err, status = Open3.capture3(env, *command, stdin_data: "[[2,375]]", chdir: consumer)
      refute status.success?
      assert_empty out
      assert_includes err, "logger"
      assert_match(/frozen|deployment/i, err)
      assert_equal original, File.binread(lock)
      assert_equal original, File.binread(File.join(FIXTURE, "Gemfile.lock"))
    end
  end

  def test_clean_temp_consumer_matches_independent_python_oracle_on_the_full_domain
    Dir.mktmpdir("ml50-ruby-consumer-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      oracle_out, oracle_err, oracle_status = Open3.capture3(PYTHON, "oracle.py", chdir: consumer)
      assert oracle_status.success?, oracle_err
      expected = JSON.parse(oracle_out)
      assert_equal 4 * 752, expected.length
      expected_by_input = expected.to_h { |row| [row.take(2), row.drop(2)] }
      {
        [1, 250] => [1, 1, 30, 280], [1, 251] => [1, 0, 30, 0],
        [2, 375] => [1, 1, 40, 415], [0, 100] => [0, 0, 15, 0],
        [2, 750] => [1, 1, 78, 828], [2, 751] => [0, 0, 78, 0]
      }.each { |input_row, result| assert_equal result, expected_by_input.fetch(input_row) }

      input = JSON.generate(expected.map { |row| row.take(2) })
      env = consumer_env(consumer)
      out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", "run_policy.rb",
                                        stdin_data: input, chdir: consumer)
      assert status.success?, err
      assert_empty err
      assert_equal expected, JSON.parse(out)

      lean_out, lean_err, lean_status = Open3.capture3(
        "lake", "env", "lean", "--run", "formal/ML50/DogfoodPolicy.lean", chdir: ROOT
      )
      assert lean_status.success?, "#{lean_out}\n#{lean_err}"
      refute_includes lean_out, "sorryAx"
      lean_rows = lean_out.lines.filter_map do |line|
        fields = line.strip.split(",")
        fields.map!(&:to_i) if fields.length == 6 && fields.all? { |field| field.match?(/\A-?\d+\z/) }
        fields if fields.is_a?(Array) && fields.length == 6 && fields.all? { |field| field.is_a?(Integer) }
      end
      assert_equal 4 * 752, lean_rows.length
      assert_equal expected, lean_rows
    end
  end

  def test_clean_temp_consumer_invokes_the_existing_ruby_cli_under_its_lockfile
    Dir.mktmpdir("ml50-ruby-cli-consumer-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      env = consumer_env(consumer)
      decoy_tools = File.join(consumer, "tools")
      FileUtils.mkdir_p(decoy_tools)
      File.write(File.join(decoy_tools, "ml50_ruby.py"), "raise SystemExit('caller cwd decoy was executed')\n")
      out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", File.join(ROOT, "tools/ml50_ruby.rb"),
                                        chdir: consumer)
      assert status.success?, err
      assert_empty err
      report = JSON.parse(out)
      assert_equal 1096, report.fetch("expected").length
      assert_equal ["python", "-I", "-B", "tools/ml50_ruby.py"], report.fetch("command")
      assert_equal({ "prism" => "1.8.2", "rbs" => "3.10.0", "date" => "3.5.1" }, report.fetch("versions"))
      assert_equal "local differential, no signed release attestation", report.fetch("trust")
      signature_check = 'require "rbs"; ARGV.each { |path| RBS::Parser.parse_signature(File.read(path)) }'
      signatures, signature_err, signature_status = Open3.capture3(env, "bundle", "exec", "ruby", "-e", signature_check,
                                                                   "authorization.rbs", "accounting.rbs", chdir: consumer)
      assert signature_status.success?, signature_err
      assert_empty signatures
      assert_empty signature_err
      if (output = ENV["ML50_LEAVE_REPORT"])
        File.open(output, "wbx") { |file| file.write(out) }
      end
    end
  end

  def generate_policy_check(consumer, executable, filename, proof)
    output_path = File.join(consumer, "generated_authorization.lean")
    compile, compile_err, compile_status = Open3.capture3(
      "lake", "env", executable, "compile-ruby",
      "--source", File.join(consumer, "authorization.rb"),
      "--rbs", File.join(consumer, "authorization.rbs"),
      "--level", "1", "--methods", "RubyDogfood::Authorization:allowed?,approved?",
      "--out", output_path, chdir: ROOT
    )
    assert compile_status.success?, "#{compile}\n#{compile_err}"
    assert_includes compile + compile_err, "Wrote #{output_path}"
    generated = File.read(output_path)
    assert_includes generated, "def allowed (role amount : Int) : Bool"
    assert_includes generated, "def approved (role amount : Int) (allowed : Bool) : Bool"

    accounting_path = File.join(consumer, "generated_accounting.lean")
    accounting_out, accounting_err, accounting_status = Open3.capture3(
      "lake", "env", executable, "compile-ruby",
      "--source", File.join(consumer, "accounting.rb"),
      "--rbs", File.join(consumer, "accounting.rbs"),
      "--level", "1", "--methods", "RubyDogfood::Accounting:fee,net",
      "--out", accounting_path, chdir: ROOT
    )
    assert accounting_status.success?, "#{accounting_out}\n#{accounting_err}"
    assert_includes accounting_out + accounting_err, "Wrote #{accounting_path}"

    verification_path = File.join(consumer, filename)
    File.write(verification_path, "import ML50.DogfoodPolicy\n" + generated + File.read(accounting_path))
    File.open(verification_path, "a") do |file|
      file.write(<<~LEAN)

        namespace RubyDogfood.SourceBinding
        def decide (role amount : Int) : ML50.DogfoodPolicy.Decision :=
          let allowed := RubyDogfood.Authorization.allowed role amount
          let approved := RubyDogfood.Authorization.approved role amount allowed
          let fee := RubyDogfood.Accounting.fee amount
          let net := RubyDogfood.Accounting.net amount approved fee
          ⟨allowed, approved, fee, net⟩

        #{proof}
        end RubyDogfood.SourceBinding

        #eval do
          for roleNat in List.range 4 do
            for amountNat in List.range 752 do
              let role := Int.ofNat roleNat
              let amount := Int.ofNat amountNat
              let allowed := RubyDogfood.Authorization.allowed role amount
              let approved := RubyDogfood.Authorization.approved role amount allowed
              let fee := RubyDogfood.Accounting.fee amount
              let net := RubyDogfood.Accounting.net amount approved fee
              IO.println s!"{roleNat},{amountNat},{if allowed then 1 else 0},{if approved then 1 else 0},{fee},{net}"
        LEAN
    end
    verification_path
  end

  def test_authorization_source_lowers_through_prism_rbs_to_lean_and_matches_oracle
    Dir.mktmpdir("ml50-ruby-ir-consumer-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      executable = File.join(ROOT, ".lake/build/bin", Gem.win_platform? ? "lean_ruby.exe" : "lean_ruby")
      compiler_hash = Digest::SHA256.file(executable).hexdigest
      rng = Random.new(125)
      runtime_probes = Array.new(256) { [rng.rand(-3..5), rng.rand(-10**80..10**80)] }
      runtime_probes.concat([[-1, 0], [0, -1], [1, -1], [1, 0], [1, 1], [1, 250], [1, 251],
                             [1, 374], [1, 375], [1, 750], [1, 751], [2, -10**100], [2, 10**100]])

      verification_path = generate_policy_check(consumer, executable, "verified_common_policy.lean", <<~LEAN)
        theorem generated_eq_model (role amount : Int) :
            decide role amount = ML50.DogfoodPolicy.decide role amount := by rfl

        theorem generated_correct (role amount : Int) :
            ML50.DogfoodPolicy.Meets role amount (decide role amount) := by
          rw [generated_eq_model]
          exact ML50.DogfoodPolicy.correct role amount

        #print axioms generated_eq_model
        #print axioms generated_correct
      LEAN
      File.open(verification_path, "a") do |file|
        runtime_probes.each do |role, amount|
          file.write(<<~LEAN)

            #eval do
              let role : Int := #{role}
              let amount : Int := #{amount}
              let allowed := RubyDogfood.Authorization.allowed role amount
              let approved := RubyDogfood.Authorization.approved role amount allowed
              let fee := RubyDogfood.Accounting.fee amount
              let net := RubyDogfood.Accounting.net amount approved fee
              IO.println s!"{role},{amount},{if allowed then 1 else 0},{if approved then 1 else 0},{fee},{net}"
          LEAN
        end
      end
      lean_out, lean_err, lean_status = Open3.capture3("lake", "env", "lean", verification_path, chdir: ROOT)
      assert lean_status.success?, "#{lean_err}\n#{lean_out.lines.last(5).join}"
      assert_includes lean_out, "RubyDogfood.SourceBinding.generated_correct"
      assert_includes lean_out, "depends on axioms: [propext, Classical.choice, Quot.sound]"
      refute_includes lean_out, "sorryAx"
      rows = lean_out.lines.filter_map do |line|
        fields = line.strip.split(",")
        fields.map!(&:to_i) if fields.length == 6 && fields.all? { |field| field.match?(/\A-?\d+\z/) }
        fields if fields.is_a?(Array) && fields.length == 6 && fields.all? { |field| field.is_a?(Integer) }
      end

      expected_out, expected_err, expected_status = Open3.capture3(PYTHON, "oracle.py", chdir: consumer)
      assert expected_status.success?, expected_err
      expected = JSON.parse(expected_out)
      probe_oracle_out, probe_oracle_err, probe_oracle_status = Open3.capture3(
        PYTHON, "oracle.py", stdin_data: JSON.generate(runtime_probes), chdir: consumer
      )
      assert probe_oracle_status.success?, probe_oracle_err
      probe_expected = JSON.parse(probe_oracle_out)
      assert_equal runtime_probes.length, probe_expected.length

      runtime_input = JSON.generate(expected.map { |row| row.take(2) } + runtime_probes)
      env = consumer_env(consumer)
      cruby_out, cruby_err, cruby_status = Open3.capture3(
        env, "bundle", "exec", "ruby", "run_policy.rb", stdin_data: runtime_input, chdir: consumer
      )
      assert cruby_status.success?, cruby_err
      assert_empty cruby_err
      assert_equal expected + probe_expected, JSON.parse(cruby_out)
      assert_equal 4 * 752 + runtime_probes.length, rows.length
      assert_equal expected + probe_expected, rows
      check_reverse_policy(consumer, rows, executable, compiler_hash)
    end
  end

  def check_reverse_policy(consumer, rows, executable, compiler_hash)
    compile = lambda do |*argv|
      out, err, status = Open3.capture3({ "LEAN_PATH" => consumer }, *argv, chdir: consumer)
      assert status.success?, "#{argv.inspect}\n#{out}\n#{err}"
    end
    compile.call(executable, "emit-runtime", "--out", "lean_runtime.rb")
    %w[authorization accounting].each do |name|
      mod = "generated_#{name}"
      compile.call("lean", "-o", "#{mod}.olean", "#{mod}.lean")
      compile.call(executable, "transpile", "--module", mod, "--ruby-module", "Generated#{name.capitalize}",
                   "--out", "#{mod}.rb")
    end
    compile.call(executable, "transpile", "--module", "generated_accounting", "--ruby-module", "Unguarded",
                 "--no-guards", "--out", "unguarded.rb")

    File.write(File.join(consumer, "reverse.rb"), <<~'RUBY')
      require "json"
      require "date"
      require_relative "accounting"
      require_relative "generated_authorization"
      require_relative "generated_accounting"
      require_relative "unguarded"

      rows = JSON.parse($stdin.read).map do |role, amount|
        allowed = GeneratedAuthorization.allowed(role, amount)
        approved = GeneratedAuthorization.approved(role, amount, allowed)
        fee = GeneratedAccounting.fee(amount)
        net = GeneratedAccounting.net(amount, approved, fee)
        abort "expected Boolean decisions" unless [allowed, approved].all? { |v| v.equal?(true) || v.equal?(false) }
        abort "expected Integer amounts" unless fee.instance_of?(Integer) && net.instance_of?(Integer)
        [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, net]
      end
      def observe
        yield
      rescue ArgumentError => error
        error.class.name
      end
      guards = [0, nil, "", false, true].map do |value|
        [RubyDogfood::Accounting.net(10, value, 2), Unguarded.net(10, value, 2),
         observe { GeneratedAccounting.net(10, value, 2) }]
      end
      invalid = [Date.new(2024, 1, 1), "375", 375.0, nil, :fee, Rational(375, 1), Object.new].map do |amount|
        observe { GeneratedAccounting.fee(amount) }
      end
      puts JSON.generate(rows: rows, guards: guards, invalid: invalid)
    RUBY
    inputs = JSON.generate(rows.map { |row| row.take(2) })
    out, err, status = Open3.capture3(consumer_env(consumer), "bundle", "exec", "ruby", "reverse.rb",
                                      stdin_data: inputs, chdir: consumer)
    assert status.success?, err
    result = JSON.parse(out)
    assert_equal rows, result.fetch("rows")
    assert_equal [[12, 12, "ArgumentError"], [0, 0, "ArgumentError"], [12, 12, "ArgumentError"],
                  [0, 0, 0], [12, 12, 12]], result.fetch("guards")
    assert_equal ["ArgumentError"] * 7, result.fetch("invalid")

    assert_equal compiler_hash, Digest::SHA256.file(executable).hexdigest
    return unless (output = ENV["ML50_REVERSE_REPORT"])

    files = %w[Gemfile Gemfile.lock authorization.rb authorization.rbs accounting.rb accounting.rbs
               generated_authorization.lean generated_accounting.lean verified_common_policy.lean
               generated_authorization.olean generated_accounting.olean lean_runtime.rb
               generated_authorization.rb generated_accounting.rb unguarded.rb reverse.rb oracle.py]
    hashes = files.to_h { |name| [name, Digest::SHA256.file(File.join(consumer, name)).hexdigest] }
    report = result.merge("compiler_sha256" => compiler_hash, "sha256" => hashes, "input_sha256" => Digest::SHA256.hexdigest(inputs),
                          "runtime_exit" => status.exitstatus, "runtime_stdout_sha256" => Digest::SHA256.hexdigest(out))
    File.open(output, "wbx") { |file| file.write(JSON.generate(report)) }
  end

  def test_generated_calendar_matches_date_arithmetic_and_rejects_bad_inputs
    Dir.mktmpdir("ml50-calendar-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      compiler = File.join(ROOT, ".lake/build/bin", Gem.win_platform? ? "lean_ruby.exe" : "lean_ruby")
      env = consumer_env(consumer).merge("LEAN_PATH" => consumer)
      run = lambda do |*argv|
        out, err, status = Open3.capture3(env, *argv, chdir: consumer)
        assert status.success?, "#{argv.inspect}\n#{out}\n#{err}"
        out
      end
      run.call(compiler, "compile-ruby", "--source", "calendar.rb", "--rbs", "calendar.rbs",
               "--level", "1", "--methods", "Calendar:shift,retreat", "--out", "Calendar.lean")
      run.call("lean", "-o", "Calendar.olean", "Calendar.lean")
      proof = run.call("lean", "CalendarProof.lean")
      %w[shift_days retreat_days].each do |name|
        assert_includes proof.lines.map(&:strip), "'Calendar.#{name}' does not depend on any axioms"
      end
      %w[retreat_shift shift_retreat].each do |name|
        assert_includes proof.lines.map(&:strip), "'Calendar.#{name}' depends on axioms: [propext]"
      end
      run.call(compiler, "emit-runtime", "--out", "lean_runtime.rb")
      run.call(compiler, "transpile", "--module", "Calendar", "--ruby-module", "GeneratedCalendar",
               "--out", "generated_calendar.rb")
      replay = -> { JSON.parse(run.call("bundle", "exec", "ruby", "run_calendar.rb")) }
      report = replay.call
      assert_equal "3.5.1", report.fetch("date_version")
      assert_equal ["ArgumentError"] * 4, report.fetch("guards")
      rows = report.fetch("rows")
      assert_equal 60, rows.size
      assert_equal 60, rows.map { |row| row.take(3) }.uniq.size
      rows.each do |row|
        assert_equal row.slice(4, 2), row.last(2), row.take(3).inspect
      end
      boundaries = rows.to_h { |row| [row.take(3), row.fetch(3)] }
      assert_equal "1582-10-15", boundaries.fetch(["1582-10-04", 1, "shift"])
      assert_equal "1900-03-01", boundaries.fetch(["1900-02-28", 1, "shift"])
      assert_equal "2000-02-29", boundaries.fetch(["2000-02-28", 1, "shift"])

      # Corrupt only the emitted Ruby. The original Date oracle stays intact.
      path = File.join(consumer, "generated_calendar.rb")
      source = File.binread(path)
      mutants = {}
      { "shift" => [" + ", " - "], "retreat" => [" - ", " + "] }.each do |operation, (from, to)|
        assert_equal 1, source.scan(from).size
        File.binwrite(path, source.sub(from, to))
        changed = replay.call.fetch("rows")
        assert_equal rows.map { |row| row.take(6) }, changed.map { |row| row.take(6) }
        differences = changed.select { |row| row.slice(4, 2) != row.last(2) }
        assert_equal 24, differences.size
        assert_equal rows.select { |row| row[1] != 0 && row[2] == operation }.map { |row| row.take(3) },
                     differences.map { |row| row.take(3) }
        mutants[operation] = { sha256: Digest::SHA256.file(path).hexdigest, differences: differences }
      end
      File.binwrite(path, source)
      assert_equal report, replay.call
      if (output = ENV["ML50_CALENDAR_REPORT"])
        files = %w[calendar.rb calendar.rbs Calendar.lean Calendar.olean CalendarProof.lean
                   generated_calendar.rb lean_runtime.rb run_calendar.rb Gemfile Gemfile.lock]
        hashes = files.to_h { |file| [file, Digest::SHA256.file(File.join(consumer, file)).hexdigest] }
        evidence = report.merge("mutants" => mutants, "proof" => proof, "sha256" => hashes,
                                "compiler_sha256" => Digest::SHA256.file(compiler).hexdigest)
        File.open(output, "wbx") { |file| file.write(JSON.generate(evidence)) }
      end
    end
  end

  def test_authorization_source_mutants_survive_frontend_but_fail_independent_boundary_oracle
    mutations = [
      ["amount <= 250", "amount <= 500", [1, 375], 1],
      ["amount <= 750", "amount <= 751", [1, 751], 0]
    ]
    Dir.mktmpdir("ml50-ruby-ir-mutants-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      expected_out, expected_err, expected_status = Open3.capture3(PYTHON, "oracle.py", chdir: consumer)
      assert expected_status.success?, expected_err
      expected = JSON.parse(expected_out).to_h { |row| [row.take(2), row.drop(2)] }

      mutations.each_with_index do |(before, after, input, result_index), index|
        path = File.join(consumer, "authorization.rb")
        original = File.read(path)
        assert_equal 1, original.scan(before).length
        File.write(path, original.sub(before, after))
        generated_path = File.join(consumer, "mutant_#{index}.lean")
        compile_out, compile_err, compile_status = Open3.capture3(
          "lake", "env", "lean_ruby", "compile-ruby",
          "--source", path, "--rbs", File.join(consumer, "authorization.rbs"),
          "--level", "1", "--methods", "RubyDogfood::Authorization:allowed?,approved?",
          "--out", generated_path, chdir: ROOT
        )
        assert compile_status.success?, "#{compile_out}\n#{compile_err}"
        File.open(generated_path, "a") do |file|
          role, amount = input
          file.write(<<~LEAN)

            #eval do
              let role : Int := #{role}
              let amount : Int := #{amount}
              let allowed := RubyDogfood.Authorization.allowed role amount
              let approved := RubyDogfood.Authorization.approved role amount allowed
              IO.println (if #{result_index.zero? ? 'allowed' : 'approved'} then "1" else "0")
          LEAN
        end
        lean_out, lean_err, lean_status = Open3.capture3("lake", "env", "lean", generated_path, chdir: ROOT)
        assert lean_status.success?, lean_err
        actual = lean_out.lines.map(&:strip).find { |line| %w[0 1].include?(line) }
        refute_equal expected.fetch(input).fetch(result_index), actual.to_i,
                     "frontend mutant #{before} -> #{after} survived at #{input.inspect}"
        File.write(path, original)
      end
    end
  end

  def check_generated_mutant(consumer, file, minimum, actual, expected)
    executable = File.join(ROOT, ".lake/build/bin", Gem.win_platform? ? "lean_ruby.exe" : "lean_ruby")
    role, amount = minimum
    name = "#{File.basename(file, '.rb')}_counterexample"
    path = generate_policy_check(consumer, executable, "#{name}.lean", <<~LEAN)
      theorem #{name} :
          decide #{role} #{amount} ≠ ML50.DogfoodPolicy.decide #{role} #{amount} := by decide
      #print axioms #{name}
    LEAN
    out, err, status = Open3.capture3("lake", "env", "lean", path, chdir: ROOT)
    assert status.success?, "#{err}\n#{out.lines.first(8).join}"
    axiom_log = out.lines.find { |line| line.include?("'RubyDogfood.SourceBinding.#{name}'") }
    assert_equal "'RubyDogfood.SourceBinding.#{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
                 axiom_log&.strip
    refute_includes out + err, "sorryAx"
    rows = out.lines.grep(/\A\d+,/).map { |line| line.split(",").map { |field| Integer(field, 10) } }
    assert_equal actual.length, rows.length
    assert actual.eql?(rows), "first generated mismatch: #{actual.zip(rows).find { |a, b| !a.eql?(b) }.inspect}"
    changed = rows.zip(expected).reject { |row, reference| row.eql?(reference) }
    witness, reference = changed.min_by { |row, _| row.take(2) }
    assert_equal minimum, witness&.take(2)
    { theorem: "RubyDogfood.SourceBinding.#{name}", axioms: axiom_log.strip, changed_rows: changed.size,
      minimum: minimum, observed: witness, expected: reference,
      lean_sha256: Digest::SHA256.file(path).hexdigest, compiler_sha256: Digest::SHA256.file(executable).hexdigest,
      rows: rows.length, output_sha256: Digest::SHA256.hexdigest(JSON.generate(rows)) }
  end

  def test_threshold_mutants_are_detected_by_the_independent_oracle
    mutations = [
      ["authorization.rb", "amount <= 250", "amount <= 500", [1, 251]],
      ["accounting.rb", "amount < 375", "amount < 500", [0, 375]]
    ]
    Dir.mktmpdir("ml50-ruby-consumer-mutants-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      oracle_out, oracle_err, oracle_status = Open3.capture3(PYTHON, "oracle.py", chdir: consumer)
      assert oracle_status.success?, oracle_err
      expected = JSON.parse(oracle_out)
      domain = (0..3).to_a.product((0..751).to_a)
      assert_equal domain, expected.map { |row| row.take(2) }
      oracle = domain.zip(expected).to_h
      env = consumer_env(consumer)
      run = lambda do |inputs|
        out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", "run_policy.rb",
                                         stdin_data: JSON.generate(inputs), chdir: consumer)
        assert status.success?, err
        rows = JSON.parse(out)
        assert_equal inputs, rows.map { |row| row.take(2) }
        rows
      end

      # Random batch order and duplicate calls must not affect any decision.
      seed = 125
      random = Random.new(seed)
      calls = Array.new(4096) { [random.rand(4), random.rand(752)] }
      assert_operator calls.uniq.size, :<, calls.size
      observations = run.call(calls)
      assert_equal calls.map { |pair| oracle.fetch(pair) }, observations
      rows = run.call(domain)
      assert_equal expected, rows
      hashes = %w[Gemfile Gemfile.lock oracle.py run_policy.rb accounting.rb authorization.rb accounting.rbs authorization.rbs].to_h do |file|
        [file, Digest::SHA256.file(File.join(consumer, file)).hexdigest]
      end
      hashes["formal/ML50/DogfoodPolicy.lean"] = Digest::SHA256.file(File.join(ROOT, "formal/ML50/DogfoodPolicy.lean")).hexdigest
      report = { seed: seed, source_sha256: hashes, rows: rows, generated: observations, mutants: [] }

      mutations.each do |file, before, after, minimum|
        path = File.join(consumer, file)
        source = File.binread(path)
        assert_equal 1, source.scan(before).length
        File.binwrite(path, source.sub(before, after))
        actual = run.call(domain)
        refute_equal expected, actual, "mutant #{file}: #{before} -> #{after} survived"
        differences = domain.zip(actual).reject { |pair, row| row == oracle.fetch(pair) }
        assert_equal minimum, differences.map(&:first).min
        # Check the entire changed domain, including net on rejected payments.
        predicted = expected.map do |role, amount, allowed, approved, fee, net|
          if file == "authorization.rb" && role == 1 && (251..500).cover?(amount)
            [role, amount, allowed, 1, fee, amount + fee]
          elsif file == "accounting.rb" && (375..499).cover?(amount)
            [role, amount, allowed, approved, fee + 2, approved == 1 ? net + 2 : 0]
          else
            [role, amount, allowed, approved, fee, net]
          end
        end
        assert_equal predicted, actual
        replay = run.call([minimum]).fetch(0)
        assert_equal differences.first.last, replay
        refute_equal oracle.fetch(minimum), replay
        report[:mutants] << { file: file, before: before, after: after, sha256: Digest::SHA256.file(path).hexdigest,
                              changed_rows: differences.size, minimum: minimum, expected: oracle.fetch(minimum),
                              generated_lean: check_generated_mutant(consumer, file, minimum, actual, expected),
                              observed: replay, full_output_sha256: Digest::SHA256.hexdigest(JSON.generate(actual)) }
        File.binwrite(path, source)
        assert_equal [oracle.fetch(minimum)], run.call([minimum])
      end
      if (output = ENV["ML50_RUBY_MUTANT_REPORT"])
        File.open(output, "wbx") { |io| io.write(JSON.generate(report)) }
      end
    end
  end

  def test_consumer_rejects_non_integer_inputs
    Dir.mktmpdir("ml50-ruby-consumer-negative-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      env = consumer_env(consumer)
      out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", "run_policy.rb",
                                        stdin_data: JSON.generate([[1, "375"]]), chdir: consumer)
      refute status.success?
      assert_empty out
      assert_match(/input rows must contain two integers/, err)
    end
  end

  def test_existing_leave_profile_is_not_mistaken_for_the_common_policy
    command = ["bundle", "exec", "ruby", "-rjson", "-r", File.join(ROOT, "import_examples/paid_leave.rb"), "-r",
               File.join(ROOT, "test/fixtures/ml50/ruby125/leave.rb"), "-r", "date", "-e",
               'a=Date.new(2024,1,1); p=Employee.new; q=LeaveQuote.quote(p,true,1,0,a,a,375); puts JSON.generate([q[0],q[1],q[4],q[1]==1 ? 375+q[4] : 0])']
    out, err, status = Dir.mktmpdir("ml50-legacy-consumer-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      env = consumer_env(consumer)
      Open3.capture3(env, *command, chdir: ROOT)
    end
    assert status.success?, err
    actual = JSON.parse(out)
    common = [1, 0, 40, 0]
    refute_equal common, actual, "legacy leave approval at 375 must not satisfy Issue #95's 250 threshold"
    assert_equal [1, 1, 42, 417], actual
  end
end
