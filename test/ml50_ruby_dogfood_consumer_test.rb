# frozen_string_literal: true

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
      env = { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile") }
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
      env = { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile") }
      out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", File.join(ROOT, "tools/ml50_ruby.rb"),
                                        chdir: ROOT)
      assert status.success?, err
      assert_empty err
      report = JSON.parse(out)
      assert_equal 1096, report.fetch("expected").length
      assert_equal({ "prism" => "1.8.2", "rbs" => "3.10.0", "date" => "3.5.1" }, report.fetch("versions"))
      assert_equal "local differential, no signed release attestation", report.fetch("trust")
      signature_check = 'require "rbs"; ARGV.each { |path| RBS::Parser.parse_signature(File.read(path)) }'
      signatures, signature_err, signature_status = Open3.capture3(env, "bundle", "exec", "ruby", "-e", signature_check,
                                                                   "authorization.rbs", "accounting.rbs", chdir: consumer)
      assert signature_status.success?, signature_err
      assert_empty signatures
      assert_empty signature_err
    end
  end

  def test_authorization_source_lowers_through_prism_rbs_to_lean_and_matches_oracle
    Dir.mktmpdir("ml50-ruby-ir-consumer-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      output_path = File.join(consumer, "generated_authorization.lean")
      compile, compile_err, compile_status = Open3.capture3(
        "lake", "env", "lean_ruby", "compile-ruby",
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
        "lake", "env", "lean_ruby", "compile-ruby",
        "--source", File.join(consumer, "accounting.rb"),
        "--rbs", File.join(consumer, "accounting.rbs"),
        "--level", "1", "--methods", "RubyDogfood::Accounting:fee,net",
        "--out", accounting_path, chdir: ROOT
      )
      assert accounting_status.success?, "#{accounting_out}\n#{accounting_err}"
      assert_includes accounting_out + accounting_err, "Wrote #{accounting_path}"

      rng = Random.new(125)
      runtime_probes = Array.new(256) { [rng.rand(-3..5), rng.rand(-10**80..10**80)] }
      runtime_probes.concat([[-1, 0], [0, -1], [1, -1], [1, 0], [1, 1], [1, 250], [1, 251],
                             [1, 374], [1, 375], [1, 750], [1, 751], [2, -10**100], [2, 10**100]])

      verification_path = File.join(consumer, "verified_common_policy.lean")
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

          theorem generated_eq_model (role amount : Int) :
              decide role amount = ML50.DogfoodPolicy.decide role amount := by rfl

          theorem generated_correct (role amount : Int) :
              ML50.DogfoodPolicy.Meets role amount (decide role amount) := by
            rw [generated_eq_model]
            exact ML50.DogfoodPolicy.correct role amount

          #print axioms generated_eq_model
          #print axioms generated_correct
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

      runtime_input = JSON.generate(runtime_probes)
      env = { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile") }
      cruby_out, cruby_err, cruby_status = Open3.capture3(
        env, "bundle", "exec", "ruby", "run_policy.rb", stdin_data: runtime_input, chdir: consumer
      )
      assert cruby_status.success?, cruby_err
      assert_empty cruby_err
      assert_equal probe_expected, JSON.parse(cruby_out)
      assert_equal 4 * 752 + runtime_probes.length, rows.length
      assert_equal expected + probe_expected, rows
    end
  end

  def test_authorization_source_mutants_survive_frontend_but_fail_independent_boundary_oracle
    mutations = [
      ["amount <= 250", "amount <= 500", [1, 375], 1],
      ["amount <= 750", "amount <= 751", [1, 751], 0]
    ]
    Dir.mktmpdir("ml50-ruby-ir-mutants-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      env = { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile") }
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

  def test_threshold_mutants_are_detected_by_the_independent_oracle
    mutations = [
      ["authorization.rb", "amount <= 250", "amount <= 500"],
      ["accounting.rb", "amount < 375", "amount < 500"]
    ]
    Dir.mktmpdir("ml50-ruby-consumer-mutants-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      oracle_out, oracle_err, oracle_status = Open3.capture3(PYTHON, "oracle.py", chdir: consumer)
      assert oracle_status.success?, oracle_err
      expected = JSON.parse(oracle_out)
      input = JSON.generate(expected.map { |row| row.take(2) })
      env = { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile") }

      mutations.each do |file, before, after|
        path = File.join(consumer, file)
        source = File.read(path)
        assert_equal 1, source.scan(before).length
        File.write(path, source.sub(before, after))
        out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", "run_policy.rb",
                                          stdin_data: input, chdir: consumer)
        assert status.success?, err
        refute_equal expected, JSON.parse(out), "mutant #{file}: #{before} -> #{after} survived"
        File.write(path, source)
      end
    end
  end

  def test_consumer_rejects_non_integer_inputs
    Dir.mktmpdir("ml50-ruby-consumer-negative-") do |consumer|
      FileUtils.cp_r("#{FIXTURE}/.", consumer)
      env = { "BUNDLE_GEMFILE" => File.join(consumer, "Gemfile") }
      out, err, status = Open3.capture3(env, "bundle", "exec", "ruby", "run_policy.rb",
                                        stdin_data: JSON.generate([[1, "375"]]), chdir: consumer)
      refute status.success?
      assert_empty out
      assert_match(/input rows must contain two integers/, err)
    end
  end

  def test_existing_leave_profile_is_not_mistaken_for_the_common_policy
    env = { "BUNDLE_GEMFILE" => File.join(FIXTURE, "Gemfile") }
    command = ["bundle", "exec", "ruby", "-rjson", "-r", File.join(ROOT, "import_examples/paid_leave.rb"), "-r",
               File.join(ROOT, "test/fixtures/ml50/ruby125/leave.rb"), "-r", "date", "-e",
               'a=Date.new(2024,1,1); p=Employee.new; q=LeaveQuote.quote(p,true,1,0,a,a,375); puts JSON.generate([q[0],q[1],q[4],q[1]==1 ? 375+q[4] : 0])']
    out, err, status = Open3.capture3(env, *command, chdir: ROOT)
    assert status.success?, err
    actual = JSON.parse(out)
    common = [1, 0, 40, 0]
    refute_equal common, actual, "legacy leave approval at 375 must not satisfy Issue #95's 250 threshold"
    assert_equal [1, 1, 42, 417], actual
  end
end
