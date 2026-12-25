# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_125_ruby_coverage"

# Issue #125 GAP.125.1/GAP.125.2 and appended acceptance addendum:
# dynamic Ruby detection with real Prism/Ripper AST, RBS mismatch detection,
# exception/time deterministic-boundary classification, denominator-complete
# coverage, CLI behavior, and honest not_run evidence inspection.
class Gap125RubyCoverageTest < Minitest::Test
  V = RailsFormal::Gap125RubyCoverage
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_125_ruby_coverage.rb")

  def cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args, chdir: ROOT)
  end

  def diagnostic_kinds(report)
    report.fetch("diagnostics").map { |diag| diag.fetch("kind") }.uniq
  end

  def dynamic_names(report)
    report.fetch("dynamic_features").map { |entry| entry.fetch("name") }.uniq
  end

  # ---- GAP.125 dynamic Ruby ---------------------------------------------

  def test_dynamic_ruby_features_are_detected_from_real_ast_and_blocked
    sources = {
      "send" => <<~RUBY,
        class NeutralSend
          def run(name)
            send(name)
          end
        end
      RUBY
      "public_send" => <<~RUBY,
        class NeutralPublicSend
          def run(name, value)
            public_send(name, value)
          end
        end
      RUBY
      "define_method" => <<~RUBY,
        class NeutralDefineMethod
          define_method(:generated) { 1 }
        end
      RUBY
      "method_missing" => <<~RUBY,
        class NeutralMethodMissing
          def method_missing(name, *args)
            0
          end
        end
      RUBY
      "eval" => <<~RUBY,
        module NeutralEval
          def self.run
            eval("1 + 1")
          end
        end
      RUBY
      "instance_eval" => <<~RUBY,
        module NeutralInstanceEval
          def self.run
            instance_eval { 1 }
          end
        end
      RUBY
      "const_get" => <<~RUBY
        module NeutralConstGet
          def self.run
            Object.const_get(:String)
          end
        end
      RUBY
    }

    sources.each do |feature, source|
      report = V.analyze_source(source, path: "neutral_dynamic_#{feature}.rb")
      assert_includes %w[prism ripper], report.fetch("parser")
      assert_equal "dynamic_blocked", report.fetch("status"), "#{feature}: #{report.inspect}"
      assert_equal false, report.fetch("accepted"), feature
      assert_includes dynamic_names(report), feature
      feature_entry = report.fetch("dynamic_features").find { |entry| entry["name"] == feature }
      refute_nil feature_entry
      assert_equal "dynamic_blocked", feature_entry.fetch("status")
      assert_operator feature_entry.dig("span", "line").to_i, :>=, 1
      refute_nil feature_entry.dig("source_span", "line")
      assert report.fetch("diagnostics").any? { |diag| diag["category"] == "dynamic" && diag["status"] == "dynamic_blocked" }
    end
  end

  def test_dynamic_features_never_become_supported_and_keep_source_spans
    source = <<~RUBY
      # frozen_string_literal: true

      class NeutralDynamicCombined
        def dispatch(name, value)
          public_send(name, value)
        end

        def run_eval
          eval("1 + 1")
        end

        def run_instance_eval
          instance_eval { 1 }
        end

        def run_const_get
          Object.const_get(:String)
        end

        def method_missing(name, *args)
          0
        end

        define_method(:generated) { 1 }
      end
    RUBY

    report = V.analyze_source(source, path: "neutral_dynamic_combined.rb")
    assert_equal "dynamic_blocked", report.fetch("status")
    assert_equal false, report.fetch("accepted")
    assert_equal "dynamic_outside_subset", report.dig("determinism", "classification")
    names = dynamic_names(report)
    %w[public_send eval instance_eval const_get method_missing define_method].each do |expected|
      assert_includes names, expected
    end
    report.fetch("dynamic_features").each do |entry|
      refute_empty entry.fetch("name")
      assert_equal "dynamic_blocked", entry.fetch("status")
      assert_kind_of Integer, entry.dig("span", "line")
      assert_kind_of Integer, entry.dig("source_span", "line")
    end
  end

  # ---- GAP.125 RBS vs real Ruby ----------------------------------------

  def test_rbs_consistent_implementation_is_supported
    source = <<~RUBY
      module NeutralCheck
        def self.double(amount)
          amount * 2
        end
      end
    RUBY
    rbs = <<~RBS
      module NeutralCheck
        def self.double: (Integer amount) -> Integer
      end
    RBS

    report = V.analyze_source(source, path: "neutral_check.rb", rbs: rbs, rbs_path: "neutral_check.rbs")
    assert_equal "supported", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("accepted")
    assert_equal true, report.dig("rbs", "provided")
    assert_equal true, report.dig("rbs", "consistent")
    assert_equal 0, report.fetch("rbs_mismatches").length

    check = V.check_rbs(source, rbs, path: "neutral_check.rb", rbs_path: "neutral_check.rbs")
    assert_equal "consistent", check.fetch("status")
    assert_equal true, check.fetch("consistent")
    assert_equal true, check.fetch("accepted")
  end

  def test_rbs_argument_type_return_type_nilability_and_undefined_method_mismatches
    argument_source = <<~RUBY
      module NeutralArgMismatch
        def self.upper(amount)
          amount.upcase
        end
      end
    RUBY
    argument_rbs = <<~RBS
      module NeutralArgMismatch
        def self.upper: (Integer amount) -> String
      end
    RBS
    argument = V.analyze_source(
      argument_source, path: "neutral_arg.rb", rbs: argument_rbs, rbs_path: "neutral_arg.rbs"
    )
    assert_equal "rejected", argument.fetch("status")
    assert_equal false, argument.fetch("accepted")
    assert argument.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "argument_type_mismatch" }
    assert_equal "amount", argument.fetch("rbs_mismatches").find { |m| m["kind"] == "argument_type_mismatch" }.dig("parameter")

    return_source = <<~RUBY
      module NeutralReturnMismatch
        def self.value(amount)
          "not-an-integer"
        end
      end
    RUBY
    return_rbs = <<~RBS
      module NeutralReturnMismatch
        def self.value: (Integer amount) -> Integer
      end
    RBS
    returned = V.analyze_source(
      return_source, path: "neutral_return.rb", rbs: return_rbs, rbs_path: "neutral_return.rbs"
    )
    assert_equal "rejected", returned.fetch("status")
    assert returned.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "return_type_mismatch" }

    nil_source = <<~RUBY
      module NeutralNilMismatch
        def self.maybe(flag)
          return nil if flag
          1
        end
      end
    RUBY
    nil_rbs = <<~RBS
      module NeutralNilMismatch
        def self.maybe: (bool flag) -> Integer
      end
    RBS
    nil_report = V.analyze_source(
      nil_source, path: "neutral_nil.rb", rbs: nil_rbs, rbs_path: "neutral_nil.rbs"
    )
    assert_equal "rejected", nil_report.fetch("status")
    assert nil_report.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "nilability_mismatch" }
    assert_equal "return", nil_report.fetch("rbs_mismatches").find { |m| m["kind"] == "nilability_mismatch" }.dig("scope")

    undefined_source = <<~RUBY
      module NeutralUndefined
        def self.run(amount)
          missing_helper(amount)
        end
      end
    RUBY
    undefined_rbs = <<~RBS
      module NeutralUndefined
        def self.run: (Integer amount) -> Integer
      end
    RBS
    undefined = V.analyze_source(
      undefined_source, path: "neutral_undefined.rb", rbs: undefined_rbs, rbs_path: "neutral_undefined.rbs"
    )
    assert_equal "rejected", undefined.fetch("status")
    assert undefined.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "undefined_method" }
  end

  def test_rbs_missing_implementation_callsite_nil_and_ambiguous_types
    missing_source = <<~RUBY
      module NeutralMissingMethod
        def self.present(x)
          x + 1
        end
      end
    RUBY
    missing_rbs = <<~RBS
      module NeutralMissingMethod
        def self.present: (Integer x) -> Integer
        def self.ghost: (Integer x) -> Integer
      end
    RBS
    missing = V.analyze_source(
      missing_source, path: "neutral_missing.rb", rbs: missing_rbs, rbs_path: "neutral_missing.rbs"
    )
    assert_equal "rejected", missing.fetch("status")
    assert missing.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "undefined_implementation_method" }

    callsite_source = <<~RUBY
      module NeutralCallsite
        def self.take(x)
          x + 1
        end

        def self.bad_nil
          take(nil)
        end

        def self.bad_type
          take("text")
        end
      end
    RUBY
    callsite_rbs = <<~RBS
      module NeutralCallsite
        def self.take: (Integer x) -> Integer
        def self.bad_nil: () -> Integer
        def self.bad_type: () -> Integer
      end
    RBS
    callsite = V.analyze_source(
      callsite_source, path: "neutral_callsite.rb", rbs: callsite_rbs, rbs_path: "neutral_callsite.rbs"
    )
    assert_equal "rejected", callsite.fetch("status")
    kinds = callsite.fetch("rbs_mismatches").map { |mismatch| mismatch["kind"] }
    assert_includes kinds, "nilability_mismatch"
    assert_includes kinds, "argument_type_mismatch"
    assert callsite.fetch("rbs_mismatches").any? do |mismatch|
      mismatch["kind"] == "nilability_mismatch" && mismatch["scope"] == "argument"
    end

    ambiguous_source = <<~RUBY
      module NeutralAmbiguous
        def self.value(x)
          x
        end
      end
    RUBY
    ambiguous_rbs = <<~RBS
      module NeutralAmbiguous
        def self.value: (untyped x) -> Integer
      end
    RBS
    ambiguous = V.analyze_source(
      ambiguous_source, path: "neutral_ambiguous.rb", rbs: ambiguous_rbs, rbs_path: "neutral_ambiguous.rbs"
    )
    assert_equal "rejected", ambiguous.fetch("status")
    assert ambiguous.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "ambiguous_rbs_type" }
  end

  # ---- GAP.125 exception/time boundary ---------------------------------

  def test_exception_and_time_dependencies_are_classified_as_deterministic_boundary
    source = <<~RUBY
      require "date"

      module NeutralBoundary
        def self.now_value
          Time.now
        end

        def self.today_value
          Date.today
        end

        def self.zone_value
          Time.zone.now
        end

        def self.divide
          1 / 0
        end

        def self.guard(a)
          begin
            raise ArgumentError, "bad" if a.zero?
            a
          rescue ArgumentError
            0
          ensure
            nil
          end
        end
      end
    RUBY

    report = V.analyze_source(source, path: "neutral_boundary_checked.rb")
    assert_equal "unsupported", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("accepted")
    assert_equal "deterministic_boundary_outside", report.dig("determinism", "classification")
    assert_equal false, report.dig("determinism", "deterministic")
    assert_equal true, report.dig("determinism", "fixed_runtime_comparison_required")

    exception_kinds = report.fetch("exception_constructs").map { |entry| entry.fetch("kind") }.uniq
    %w[raise rescue ensure zero_division].each do |expected|
      assert_includes exception_kinds, expected
    end
    labels = report.fetch("time_dependencies").map { |entry| entry.fetch("label") }
    assert_includes labels, "Time.now"
    assert_includes labels, "Date.today"
    assert_includes labels, "Time.zone.now"
    assert report.fetch("time_dependencies").all? { |entry| entry["deterministic_boundary"] == true }
    assert report.fetch("diagnostics").all? do |diag|
      !%w[exception time_dependency boundary].include?(diag["category"]) || diag["status"] == "unsupported"
    end
    assert report.fetch("diagnostics").any? { |diag| diag["category"] == "time_dependency" && diag.dig("span", "line").to_i >= 1 }
  end

  # ---- GAP.125.1 / GAP.125.2 additional syntax/runtime items -----------

  def test_prepend_super_alias_redefinition_and_block_return_are_fail_closed
    source = <<~RUBY
      module NeutralMeta
        def self.old_name
          1
        end

        def self.duplicate
          1
        end

        def self.duplicate
          2
        end

        def self.block_return(items)
          items.each { |item| return item }
          0
        end

        def self.override
          super
        end

        def self.alias_pair
          alias_method :new_name, :old_name
        end
      end

      class NeutralPrepend
        prepend NeutralMeta
      end
    RUBY

    report = V.analyze_source(source, path: "neutral_meta.rb")
    assert_equal "unsupported", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("accepted")
    kinds = diagnostic_kinds(report)
    %w[prepend_or_super alias_redefinition redefinition non_local_return].each do |expected|
      assert_includes kinds, expected
    end
    assert report.fetch("diagnostics").all? { |diag| diag["span"].is_a?(Hash) }
  end

  def test_bigdecimal_encoding_regex_leapday_timezone_and_gem_boundaries
    source = <<~RUBY
      require "bigdecimal"
      require "date"

      module NeutralRuntimeBoundaries
        def self.money(value)
          BigDecimal(value).round(2)
        end

        def self.encoded(text)
          text.encode("UTF-8")
        end

        def self.pattern(text)
          text.match?(/a+/)
        end

        def self.leap_day
          Date.new(2024, 2, 29)
        end

        def self.local_time(time)
          time.getlocal
        end

        def self.gem_version
          Gem::Version.new("1.0")
        end
      end
    RUBY

    report = V.analyze_source(source, path: "neutral_runtime_boundaries.rb")
    assert_equal "unsupported", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("accepted")
    categories = report.fetch("boundaries").map { |entry| entry.fetch("category") }.uniq
    %w[bigdecimal_rounding encoding_regexp calendar_leap_day timezone gem_version].each do |expected|
      assert_includes categories, expected
    end
    assert report.fetch("boundaries").all? do |entry|
      entry["deterministic_boundary"] == true && entry["fixed_runtime_comparison_required"] == true
    end
  end

  # ---- GAP.125 coverage ------------------------------------------------

  def test_default_neutral_corpus_coverage_keeps_every_status_in_denominator
    report = V.coverage
    assert_equal V::COVERAGE_KIND, report.fetch("kind")
    assert_equal 125, report.fetch("issue_id")
    assert_equal "measured", report.fetch("status")
    assert_equal true, report.fetch("measurement_complete")

    denominator = report.fetch("denominator")
    units = report.fetch("units")
    counts = report.fetch("counts")
    assert_operator denominator, :>, 0
    assert_equal denominator, units.length
    assert_equal denominator, counts.values.sum
    assert_equal V::COVERAGE_STATUSES.sort, counts.keys.sort
    V::COVERAGE_STATUSES.each do |status|
      assert_operator counts.fetch(status), :>=, 1, "expected at least one #{status} unit"
    end
    assert_equal 0, report.fetch("excluded_count")
    assert_equal true, report.fetch("denominator_includes_unsupported")
    assert_equal true, report.fetch("denominator_includes_rejected")
    assert_equal true, report.fetch("denominator_includes_dynamic_blocked")
    assert_operator denominator, :>, counts.fetch("supported")
    expected_rate = (counts.fetch("supported").to_f / denominator * 100.0).round(2)
    assert_equal expected_rate, report.fetch("supported_rate_percent")
    assert_equal expected_rate, report.dig("rates_percent", "supported")
    assert units.all? { |unit| unit.fetch("in_denominator") == true }
    assert_equal 5, report.fetch("files").length

    by_path = report.fetch("files").to_h { |entry| [entry.fetch("path"), entry] }
    assert_equal "supported", by_path.fetch("neutral_pricing.rb").fetch("status")
    assert_equal "rejected", by_path.fetch("neutral_rbs_mismatch.rb").fetch("status")
    assert_equal "dynamic_blocked", by_path.fetch("neutral_dynamic.rb").fetch("status")
    assert_equal "unsupported", by_path.fetch("neutral_boundary.rb").fetch("status")
    assert_equal "rejected", by_path.fetch("neutral_syntax_error.rb").fetch("status")
  end

  def test_custom_corpus_includes_unparseable_and_unsupported_units
    corpus = {
      "ok.rb" => { "source" => "module NeutralOK\n  def self.add(a, b)\n    a + b\n  end\nend\n" },
      "bad.rb" => { "source" => "module NeutralBad\n  def self.broken(\nend\n" },
      "dynamic.rb" => { "source" => "module NeutralDyn\n  def self.run(x)\n    send(x)\n  end\nend\n" },
      "boundary.rb" => { "source" => "module NeutralTime\n  def self.now\n    Time.now\n  end\nend\n" }
    }

    report = V.coverage(corpus)
    assert_equal "measured", report.fetch("status")
    assert_equal 4, report.fetch("denominator")
    assert_equal 1, report.dig("counts", "supported")
    assert_equal 1, report.dig("counts", "rejected")
    assert_equal 1, report.dig("counts", "dynamic_blocked")
    assert_equal 1, report.dig("counts", "unsupported")
    assert_equal 25.0, report.dig("rates_percent", "supported")
    assert_equal 0, report.fetch("excluded_count")
    assert_equal false, report.dig("non_claims", "all_ruby_supported")
    assert_raises(V::InvalidInput) { V.coverage({}) }
  end

  # ---- CLI -------------------------------------------------------------

  def test_cli_help_missing_file_unknown_mode_and_exit_codes
    stdout, stderr, status = cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "analyze"
    assert_includes stdout, "check-rbs"
    assert_includes stdout, "coverage"

    stdout, stderr, status = cli("unknown-mode")
    assert_equal 2, status.exitstatus
    assert_empty stdout
    assert_includes stderr, "unknown mode"

    stdout, stderr, status = cli("analyze", "--input", "does_not_exist_gap125.rb")
    assert_equal 2, status.exitstatus
    assert_empty stdout
    assert_includes stderr, "missing_file"

    _stdout, stderr, status = cli("check-rbs", "--ruby", "does_not_exist_gap125.rb")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "--rbs"
  end

  def test_cli_analyze_check_rbs_classify_coverage_and_output_file
    Dir.mktmpdir("gap125-cli-") do |dir|
      supported_path = File.join(dir, "supported.rb")
      supported_rbs = File.join(dir, "supported.rbs")
      File.write(supported_path, <<~RUBY, encoding: "utf-8")
        module NeutralCLI
          def self.double(amount)
            amount * 2
          end
        end
      RUBY
      File.write(supported_rbs, <<~RBS, encoding: "utf-8")
        module NeutralCLI
          def self.double: (Integer amount) -> Integer
        end
      RBS

      out, err, status = cli("analyze", "--input", supported_path, "--rbs", supported_rbs)
      assert_equal 0, status.exitstatus, err
      report = JSON.parse(out)
      assert_equal "supported", report.fetch("status")
      assert_equal true, report.fetch("accepted")

      out, err, status = cli("check-rbs", "--ruby", supported_path, "--rbs", supported_rbs)
      assert_equal 0, status.exitstatus, err
      assert_equal "supported", JSON.parse(out).fetch("status")

      dynamic_path = File.join(dir, "dynamic.rb")
      File.write(dynamic_path, <<~RUBY, encoding: "utf-8")
        module NeutralCLIDynamic
          def self.run(value)
            public_send(value)
          end
        end
      RUBY
      out, _err, status = cli("analyze", "--input", dynamic_path)
      assert_equal 1, status.exitstatus
      dynamic_report = JSON.parse(out)
      assert_equal "dynamic_blocked", dynamic_report.fetch("status")
      assert_equal false, dynamic_report.fetch("accepted")
      assert_includes dynamic_report.fetch("dynamic_features").map { |entry| entry["name"] }, "public_send"

      mismatch_path = File.join(dir, "mismatch.rb")
      mismatch_rbs = File.join(dir, "mismatch.rbs")
      File.write(mismatch_path, <<~RUBY, encoding: "utf-8")
        module NeutralCLIMismatch
          def self.value(amount)
            "not-an-integer"
          end
        end
      RUBY
      File.write(mismatch_rbs, <<~RBS, encoding: "utf-8")
        module NeutralCLIMismatch
          def self.value: (Integer amount) -> Integer
        end
      RBS
      out, _err, status = cli("analyze", "--input", mismatch_path, "--rbs", mismatch_rbs)
      assert_equal 1, status.exitstatus
      mismatch_report = JSON.parse(out)
      assert_equal "rejected", mismatch_report.fetch("status")
      assert mismatch_report.fetch("rbs_mismatches").any? { |mismatch| mismatch["kind"] == "return_type_mismatch" }

      boundary_path = File.join(dir, "boundary.rb")
      File.write(boundary_path, <<~RUBY, encoding: "utf-8")
        module NeutralCLIBoundary
          def self.now_value
            Time.now
          end
        end
      RUBY
      out, _err, status = cli("classify", "--input", boundary_path)
      assert_equal 1, status.exitstatus
      boundary_report = JSON.parse(out)
      assert_equal "unsupported", boundary_report.fetch("status")
      assert_equal "deterministic_boundary_outside", boundary_report.dig("determinism", "classification")

      out, err, status = cli("coverage")
      assert_equal 0, status.exitstatus, err
      coverage_report = JSON.parse(out)
      assert_equal "measured", coverage_report.fetch("status")
      assert_operator coverage_report.fetch("denominator"), :>, 0
      assert_equal 0, coverage_report.fetch("excluded_count")

      corpus_dir = File.join(dir, "corpus")
      Dir.mkdir(corpus_dir)
      File.write(File.join(corpus_dir, "good.rb"), "module NeutralGood\n  def self.one\n    1\n  end\nend\n", encoding: "utf-8")
      File.write(File.join(corpus_dir, "bad.rb"), "module NeutralBad\n  def self.broken(\nend\n", encoding: "utf-8")
      output_path = File.join(dir, "coverage.json")
      out, err, status = cli("coverage", "--input", corpus_dir, "--output", output_path)
      assert_equal 0, status.exitstatus, err
      assert_empty out
      custom = JSON.parse(File.read(output_path, encoding: "utf-8"))
      assert_equal 2, custom.fetch("denominator")
      assert_equal 1, custom.dig("counts", "supported")
      assert_equal 1, custom.dig("counts", "rejected")
    end
  end

  # ---- Evidence --------------------------------------------------------

  def test_gap_125_evidence_is_honest
    evidence_path = File.join(ROOT, "rails_formal/evidence/gap_125_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))

    assert_equal 125, evidence.fetch("issue_id")
    assert_equal 85, evidence.fetch("parent_issue_id")
    assert_includes %w[not_run verified_locally_pending_clean_checkout_and_independent_review verified], evidence.fetch("status")
    assert_equal V::WORK_IDS.sort, evidence.fetch("work_ids").sort
    V::WORK_IDS.each do |work_id|
      assert_equal work_id, evidence.dig("criteria", work_id, "work_id")
    end
    assert_equal false, evidence.dig("shared_files_modified", "value")

    commands = evidence.fetch("commands")
    refute_empty commands
    commands.each do |command|
      if command.fetch("status") == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end
  end
end
