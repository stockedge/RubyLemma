# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_rspec_extraction"

class CapRspecExtractionTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  CLI = File.join(REPO_ROOT, "tools", "cap_rspec_extraction.rb")

  UNKNOWN_KEYS = {
    "arbitrary_rspec_dsl_metaprogramming" => "unknown",
    "open_world_monkey_patching" => "unknown",
    "extraction_faithfulness_all_ruby" => "unknown"
  }.freeze

  MAIN_SPEC = <<~RUBY
    RSpec.describe "outer" do
      let(:x) { 10 }
      subject { 7 }

      context "inner" do
        let(:x) { 20 }

        it "checks subject" do
          expect(subject).to eq(7)
        end

        it "checks let override" do
          expect(x).to eq(20)
        end

        it "checks negated equality" do
          expect(x).not_to eq(10)
        end

        it "checks inclusive between" do
          expect(x).to be_between(10, 30)
        end

        it "checks exclusive between" do
          expect(x).to be_between(10, 30).exclusive
        end

        it "checks include" do
          expect([1, 2, 3]).to include(2)
        end

        it "checks compound and or" do
          expect(x).to eq(20).and be_between(1, 30).or eq(99)
        end

        it "checks raise error" do
          expect { raise ArgumentError }.to raise_error(ArgumentError)
        end
      end
    end
  RUBY

  def with_spec(source)
    Dir.mktmpdir("cap-rspec-w173") do |dir|
      spec = File.join(dir, "cap_spec.rb")
      out = File.join(dir, "out")
      File.write(spec, source, encoding: "UTF-8")
      yield spec, out, dir
    end
  end

  def assert_unknown_boundaries(report)
    UNKNOWN_KEYS.each do |key, value|
      assert_equal value, report[key], "missing top-level explicit unknown #{key}"
      assert_equal value, report.dig("explicit_unknown", key), "missing nested explicit unknown #{key}"
    end
  end

  def test_prism_extraction_and_real_rspec_trace_correspondence
    with_spec(MAIN_SPEC) do |spec, out, _dir|
      extraction = RailsFormal::CapRspecExtraction.extract_file(spec)
      assert_equal "extracted", extraction["status"]
      assert_equal 8, extraction["specs"].length
      assert_unknown_boundaries(extraction)

      report = RailsFormal::CapRspecExtraction.analyze(spec, out)
      assert_equal "proved", report["status"], report["reasons"].inspect
      assert_equal "verified", report.dig("correspondence", "status")
      assert_equal true, report.dig("correspondence", "strict_one_to_one")
      assert_equal 8, report.dig("correspondence", "ast_count")
      assert_equal 8, report.dig("correspondence", "runtime_count")
      assert_unknown_boundaries(report)

      runtime = report.fetch("runtime")
      assert_equal "completed", runtime["status"]
      assert_equal 0, runtime["exit_code"]
      assert_equal true, runtime["clean_subprocess"]
      assert_equal "CapRspecTraceFormatter", runtime["formatter"]
      assert_match(/\A3\.13\./, runtime["rspec_core_version"])
      assert_equal "3.13.6", runtime["rspec_expectations_version"]
      assert_equal 8, runtime["events"].length
      assert runtime["events"].all? { |event| event["status"] == "passed" && event["verdict"] == true }

      specs = report.fetch("specs")
      assert_equal [0, 1, 2, 3, 4, 5, 6, 7], specs.map { |s| s["id"] }
      assert specs.all? { |s| s["scope"] == ["outer", "inner"] }
      assert_equal [20, 20, 20, 20, [1, 2, 3], 20, "ArgumentError"], specs.map { |s| s.dig("actual", "value") }.values_at(1, 2, 3, 4, 5, 6, 7)
      assert_equal "eq", specs[2].dig("matcher", "kind")
      assert_equal "not_to", specs[2]["polarity"]
      assert_equal "notTo", specs[2]["lean_polarity"]
      assert_equal false, specs[4].dig("matcher", "inclusive")
      assert_equal "include", specs[5].dig("matcher", "kind")
      assert_equal "and", specs[6].dig("matcher", "kind")
      assert_equal "or", specs[6].dig("matcher", "right", "kind")
      assert_equal "raise_error", specs[7].dig("matcher", "kind")
      assert specs.all? { |s| s["spec_verdict"] == true }

      assert_equal "proved", report.dig("certificate", "status")
      certificate_path = File.join(out, "certificate.lean")
      assert File.file?(certificate_path)
      assert File.file?(File.join(out, "report.json"))
      verified = RailsFormal::CapRspecExtraction.verify_certificate(
        certificate_path,
        expected_sha256: report.dig("certificate", "sha256")
      )
      assert_equal "proved", verified["status"], verified["diagnostic"].to_s
    end
  end

  def test_dynamic_metaprogramming_and_unmodeled_matchers_fail_closed
    cases = {
      "dynamic_send" => [<<~RUBY, "dynamic_construct"],
        RSpec.describe "dynamic" do
          it "uses send" do
            expect(send(:foo)).to eq(1)
          end
        end
      RUBY
      "dynamic_eval" => [<<~RUBY, "dynamic_construct"],
        RSpec.describe "dynamic" do
          it "uses eval" do
            expect(eval("1")).to eq(1)
          end
        end
      RUBY
      "shared_examples" => [<<~RUBY, "dynamic_construct"],
        RSpec.describe "shared" do
          shared_examples "things" do
            it "x" do
              expect(1).to eq(1)
            end
          end
          it_behaves_like "things"
        end
      RUBY
      "unmodeled_matcher" => [<<~RUBY, "unmodeled_matcher:satisfy"],
        RSpec.describe "unsupported" do
          it "uses satisfy" do
            expect(1).to satisfy { |value| value == 1 }
          end
        end
      RUBY
    }

    cases.each do |name, (source, expected_reason)|
      with_spec(source) do |spec, out, _dir|
        report = RailsFormal::CapRspecExtraction.analyze(spec, out)
        assert_equal "unknown", report["status"], "#{name} must fail closed"
        assert_includes report["reasons"].join(" "), expected_reason, "#{name} reason"
        refute_equal true, report.dig("correspondence", "strict_one_to_one")
        refute_equal "proved", report.dig("certificate", "status")
        assert_unknown_boundaries(report)
      end
    end
  end

  def test_tampered_certificate_is_rejected
    with_spec(<<~RUBY) do |spec, out, _dir|
      RSpec.describe "simple" do
        let(:value) { 4 }
        it "equals four" do
          expect(value).to eq(4)
        end

        it "negates five" do
          expect(value).not_to eq(5)
        end
      end
    RUBY
      report = RailsFormal::CapRspecExtraction.analyze(spec, out)
      assert_equal "proved", report["status"]
      certificate_path = File.join(out, "certificate.lean")
      original = File.read(certificate_path, encoding: "UTF-8")
      assert_equal "proved", RailsFormal::CapRspecExtraction.verify_certificate(certificate_path)["status"]

      tampered = original.sub("verdict := true", "verdict := false")
      refute_equal original, tampered
      File.write(certificate_path, tampered, encoding: "UTF-8")

      rejected = RailsFormal::CapRspecExtraction.verify_certificate(certificate_path)
      assert_equal "unknown", rejected["status"]
      refute_nil rejected["diagnostic"]

      digest_rejected = RailsFormal::CapRspecExtraction.verify_certificate(
        certificate_path,
        expected_sha256: report.dig("certificate", "sha256")
      )
      assert_equal "unknown", digest_rejected["status"]
      assert_equal "certificate_sha256_mismatch", digest_rejected["reason"]
    end
  end

  def test_cli_exit_codes_for_proved_unknown_and_bad_arguments
    with_spec(MAIN_SPEC) do |spec, out, _dir|
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, CLI, spec, out)
      assert_equal 0, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "proved", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_unknown_boundaries(report)
      assert File.file?(File.join(out, "report.json"))
    end

    with_spec(<<~RUBY) do |spec, out, _dir|
      RSpec.describe "unsupported" do
        it "uses satisfy" do
          expect(1).to satisfy { |v| v == 1 }
        end
      end
    RUBY
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, CLI, spec, out)
      assert_equal 1, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "unknown", report["status"]
      assert_unknown_boundaries(report)
    end

    with_spec(<<~RUBY) do |spec, out, _dir|
      RSpec.describe "failing" do
        it "does not match runtime" do
          expect(1).to eq(2)
        end
      end
    RUBY
      stdout, _stderr, status = Open3.capture3(RbConfig.ruby, CLI, spec, out)
      assert_equal 1, status.exitstatus
      report = JSON.parse(stdout)
      assert_equal "unknown", report["status"]
      assert_includes report["reasons"].join(" "), "rspec_exit_nonzero"
    end

    _out, err, status = Open3.capture3(RbConfig.ruby, CLI)
    assert_equal 2, status.exitstatus
    refute_empty err

    _out2, _err2, status2 = Open3.capture3(RbConfig.ruby, CLI, "missing_spec.rb", "out")
    assert_equal 2, status2.exitstatus

    _out3, _err3, status3 = Open3.capture3(RbConfig.ruby, CLI, "a", "b", "c")
    assert_equal 2, status3.exitstatus
  end
end
