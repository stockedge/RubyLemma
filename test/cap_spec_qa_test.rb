# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "digest"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/cap_spec_qa"
require_relative "../lib/rails_formal/gen_audit"

class CapSpecQATest < Minitest::Test
  BOUNDARIES = {
    "unmodeled_side_effects" => "unknown",
    "unapproved_normative_decisions" => "unknown",
    "natural_language_freeform_qa" => "unknown"
  }.freeze

  SOURCE_TEXT = "def approved?(amount); amount >= 0 && amount <= 100_000; end"
  SPEC_TEXT = "0 <= amount <= 100000 JPY (human approved)"

  def sha256(text)
    Digest::SHA256.hexdigest(text)
  end

  def approval_bundle
    {
      "schema_version" => 1,
      "source_sha256" => sha256(SOURCE_TEXT),
      "spec_sha256" => sha256(SPEC_TEXT),
      "covered_observed_targets" => ["approval_decision"],
      "out_of_scope" => ["notification_count", "notification_sent_after_approval", "email_delivery"],
      "candidates" => [
        { "id" => "closed_0_100000", "expr" => "0 <= amount && amount <= 100000" }
      ],
      "base_policy" => "0 <= amount && amount <= 100000",
      "head_policy" => "0 <= amount && amount < 100000",
      "proof_status" => "proved",
      "normative_approved" => true,
      "has_normative_requirement" => true
    }
  end

  def assert_boundaries(report)
    BOUNDARIES.each do |key, value|
      assert_equal value, report[key], "expected #{key} to always be unknown: #{report.inspect}"
    end
  end

  def test_readme_approval_questions_and_out_of_scope_refusal
    engine = RailsFormal::CapSpecQA::Engine.new(approval_bundle)

    [50_000, 100_000].each do |amount|
      report = engine.answer("kind" => "approvalAmount", "observed_target" => "approval_decision", "input" => amount)
      assert_equal "answerable", report["status"], report.inspect
      assert_equal true, report["answer"]
      assert_equal true, report["answerable"]
      assert_boundaries(report)
    end

    denied = engine.answer("kind" => "approvalAmount", "observed_target" => "approval_decision", "input" => 100_001)
    assert_equal "answerable", denied["status"], denied.inspect
    assert_equal false, denied["answer"]
    assert_boundaries(denied)

    effect = engine.answer(
      "kind" => "outOfScopeEffect",
      "observed_target" => "notification_sent_after_approval",
      "input" => 50_000
    )
    assert_equal "unsupported", effect["status"], effect.inspect
    assert_nil effect["answer"]
    refute effect["answerable"]
    assert_boundaries(effect)

    legacy_effect = engine.answer(
      "observed_target" => "notification_count",
      "question_kind" => "current_implementation",
      "input" => 50_000
    )
    assert_equal "unsupported", legacy_effect["status"], legacy_effect.inspect
    refute legacy_effect["answerable"]
    assert_boundaries(legacy_effect)

    changed = engine.answer("kind" => "prDiffBoundary", "observed_target" => "approval_decision", "input" => 100_000)
    assert_equal "answerable", changed["status"], changed.inspect
    assert_equal({ "base" => true, "head" => false, "changed" => true }, changed["answer"])
    assert_boundaries(changed)

    unchanged_low = engine.answer("kind" => "prDiffBoundary", "input" => 50_000)
    assert_equal({ "base" => true, "head" => true, "changed" => false }, unchanged_low["answer"])

    unchanged_high = engine.answer("kind" => "prDiffBoundary", "input" => 100_001)
    assert_equal({ "base" => false, "head" => false, "changed" => false }, unchanged_high["answer"])
    assert_boundaries(unchanged_low)
    assert_boundaries(unchanged_high)
  end

  def test_sha256_digest_tamper_invalidation
    engine = RailsFormal::CapSpecQA::Engine.new(approval_bundle)
    query = { "kind" => "approvalAmount", "observed_target" => "approval_decision", "input" => 50_000 }

    tampered_source = engine.answer(
      query,
      current_digests: {
        "source_sha256" => sha256("#{SOURCE_TEXT} # tampered"),
        "spec_sha256" => sha256(SPEC_TEXT)
      }
    )
    assert_equal "evidence_stale", tampered_source["status"], tampered_source.inspect
    assert_nil tampered_source["answer"]
    refute tampered_source["answerable"]
    refute tampered_source["evidence_fresh"]
    assert_boundaries(tampered_source)

    tampered_spec = engine.answer(
      query.merge(
        "current_digests" => {
          "source_sha256" => sha256(SOURCE_TEXT),
          "spec_sha256" => sha256("#{SPEC_TEXT} (changed)")
        }
      )
    )
    assert_equal "evidence_stale", tampered_spec["status"], tampered_spec.inspect
    refute tampered_spec["answerable"]
    assert_boundaries(tampered_spec)

    stale_effect = engine.answer(
      "kind" => "outOfScopeEffect",
      "observed_target" => "notification_sent_after_approval",
      "input" => 50_000,
      "current_digests" => {
        "source_sha256" => "0" * 64,
        "spec_sha256" => sha256(SPEC_TEXT)
      }
    )
    assert_equal "evidence_stale", stale_effect["status"], stale_effect.inspect
    refute stale_effect["answerable"]
    assert_boundaries(stale_effect)
  end

  def test_multihop_contract_graph_and_cycle_rejection
    bundle = approval_bundle.merge(
      "contract_graph" => {
        "nodes" => [
          {
            "id" => "tierFromAmount",
            "expr" => "if amount < 0 then 0 else if amount <= 100000 then 1 else 2",
            "next" => "approvalForTier",
            "proved" => true,
            "acyclic" => true,
            "source_sha256" => sha256("tier"),
            "spec_sha256" => sha256("tier_spec")
          },
          {
            "id" => "approvalForTier",
            "expr" => "tier == 1",
            "proved" => true,
            "acyclic" => true,
            "source_sha256" => sha256("approval"),
            "spec_sha256" => sha256("approval_spec")
          }
        ]
      }
    )
    engine = RailsFormal::CapSpecQA::Engine.new(bundle)

    yes = engine.answer("kind" => "multiHopChain", "start" => "tierFromAmount", "input" => 50_000)
    assert_equal "answerable", yes["status"], yes.inspect
    assert_equal true, yes["answer"]
    assert_equal ["tierFromAmount", "approvalForTier"], yes.dig("contract_graph", "path")
    assert_boundaries(yes)

    no = engine.answer("kind" => "multiHopChain", "start" => "tierFromAmount", "input" => 100_001)
    assert_equal "answerable", no["status"], no.inspect
    assert_equal false, no["answer"]
    assert_boundaries(no)

    cyclic_bundle = approval_bundle.merge(
      "contract_graph" => {
        "nodes" => [
          { "id" => "tierFromAmount", "expr" => "amount", "next" => "approvalForTier", "proved" => true },
          { "id" => "approvalForTier", "expr" => "x", "next" => "tierFromAmount", "proved" => true }
        ]
      }
    )
    cyclic = RailsFormal::CapSpecQA::Engine.new(cyclic_bundle).answer(
      "kind" => "multiHopChain", "start" => "tierFromAmount", "input" => 50_000
    )
    assert_equal "unknown", cyclic["status"], cyclic.inspect
    assert_equal "cycle_detected", cyclic["reason"]
    refute cyclic["answerable"]
    assert_boundaries(cyclic)
  end

  def test_underspecified_refusal_and_unapproved_normative_refusal
    bundle = approval_bundle.merge(
      "candidates" => [
        { "id" => "A", "expr" => "(price * (100 - rate)) / 100" },
        { "id" => "B", "expr" => "price - (price * rate) / 100" }
      ],
      "candidates_by_target" => {
        "discounted_price" => [
          { "id" => "A", "expr" => "(price * (100 - rate)) / 100" },
          { "id" => "B", "expr" => "price - (price * rate) / 100" }
        ]
      }
    )
    engine = RailsFormal::CapSpecQA::Engine.new(bundle)
    ambiguous = engine.answer(
      "kind" => "underspecifiedQuery",
      "observed_target" => "discounted_price",
      "input" => { "price" => 101, "rate" => 10 }
    )
    assert_equal "underspecified", ambiguous["status"], ambiguous.inspect
    assert_nil ambiguous["answer"]
    refute ambiguous["answerable"]
    assert_equal true, ambiguous["candidate_results"].any? { |row| row["value"] == 90 }
    assert_equal true, ambiguous["candidate_results"].any? { |row| row["value"] == 91 }
    assert_boundaries(ambiguous)

    approval_ambiguous_bundle = approval_bundle.merge(
      "candidates" => [
        { "id" => "inclusive", "expr" => "amount <= 100000" },
        { "id" => "exclusive", "expr" => "amount < 100000" }
      ]
    )
    approval_ambiguous = RailsFormal::CapSpecQA::Engine.new(approval_ambiguous_bundle).answer(
      "kind" => "approvalAmount", "observed_target" => "approval_decision", "input" => 100_000
    )
    assert_equal "underspecified", approval_ambiguous["status"], approval_ambiguous.inspect
    refute approval_ambiguous["answerable"]
    assert_boundaries(approval_ambiguous)

    unapproved = RailsFormal::CapSpecQA::Engine.new(
      approval_bundle.merge("normative_approved" => false)
    ).answer("kind" => "approvalAmount", "observed_target" => "approval_decision", "input" => 50_000)
    assert_equal "unknown", unapproved["status"], unapproved.inspect
    assert_nil unapproved["answer"]
    refute unapproved["answerable"]
    assert_boundaries(unapproved)
  end

  def test_certificate_verification_and_tampered_certificate_rejection
    engine = RailsFormal::CapSpecQA::Engine.new(approval_bundle)
    Dir.mktmpdir do |dir|
      report = engine.run(
        { "kind" => "approvalAmount", "observed_target" => "approval_decision", "input" => 50_000 },
        dir
      )
      assert_equal "answerable", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_boundaries(report)
      path = File.join(dir, report.dig("certificate", "file"))
      assert File.exist?(path)
      original = File.binread(path)
      assert_includes original, "theorem capSpecQaCertificate"
      tampered = original.sub("answerQA certQuery certActual = .answerable true",
                              "answerQA certQuery certActual = .answerable false")
      refute_equal original, tampered
      verdict = RailsFormal::CapSpecQA.verify_certificate(dir, "tampered_certificate.lean", tampered)
      assert_equal "unknown", verdict["status"], verdict.inspect
    end
  end

  def test_cli_exit_codes_and_report
    tool = File.expand_path("../tools/cap_spec_qa.rb", __dir__)
    ruby = RbConfig.ruby
    Dir.mktmpdir do |dir|
      bundle_path = File.join(dir, "bundle.json")
      query_path = File.join(dir, "query.json")
      File.write(bundle_path, JSON.generate(approval_bundle))
      File.write(query_path, JSON.generate(
        "kind" => "approvalAmount",
        "observed_target" => "approval_decision",
        "input" => 50_000
      ))
      out_dir = File.join(dir, "out")
      _out, err, status = Open3.capture3(ruby, tool, bundle_path, query_path, out_dir)
      assert_equal 0, status.exitstatus, err
      report = JSON.parse(File.read(File.join(out_dir, "report.json")))
      assert_equal "answerable", report["status"]
      assert_equal true, report["answer"]
      assert_equal "proved", report.dig("certificate", "status")
      assert File.exist?(File.join(out_dir, "cap_spec_qa_certificate.lean"))
      assert_boundaries(report)

      stale_path = File.join(dir, "stale.json")
      File.write(stale_path, JSON.generate(
        "kind" => "approvalAmount",
        "observed_target" => "approval_decision",
        "input" => 50_000,
        "current_digests" => {
          "source_sha256" => sha256("tampered source"),
          "spec_sha256" => sha256(SPEC_TEXT)
        }
      ))
      stale_out = File.join(dir, "stale_out")
      _out, err, status = Open3.capture3(ruby, tool, bundle_path, stale_path, stale_out)
      assert_equal 0, status.exitstatus, err
      stale_report = JSON.parse(File.read(File.join(stale_out, "report.json")))
      assert_equal "evidence_stale", stale_report["status"]
      assert_equal "proved", stale_report.dig("certificate", "status")
      assert_boundaries(stale_report)

      _out, _err, bad_args = Open3.capture3(ruby, tool, bundle_path, query_path)
      assert_equal 2, bad_args.exitstatus

      malformed = File.join(dir, "malformed.json")
      File.write(malformed, "{not json")
      _out, _err, malformed_status = Open3.capture3(ruby, tool, malformed, query_path, File.join(dir, "bad"))
      assert_equal 2, malformed_status.exitstatus

      missing_digest_bundle = File.join(dir, "missing_digest.json")
      File.write(missing_digest_bundle, JSON.generate("covered_observed_targets" => ["approval_decision"]))
      _out, _err, invalid_status = Open3.capture3(
        ruby, tool, missing_digest_bundle, query_path, File.join(dir, "invalid")
      )
      assert_equal 2, invalid_status.exitstatus

      blocking_file = File.join(dir, "not_a_directory")
      File.write(blocking_file, "blocking")
      _out, err, error_status = Open3.capture3(ruby, tool, bundle_path, query_path, blocking_file)
      assert_equal 1, error_status.exitstatus, err
    end
  end
end
