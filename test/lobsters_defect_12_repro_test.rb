# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/lobsters_defect_12_repro"

class LobstersDefect12ReproTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  R = RailsFormal::LobstersDefect12Repro

  def test_no_hardcoded_before_or_after_source_constants
    refute R.const_defined?(:BEFORE_SOURCE), "must load real upstream source file, not hardcoded BEFORE_SOURCE"
    refute R.const_defined?(:AFTER_SOURCE), "must load real upstream source file, not synthesized AFTER_SOURCE"
  end

  def test_verifies_upstream_provenance_schema_and_reproduces_lobsters_defect_12
    ev = R.execute_and_build_evidence(repo_root: ROOT)
    assert_equal "ConfirmedDefect", ev["classification"], ev["classification_conditions"].inspect
    assert_equal true, ev["reproduced_before_and_resolved_after"]
    assert_equal "known_historical_defect_reproduction", ev["reproduction_accounting_bucket"]
    assert_equal false, ev["counted_as_unknown_auto_discovery"]

    # Verified upstream facts (BSD-3-Clause, SQLite, ActiveRecord 8.1.4.1, exact blob SHAs)
    assert_equal "BSD-3-Clause", ev.dig("source_provenance", "license_spdx")
    assert_equal true, ev.dig("source_provenance", "license_preserved")
    assert_equal true, ev.dig("source_provenance", "source_authenticity_verified")
    assert_equal "SQLite", ev.dig("environment_comparison", "upstream_production_db")
    assert_equal "8.1.4.1", ev.dig("environment_comparison", "upstream_activerecord_version")
    assert_equal true, ev.dig("environment_comparison", "upstream_schema_matched")

    # Minimal counterexample on exact upstream keystores schema (id PK, unique key, nullable bigint value)
    ce = ev["minimal_counterexample"]
    assert_equal 0, ce["initial_value"]
    assert_equal 0, ce["amount"]
    assert_equal 0, ce["expected"]
    assert_equal 1, ce["actual_returned"]
    assert_equal 1, ce["actual_persisted"]
    assert_equal 0, ev.dig("after_fix", "violation_count")
  end

  # Negative 1: Tampering with upstream source file breaks git_blob_sha/sha256 -> NEVER ConfirmedDefect
  def test_negative_tampered_upstream_source_rejected
    Dir.mktmpdir("tamper-upstream") do |dir|
      FileUtils.cp_r(Dir.glob(File.join(R::DEFAULT_UPSTREAM_DIR, "*")), dir)
      before_file = File.join(dir, "keystore_before.rb")
      File.write(before_file, File.read(before_file) + "\n# tampered\n")

      ev = R.execute_and_build_evidence(repo_root: ROOT, upstream_dir: dir, input_pairs: [[0, 1], [0, 0]])
      assert_equal "SourceAuthenticityFailed", ev["classification"]
      assert_equal false, ev.dig("source_provenance", "source_authenticity_verified")
      assert_equal false, ev["reproduced_before_and_resolved_after"]
    end
  end

  # Negative 2: Empty input set or missing independent spec -> NEVER ConfirmedDefect
  def test_negative_empty_inputs_and_missing_spec_never_confirm_defect
    ev_empty = R.execute_and_build_evidence(repo_root: ROOT, input_pairs: [])
    assert_equal "Unverified", ev_empty["classification"]

    ev_nospec = R.execute_and_build_evidence(repo_root: ROOT, input_pairs: [[0, 1], [0, 0]], independent_spec: nil)
    assert_equal "Unverified", ev_nospec["classification"]
  end
end
