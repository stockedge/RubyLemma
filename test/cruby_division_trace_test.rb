# frozen_string_literal: true

require "json"
require "fileutils"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/cruby_division_trace"

class CrubyDivisionTraceTest < Minitest::Test
  Trace = RailsFormal::CrubyDivisionTrace
  MANIFEST = File.expand_path("../rails_formal/assurance/cruby_4_0_10_division_trace.json", __dir__)

  def manifest
    JSON.parse(File.read(MANIFEST, encoding: "utf-8"))
  end

  def test_pinned_source_inventory_and_scope_are_valid
    assert_empty Trace.validate_manifest(manifest)
  end

  def test_native_cruby_4010_exposes_opt_div_and_floor_division_results
    ruby_bin = ENV.fetch("RUBY4_BIN", "ruby")
    observation = Trace.probe(ruby_bin)
    assert_equal true, observation.fetch("opcode_present")
    assert_equal "4.0.10", observation.fetch("ruby_version")
    assert_equal Trace::RUNTIME_REVISION, observation.fetch("ruby_revision")
    assert Trace.validate_observation(observation), observation.inspect
  end

  def test_extracted_official_source_tree_recheck_and_modified_copy_negative
    source_root = ENV["CRUBY_SOURCE_ROOT"]
    skip "set CRUBY_SOURCE_ROOT to an extracted official v4.0.10 source tree" unless source_root
    assert_empty Trace.validate_source_tree(source_root)

    Dir.mktmpdir("cruby-4.0.10-tampered-") do |copy_root|
      Trace::FILES.each_key do |relative|
        destination = File.join(copy_root, relative)
        FileUtils.mkdir_p(File.dirname(destination))
        File.binwrite(destination, File.binread(File.join(source_root, relative)))
      end
      changed_path = File.join(copy_root, "numeric.c")
      File.open(changed_path, "ab") { |file| file.write("\n/* altered */\n") }
      assert_includes Trace.validate_source_tree(copy_root), "numeric.c SHA256 differs from the pinned source"
    end
  end

  def test_changed_source_hash_is_rejected
    changed = manifest
    changed.fetch("source").fetch("files").first["sha256"] = "0" * 64
    assert_includes Trace.validate_manifest(changed), "source file entries differ from the pinned inventory"
  end

  def test_changed_native_result_is_rejected
    changed = manifest
    changed.fetch("native_observations").first["value"] = -1
    assert Trace.validate_manifest(changed).any? { |error| error.include?("native observations") }
  end

  def test_missing_opcode_or_changed_observation_is_rejected
    observation = Trace.probe(ENV.fetch("RUBY4_BIN", "ruby"))
    refute Trace.validate_observation(observation.merge("opcode_present" => false))
    refute Trace.validate_observation(observation.merge("ruby_revision" => "0" * 40))
    rows = observation.fetch("observations").map(&:dup)
    rows.first["value"] = -1
    refute Trace.validate_observation(observation.merge("observations" => rows))
  end
end
