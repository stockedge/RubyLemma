# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"

class ML50SQLiteSharedTest < Minitest::Test
  ROOT = File.expand_path("../test/fixtures/ml50/benchmark", __dir__)
  PROBES = { ruby: [RbConfig.ruby, File.join(ROOT, "sqlite_direct.rb")],
             python: [ENV.fetch("PYTHON_BIN", "python3"), "-I", File.join(ROOT, "sqlite_direct.py")] }.freeze

  def test_shared_sqlite_integer_boundary
    source = File.read(File.join(ROOT, "sqlite-plan.json")).gsub("\r\n", "\n")
    digest = Digest::SHA256.hexdigest(source)
    assert_equal "67c90ab5f87970e354fd0da90836eb5903080eb4fe8d408443f86188b5781ecb", digest
    plan = JSON.parse(source)
    path = File.realpath(ENV.fetch("ML50_SQLITE_LIBRARY"))
    sha = Digest::SHA256.file(path).hexdigest
    request = JSON.generate(sql: plan.fetch("sql"), inputs: plan.fetch("cases").map { |c| c.fetch("input") })
    expected = plan.fetch("cases").map { |c| c.fetch("expected") }
    unknown = mismatches = 0
    observations = PROBES.transform_values do |cmd|
      out, err, status = Open3.capture3(*cmd, path, stdin_data: request)
      raise "exit #{status.exitstatus}: #{err.lines.first.to_s.strip}" unless status.success?
      data = JSON.parse(out)
      raise "unexpected loaded DLL" unless data.fetch("loaded_sha256") == sha
      results = data.fetch("results")
      raise "incomplete observations" unless results.is_a?(Array) && results.size == expected.size
      mismatches += expected.zip(results).count { |a, b| !a.eql?(b) }
      data
    rescue StandardError => e
      unknown += expected.size
      { blocked: e.message }
    end
    unchanged = Digest::SHA256.file(path).hexdigest == sha
    unknown = 4 unless unchanged
    if (output = ENV["ML50_SQLITE_SHARED_REPORT"])
      report = { plan_sha256: digest, independent_holdout: false, denominator: 4,
                 library_sha256: sha, unchanged: unchanged, unknown: unknown, mismatches: mismatches,
                 request: JSON.parse(request), observations: observations }
      File.open(output, "wbx") { |f| f.write(JSON.generate(report)) }
    end
    assert_equal 0, unknown, observations.inspect
    assert_equal 0, mismatches, observations.inspect
  end

  def test_missing_library_cannot_fall_back_to_system_sqlite
    PROBES.each_value do |cmd|
      out, err, status = Open3.capture3(*cmd, File.join(ROOT, "missing.sqlite"), stdin_data: "{}")
      refute status.success?
      assert_empty out
      assert_includes err, "missing.sqlite"
    end
  end
end
