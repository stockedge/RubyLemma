# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_frameworks"

class ML50FrameworksTest < Minitest::Test
  R = ML50::FrameworkReplay
  C = ML50::FrameworkCoverage

  def setup
    @pinned = JSON.parse(File.read(File.join(R::H, "reviewed.json")))
    @manifest = ML50::Extraction.extract(root: R::FIX, commit: "0" * 40)
  end

  def test_denominators_are_independent
    counts = C.validate(R::FIX, @manifest, @pinned)
    assert_equal 19, counts[:source_files]
    assert_equal 23, counts[:expected_rules]
    assert_equal 8, counts[:endpoints]
    @manifest.fetch("candidates").pop
    assert_match(/rule coverage/, assert_raises(RuntimeError) { C.validate(R::FIX, @manifest, @pinned) }.message)
    @manifest["inventory"]["sources"].pop
    assert_match(/inventory mismatch/, assert_raises(RuntimeError) { C.validate(R::FIX, @manifest, @pinned) }.message)
  end

  def test_changes_outside_extracted_lines_require_new_review
    Dir.mktmpdir do |dir|
      FileUtils.cp_r(File.join(R::FIX, "."), dir)
      assert_equal @pinned, C.inventory(dir)
      { "node_app/server.js" => "app.use(unmodeled);",
        "rails_app/app/models/leave_request.rb" => "before_save :normalize",
        "spring_app/src/main/java/com/example/leave/LeavePolicy.java" => "JdbcTemplate",
        "django_app/requirements.txt" => "unexpected==1.0",
        "fastapi_app/app/main.py" => "register_unmodeled_dependency()",
        "go_app/go.mod" => "require example.invalid/unknown v1.0.0",
        "aspnet_app/Program.cs" => "builder.Services.AddUnknown();" }.each do |path, extra|
        file = File.join(dir, path)
        original = File.binread(file)
        File.binwrite(file, original + "\n#{extra}\n")
        changed = ML50::Extraction.extract(root: dir, commit: "0" * 40)
        error = assert_raises(RuntimeError) { C.validate(dir, changed, @pinned) }
        assert_match(/unreviewed/, error.message)
        File.binwrite(file, original)
      end
    end
  end
end
