# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "fileutils"
require "json"
require "tmpdir"
require "rbconfig"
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

  def test_rails_observation_binds_database_effects_to_extracted_rules_and_spans
    observed = run_rails_probe
    result = C.validate_rails_observation(R::FIX, @manifest, observed, R::EXPECTED)
    assert_equal({ rails_observations: 4, bound_rules: 5 }, result)

    controller = File.read(File.join(R::FIX, "rails_app/app/controllers/leave_requests_controller.rb"))
    no_persistence = controller.sub("request_record.approve!", "# persistence omitted")
    refute_equal controller, no_persistence
    broken_observation = run_rails_probe(controller_source: no_persistence)
    expected_approval = R::EXPECTED.fetch("rails").first
    broken_approval = broken_observation.fetch("rails").first
    assert_equal expected_approval[1..2], broken_approval[1..2]
    refute_equal expected_approval[3], broken_approval[3]
    assert_match(/observation mismatch/, assert_raises(RuntimeError) {
      C.validate_rails_observation(R::FIX, @manifest, broken_observation, R::EXPECTED)
    }.message)

    mutated = Marshal.load(Marshal.dump(observed))
    mutated["rails"][0][3] = false
    assert_match(/observation mismatch/, assert_raises(RuntimeError) {
      C.validate_rails_observation(R::FIX, @manifest, mutated, R::EXPECTED)
    }.message)

    changed = Marshal.load(Marshal.dump(@manifest))
    candidate = changed.fetch("candidates").find { |item| item.dig("span", "path") == "rails_app/app/models/leave_request.rb" }
    candidate["span"]["line_sha256"] = "0" * 64
    assert_match(/source span drift/, assert_raises(RuntimeError) {
      C.validate_rails_observation(R::FIX, changed, observed, R::EXPECTED)
    }.message)

    duplicate = Marshal.load(Marshal.dump(@manifest))
    duplicate.fetch("candidates") << Marshal.load(Marshal.dump(candidate)).tap do |copy|
      copy.dig("span")["line_sha256"] = candidate.dig("span", "line_sha256")
    end
    assert_match(/unique extracted rule/, assert_raises(RuntimeError) {
      C.validate_rails_observation(R::FIX, duplicate, observed, R::EXPECTED)
    }.message)
  end

  private

  def run_rails_probe(controller_source: nil)
    Dir.mktmpdir("ml50-rails-probe") do |dir|
      app = File.join(dir, "rails_app")
      FileUtils.cp_r(File.join(R::FIX, "rails_app"), app)
      FileUtils.cp(File.join(R::H, "rails.rb"), File.join(app, "probe.rb"))
      if controller_source
        File.write(File.join(app, "app/controllers/leave_requests_controller.rb"), controller_source)
      end
      env = { "BUNDLE_GEMFILE" => File.join(app, "Gemfile"), "BUNDLE_FROZEN" => "true", "RAILS_ENV" => "test" }
      stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, "-rbundler/setup", "probe.rb", chdir: app)
      assert status.success?, "Rails probe failed: #{stderr}\n#{stdout}"
      { "rails" => stdout.lines.map { |line| JSON.parse(line) } }
    end
  end
end
