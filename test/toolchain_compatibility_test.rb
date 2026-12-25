# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "yaml"

# Static compatibility gate for the Ruby/Bundler/Prism/RBS/Lean/Quint matrix.
# It reads the same manifest that reviewers and CI use, and fails when the
# workflow, the lockfile, or a pinned tool drifts without the manifest being
# updated. It intentionally does not install gems or run a matrix job.
class ToolchainCompatibilityTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  MANIFEST = JSON.parse(File.read(File.join(ROOT, "tools/toolchain_compatibility.json"), encoding: "utf-8"))
  WORKFLOW = File.read(File.join(ROOT, ".github/workflows/lean_action_ci.yml"), encoding: "utf-8")

  # CI checks the working tree separately after each frozen install.
  def lockfile
    @lockfile ||= begin
      output, error, status = Open3.capture3("git", "show", "HEAD:rails_example/Gemfile.lock", chdir: ROOT)
      raise "cannot read committed Gemfile.lock: #{error}" unless status.success?

      output
    end
  end

  def test_manifest_has_one_supported_entry_per_matrix_leg
    matrix = workflow_matrix
    supported = MANIFEST.fetch("ruby").select { |entry| entry.fetch("supported") }.map { |entry| entry.fetch("version") }
    assert_equal supported.uniq.sort, supported.sort
    assert_equal supported.sort, matrix.sort
    assert_equal %w[3.2 3.3 3.4 4.0], matrix.map { |version| version.split(".").first(2).join(".") }.sort
    entries = MANIFEST.fetch("ruby").to_h { |entry| [entry.fetch("version"), entry] }
    matrix.each do |version|
      assert entries.key?(version), "matrix leg #{version} has no compatibility entry"
      assert_equal true, entries.fetch(version).fetch("supported"), "matrix leg #{version} is marked unsupported"
      assert entries.fetch(version).key?("rbs"), "matrix leg #{version} does not pin RBS"
      assert entries.fetch(version).key?("prism"), "matrix leg #{version} does not pin Prism"
    end
    refute_includes MANIFEST.fetch("unsupported_ruby"), "3.2", "Ruby 3.2 is part of the supported matrix"
  end

  def test_workflow_installs_the_rbs_pin_for_each_leg
    MANIFEST.fetch("ruby").each do |entry|
      next unless entry.fetch("supported")

      assert_includes WORKFLOW, "gem install rbs --version #{entry.fetch('rbs')}",
                      "workflow must install RBS #{entry.fetch('rbs')} for Ruby #{entry.fetch('version')}"
      assert_includes WORKFLOW, "gem install prism --version #{entry.fetch('prism')}",
                      "workflow must install Prism #{entry.fetch('prism')} for Ruby #{entry.fetch('version')}"
    end
    assert_match(/3\.2\)\s+gem install rbs --version 4\.1\.3/, WORKFLOW,
                 "Ruby 3.2 must use the newest RBS release that supports it")
    assert_includes WORKFLOW, 'ruby tools/check_importer_toolchain.rb "${{ matrix.ruby }}"'
  end

  def test_bundler_pin_and_frozen_working_lock
    pin = MANIFEST.fetch("bundler")
    assert_equal pin, lockfile.split("BUNDLED WITH").last.strip
    assert_includes WORKFLOW, "bundler: '#{pin}'"
    assert_includes WORKFLOW, "BUNDLE_FROZEN=true bundle _#{pin}_ install"
    assert_includes WORKFLOW, "git diff --exit-code HEAD -- Gemfile.lock"
  end

  def test_proof_caches_do_not_fall_back_to_another_input_digest
    refute_match(/^\s*restore-keys:/, WORKFLOW)
  end

  def test_rbs_41_is_used_only_by_ruby_32
    entries = MANIFEST.fetch("ruby")
    rbs41 = entries.select { |entry| entry.fetch("rbs") == "4.1.3" }
    assert_equal ["3.2"], rbs41.map { |entry| entry.fetch("version") }
  end

  def test_lean_and_quint_pins_match_the_manifest
    assert_equal MANIFEST.dig("lean", "toolchain").strip, File.read(File.join(ROOT, "lean-toolchain")).strip
    quint = JSON.parse(File.read(File.join(ROOT, "tools/quint/package.json")))
    assert_equal MANIFEST.dig("quint", "version"), quint.fetch("dependencies").fetch("@informalsystems/quint")
    assert_equal MANIFEST.dig("quint", "node_tar_override"), quint.fetch("overrides").fetch("tar")
    assert_operator Gem::Version.new(quint.fetch("overrides").fetch("tar")), :>=, Gem::Version.new("7.5.13"),
                    "the tar override must stay inside Quint's declared range"
    assert_operator Gem::Version.new(quint.fetch("overrides").fetch("tar")), :<, Gem::Version.new("8.0.0"),
                    "tar 8.x changed the extract() API used by quint veil install"
  end

  def test_lockfile_digest_is_explicit_and_lockfile_is_not_rewritten
    normalized = lockfile.gsub("\r\n", "\n")
    actual = Digest::SHA256.hexdigest(normalized)
    assert_equal MANIFEST.fetch("rails_lockfile_sha256"), actual,
                 "rails_example/Gemfile.lock changed; update the reviewed digest in tools/toolchain_compatibility.json"
    assert_includes lockfile, "x86_64-linux"
    assert_includes lockfile, "arm64-darwin"
    assert_match(/^   ruby 3\.4\./, lockfile)
  end

  def test_cache_action_is_pinned_to_a_supported_release
    old_sha = "0c45773b623bea8c8e75f6c82b208c3cf94ea4f9" # actions/cache v4.0.2
    new_sha = "55cc8345863c7cc4c66a329aec7e433d2d1c52a9" # actions/cache v6.1.0
    refute_includes WORKFLOW, old_sha, "the deprecated actions/cache pin must not return"
    assert_includes WORKFLOW, new_sha
    assert_equal ["actions/cache@#{new_sha}"], cache_steps.map { |_, step| step.fetch("uses") }.uniq
    assert_equal "v6.1.0", MANIFEST.dig("github_actions", "actions/cache")
  end

  def test_level3_fixture_path_is_case_correct_on_linux
    assert_includes WORKFLOW, "Examples/rubycore_level3.rb"
    refute_match(%r{(?<!Examples)/examples/rubycore_level3}, WORKFLOW)
    conversion_test = File.read(File.join(ROOT, "test/test_conversion_report.py"), encoding: "utf-8")
    assert_includes conversion_test, '"Examples" / "rubycore_level3.rb"'
    refute_includes conversion_test, '"examples" / "rubycore_level3.rb"'
  end

  def test_standalone_audit_builds_its_project_imports
    audit = File.read(File.join(ROOT, "scripts/audit_proofs.sh"))
    targets = audit.match(/^lake build --wfail (.+)\nlake env lean test\/verify_proofs\.lean/)[1].split
    imports = File.read(File.join(ROOT, "test/verify_proofs.lean")).scan(/^import (\S+)/).flatten
    assert_empty imports - ["Lean"] - targets
  end

  def test_clean_rails_jobs_build_projection_imports
    assert_match(/lake build --wfail Rails\s+lake env lean test\/verify_proofs\.lean/, WORKFLOW)
    ["rails-formal-end-to-end", "veil-rails-proof"].each do |job|
      steps = WORKFLOW.split("  #{job}:\n", 2).fetch(1).split(/^  \S/, 2).first
      assert_match(/run: lake build --wfail Rails\.QuintAst.*(?:run_rails_formal\.sh|verify_rspec_quint_proofs\.sh)/m, steps)
    end
  end

  def test_veil_cache_key_includes_every_toolchain_pin
    assert_equal 2, WORKFLOW.scan(/(?:key|CACHE_KEY): veil-v3-.*scripts\/verify_veil_inputs\.py/).length
    assert_equal 2, WORKFLOW.scan(/python3 scripts\/verify_veil_inputs\.py\s+quint veil install\s+python3 scripts\/verify_veil_inputs\.py --installed/).length
    assert_includes WORKFLOW, "path: ${{ github.workspace }}/.quint-cache"
    assert_includes WORKFLOW, "hashFiles('lean-toolchain', 'tools/quint/package.json'"
    assert_includes WORKFLOW, "tools/quint/package-lock.json"
    assert_includes WORKFLOW, "QUINT_HOME: ${{ github.workspace }}/.quint-cache"
  end

  def test_cache_keys_bind_each_job_to_its_own_inputs
    veil = %w[tools/quint/package.json tools/quint/package-lock.json scripts/verify_veil_inputs.py]
    required = {
      ["rails-formal-end-to-end", "veil"] => veil,
      ["veil-rails-proof", "veil"] => veil,
      ["rails-formal-end-to-end", "rails-formal"] => veil + %w[rails_example/Gemfile rails_example/Gemfile.lock lakefile.toml lake-manifest.json],
      ["verify", "rubylean"] => %w[vendor/ruby-lean/SOURCE_SNAPSHOT.json vendor/ruby-lean/ruby-lean/lean-toolchain
                                 vendor/ruby-lean/books/lean-toolchain vendor/ruby-lean/ruby-lean/lake-manifest.json
                                 vendor/ruby-lean/books/lake-manifest.json]
    }
    cache_steps.each do |job, step|
      options = step.fetch("with")
      refute options.key?("restore-keys")
      key = options.fetch("key")
      if %w[rails-formal-cache veil-cache].include?(step["id"])
        producer = jobs.fetch(job)
        steps = producer.fetch("steps")
        identity = steps.find { |s| s["id"] == "cache-identity" }
        assert_operator steps.index(identity), :<, steps.index(step)
        assert_equal '${{ steps.cache-identity.outputs.key }}', key
        assert_equal key, producer.dig("outputs", "cache-key")
        assert_equal '${{ steps.cache-identity.outputs.digest }}', producer.dig("outputs", "cache-digest")
        key = identity.fetch("env").fetch("CACHE_KEY")
        label = job == "veil-rails-proof" ? "VEIL" : "RAILS_FORMAL"
        aggregate = jobs.fetch("verification-manifest").fetch("steps").find { |s| s["name"] == "Aggregate required job results" }
        assert_equal key[key.index('${{ hashFiles')..], aggregate.dig("env", "#{label}_INPUTS")
        assert_equal "${{ needs.#{job}.outputs.cache-key }}", aggregate.dig("env", "#{label}_KEY")
        assert_equal "${{ needs.#{job}.outputs.cache-digest }}", aggregate.dig("env", "#{label}_DIGEST")
        line = aggregate.fetch("run").lines.find { |l| l.include?("--cache \"#{job}=") }
        assert_includes line, "key=$#{label}_KEY,"
        assert_includes line, "inputs_sha256=$#{label}_DIGEST,expected_inputs_sha256=$#{label}_INPUTS,"
      end
      match = key.match(/\A([a-z-]+)-v\d+-\$\{\{ runner\.os \}\}-\$\{\{ runner\.arch \}\}-\$\{\{ hashFiles\(([^)]+)\) \}\}\z/)
      refute_nil match, "#{job} cache missing platform or input binding"
      inputs = match[2].scan(/'([^']+)'/).flatten
      pins = required.delete([job, match[1]])
      refute_nil pins, "unrecognized or duplicate cache for #{job}"
      pins += %w[lean-toolchain tools/toolchain_compatibility.json .github/workflows/lean_action_ci.yml]
      assert_empty pins - inputs, "#{job} cache missing pins"
      pins.each { |pin| assert File.file?(File.join(ROOT, pin)), "missing cache input #{pin}" }
    end
    assert_empty required
  end

  private

  def jobs
    @jobs ||= YAML.safe_load(WORKFLOW).fetch("jobs")
  end

  def cache_steps
    jobs.flat_map do |name, job|
      job.fetch("steps").filter_map do |step|
        [name, step] if step.fetch("uses", "").start_with?("actions/cache@")
      end
    end
  end

  def workflow_matrix
    matrix = jobs.fetch("verify").fetch("strategy").fetch("matrix")
    assert_equal ["ruby"], matrix.keys
    matrix.fetch("ruby")
  end
end
