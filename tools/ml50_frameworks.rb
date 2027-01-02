# frozen_string_literal: true

require "fileutils"
require "tmpdir"
require_relative "../lib/ml50/framework_coverage"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class FrameworkReplay
    ROOT = File.expand_path("..", __dir__)
    FIX = File.join(ROOT, "test/fixtures/ml50/extraction/neutral_repo")
    H = File.join(ROOT, "test/fixtures/ml50/frameworks")
    FILES = %w[lib/ml50/extraction.rb lib/ml50/framework_coverage.rb lib/ml50/sdk/process_runner.rb
               tools/ml50_frameworks.rb test/ml50_extraction_test.rb test/ml50_frameworks_test.rb
               .github/workflows/ml50-frameworks.yml].freeze
    EXPECTED = {
      "rails" => [[1, 200, true, true], [11, 403, false, false], [0, "validation", false, false], ["index", 200, true]],
      "django" => [[1, 200, true], [0, 422, false]],
      "fastapi" => [[1, 200, true], [0, 422, false], ["bad", 422, false]],
      "node" => [[1, 200, true], [0, 422, false], ["bad", 400, false]],
      "go" => [[1, 200, true], [0, 422, false], ["bad", 400, false]],
      "spring" => [[1, 200, true], [0, 400, false], [11, 403, false]],
      "aspnet" => [[1, 200, true], [0, 400, false], [366, 400, false]]
    }.freeze

    def initialize
      @cache = File.expand_path(ENV.fetch("ML50_FRAMEWORK_CACHE", ".lake/fw106"), ROOT)
      @py = File.join(@cache, Gem.win_platform? ? "py/Scripts/python.exe" : "py/bin/python")
      @ruby = ENV.fetch("ML50_RAILS_RUBY", RbConfig.ruby)
      @go = ENV.fetch("GO_BIN", "go")
      @logs = []
      @versions = {}
    end

    def invoke(*argv, env: {})
      r = @runner.run(argv, cwd: @cwd, timeout_ms: 90_000, extra_env: env)
      unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
        raise "#{@framework} #{argv.first} failed #{r.spawn_error} #{r.stderr[0,450]} #{r.stdout[-500,500] || r.stdout}"
      end
      @logs << { framework: @framework, argv: argv.map { |s| s == @cp ? "$CLASSPATH" : s.gsub(@cache, "$CACHE").gsub(@cwd, "$APP") }.tap { |a| a[0] = File.basename(a[0]) },
                 stdout_sha256: Digest::SHA256.hexdigest(r.stdout), stderr_sha256: Digest::SHA256.hexdigest(r.stderr),
                 exit: r.exit_code }
      r.stdout
    end

    def copy_probe(file, target = file)
      FileUtils.cp(File.join(H, file), File.join(@cwd, target))
    end

    def exercise(name)
      @framework = name
      @cwd = File.join(@tmp, "#{name}_app")
      FileUtils.cp_r(File.join(FIX, "#{name}_app"), @cwd)
      case name
      when "rails"
        copy_probe("rails.rb", "probe.rb")
        env = { "BUNDLE_FROZEN" => "true", "RAILS_ENV" => "test" }
        @versions[name] = invoke(@ruby, "-rbundler/setup", "-e", 'puts RUBY_VERSION, Gem.loaded_specs.fetch("rails").version', env: env).split
        invoke(@ruby, "probe.rb", env: env)
      when "django", "fastapi"
        installed = invoke(@py, "-I", "-m", "pip", "freeze", "--disable-pip-version-check").lines.map(&:strip)
        raise "Python dependency drift" unless installed.sort == File.readlines(File.join(H, "python.lock"), chomp: true).sort
        file = "#{name}_probe.py"
        copy_probe(file)
        @versions[name] = invoke(@py, "-I", "-c", "import sys,#{name};print(sys.version.split()[0],#{name}.__version__)").split
        invoke(@py, "-I", file)
      when "node"
        lock = JSON.parse(File.read(File.join(H, "package-lock.json")))
        installed = JSON.parse(File.read(File.join(@cache, "node_modules/.package-lock.json")))
        expected = lock.fetch("packages").except("")
        raise "Node dependency drift" unless expected.keys.sort == installed.fetch("packages").keys.sort &&
          expected.all? do |key, pkg|
            current = JSON.parse(File.read(File.join(@cache, key, "package.json")))
            current.fetch("version") == pkg.fetch("version") && installed.dig("packages", key, "integrity") == pkg.fetch("integrity")
          end
        copy_probe("probe.cjs")
        env = { "NODE_PATH" => File.join(@cache, "node_modules") }
        @versions[name] = invoke("node", "-p", "process.version+' '+require('express/package.json').version", env: env).split
        invoke("node", "probe.cjs", env: env)
      when "go"
        copy_probe("probe_test.go")
        env = { "GOTOOLCHAIN" => "local", "GOPROXY" => "off", "GOENV" => "off" }
        @versions[name] = invoke(@go, "version", env: env).strip
        invoke(@go, "test", "-count=1", "-run", "^TestApproval$", "-v", ".", env: env)
      when "spring"
        copy_probe("Probe.java")
        @cp = File.read(File.join(@cache, "spring.txt")).strip
        jars = @cp.split(File::PATH_SEPARATOR)
        @versions[name] = { "java" => invoke("java", "--version").lines.first.strip,
                            "artifacts" => jars.to_h { |p| [File.basename(p), Digest::SHA256.file(p).hexdigest] } }
        raise "Spring dependency drift" unless jars.size == @versions[name]["artifacts"].size &&
          @versions[name]["artifacts"] == JSON.parse(File.read(File.join(H, "spring-lock.json")))
        invoke("javac", "-proc:none", "-cp", @cp, "-d", ".", *Dir.glob("src/**/*.java", base: @cwd), "Probe.java")
        @cp = ".#{File::PATH_SEPARATOR}#{@cp}"
        invoke("java", "-cp", @cp, "Probe")
      when "aspnet"
        copy_probe("Probe.cs")
        path = File.join(@cwd, "Program.cs")
        code = File.read(path)
        raise "unexpected host" unless code.scan("app.Run();").size == 1
        File.write(path, code.sub("app.Run();", "await Probe.Run(app);"))
        env = ENV.to_h.select { |k, _| %w[programfiles programfiles(x86) programdata systemdrive].include?(k.downcase) }
        env.merge!("APPDATA" => @cwd, "LOCALAPPDATA" => @cwd, "DOTNET_CLI_HOME" => @cwd,
                   "DOTNET_NOLOGO" => "1", "DOTNET_CLI_TELEMETRY_OPTOUT" => "1")
        File.write(File.join(@cwd, "global.json"), JSON.generate(sdk: { version: "8.0.100", rollForward: "latestFeature" }))
        @versions[name] = invoke("dotnet", "--version", env: env).strip
        invoke("dotnet", "build", "--nologo", "-o", "out", env: env)
        invoke("dotnet", "out/AspNetApp.dll", env: env)
      end
    end

    def run
      Dir.mktmpdir("framework106") do |dir|
        @tmp = dir
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        @cwd = ROOT
        commit = invoke("git", "rev-parse", "HEAD").strip
        manifest = Extraction.extract(root: FIX, commit: commit)
        pinned = JSON.parse(File.read(File.join(H, "reviewed.json")))
        coverage = FrameworkCoverage.validate(FIX, manifest, pinned)
        observed = EXPECTED.to_h do |name, expected|
          result = exercise(name).lines.grep(/^\[/).map { |s| JSON.parse(s) }
          raise "#{name} mismatch #{result}" unless result.eql?(expected)
          [name, result]
        end
        rails_binding = FrameworkCoverage.validate_rails_observation(FIX, manifest, observed, EXPECTED)
        raise "dependency or source changed during run" unless FrameworkCoverage.inventory(FIX) == pinned
        { commit: commit, criteria: %w[106.C1 106.C2 106.C3 106.C4], ruby: RUBY_DESCRIPTION,
          files: FILES.to_h { |path| [path, Digest::SHA256.file(File.join(ROOT, path)).hexdigest] },
          dependency_fingerprint: Digest::SHA256.hexdigest(JSON.generate([@versions, coverage[:dependencies], FrameworkCoverage.inventory(H)])),
          observed: observed, rails_binding: rails_binding, versions: @versions, commands: @logs, coverage: coverage,
          probes: FrameworkCoverage.inventory(H), adapters: FrameworkCoverage.inventory(Extraction.adapters_dir),
          inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(EXPECTED)),
          runtime_contracts: { rails: "Rails routes, ActiveRecord in-memory SQLite, balance 10",
            django: "test client, in-memory SQLite ORM, inserted rows bypass model validation",
            fastapi: "ASGI TestClient, query validator", spring: "MockMvc, bean validation, injected LeavePolicy",
            aspnet: "Kestrel loopback, replace terminal app.Run only", go: "ServeMux and httptest",
            node: "Express loopback with route-local express.json parser" },
          trusted: %w[frameworks runtimes ORM dependency_resolvers reviewed_source_hashes],
          excluded: %w[arbitrary_application_coverage arbitrary_callbacks dependency_internals production_databases] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::FrameworkReplay.new.run) if $PROGRAM_NAME == __FILE__
