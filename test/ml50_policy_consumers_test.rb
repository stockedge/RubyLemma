# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/kotlin_runtime"

class ML50PolicyConsumersTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(__dir__, "fixtures/ml50/dogfood")
  ORACLE_REPO_PATH = "test/fixtures/ml50/dogfood/ruby/oracle.py".freeze
  INPUTS = (0..3).to_a.product((0..751).to_a).freeze

  def recorded_argv(command, checkout_root: ROOT)
    python = ENV.fetch("ML50_DOGFOOD_PYTHON", "python3")
    return command unless command.size == 2 && command.first == python

    oracle = File.expand_path(ORACLE_REPO_PATH, checkout_root)
    recorded_oracle = Gem.win_platform? ? command.last.tr("\\", "/") : command.last
    expected_oracle = Gem.win_platform? ? oracle.tr("\\", "/") : oracle
    return command unless recorded_oracle == expected_oracle

    [command.first, "REPO/#{ORACLE_REPO_PATH}"]
  end

  def execute(dir, command, input = "", success: true)
    out, err, status = Open3.capture3(*command, chdir: dir, stdin_data: input)
    @runs << { argv: recorded_argv(command), exit: status.exitstatus, stdin_sha256: Digest::SHA256.hexdigest(input),
               stdout_sha256: Digest::SHA256.hexdigest(out), stderr_sha256: Digest::SHA256.hexdigest(err) }
    assert_equal success ? 0 : 2, status.exitstatus, "#{command.first}: #{err}"
    out
  end

  def reference(dir)
    oracle = File.join(FIXTURE, "ruby/oracle.py")
    rows = JSON.parse(execute(dir, [ENV.fetch("ML50_DOGFOOD_PYTHON", "python3"), oracle]))
    assert_equal INPUTS, rows.map { |row| row.take(2) }
    assert_equal [2, 751, 0, 0, 78, 0], rows.fetch(2 * 752 + 751)
    model = execute(ROOT, ["lake", "env", "lean", "--run", "formal/ML50/DogfoodPolicy.lean"])
    refute_includes model, "sorryAx"
    modeled = model.lines.grep(/\A\d+,/).map { |line| line.split(",").map { |v| Integer(v, 10) } }
    assert rows.eql?(modeled), "the independent oracle must match the integer Lean rows exactly"
    rows
  end

  def exercise(language, sources, approval_file, *version_commands)
    raise ArgumentError, "missing toolchain" if version_commands.empty?

    @runs = []
    Dir.mktmpdir("w95-#{language}-") do |dir|
      expected = reference(dir)
      version = version_commands.map do |argv|
        lines = execute(dir, argv).lines
        (lines.find { |line| line.match?(/\AGradle \d/) } || lines.first).strip
      end.join(" / ")
      sources.each do |file|
        destination = File.join(dir, file)
        FileUtils.mkdir_p(File.dirname(destination))
        FileUtils.cp(File.join(FIXTURE, language, file), destination)
      end
      input = INPUTS.map { |pair| pair.join(" ") + "\n" }.join
      command = yield dir, "original"
      actual = execute(dir, command, input).lines.map { |line| JSON.parse(line) }
      assert_equal expected.size, actual.size
      assert expected.eql?(actual), "first mismatch: #{expected.zip(actual).find { |a, b| !a.eql?(b) }.inspect}"
      # A fixed enumeration would match the full domain but ignore the caller's actual inputs.
      indices = [[2, 751], [0, 0], [1, 250], [2, 751], [0, 375]].map { |pair| INPUTS.index(pair) }
      sample = expected.values_at(*indices)
      reordered = sample.map { |row| row.take(2).join(" ") }.join("\n") + "\n"
      replay = execute(dir, command, reordered).lines.map { |line| JSON.parse(line) }
      assert sample.eql?(replay), "out-of-order requests and duplicates must survive the round trip"

      invalid = ["", "4 1", "-1 0", "2 752", "2 -1", "2 4294967296", "1 2 3", "1 2.0", "01 2", "1 +2", "1  2"]
      invalid.each do |bad|
        batch = bad.empty? ? "" : "1 250\n#{bad}\n"
        assert_empty execute(dir, command, batch, success: false), bad
      end

      path = File.join(dir, approval_file)
      original = File.binread(path)
      assert_equal 1, original.scan("amount <= 250").size
      changed = original.sub("amount <= 250", "amount < 250")
      refute_equal original, changed
      File.binwrite(path, changed)
      mutant = execute(dir, yield(dir, "mutant"), input).lines.map { |line| JSON.parse(line) }
      assert_equal expected.size, mutant.size
      differences = expected.zip(mutant).reject { |want, got| want.eql?(got) }
      boundary = [[[1, 250, 1, 1, 30, 280], [1, 250, 1, 0, 30, 0]]]
      assert boundary.eql?(differences), "unexpected mutation differences: #{differences.first(3).inspect}"
      next unless (output = ENV["ML50_POLICY_REPORT_DIR"])

      write_report(output, dir, language, sources, version, actual, invalid, changed, differences)
    end
  end

  def write_report(output, dir, language, sources, version, actual, invalid, changed, differences)
    inputs = sources.map { |file| File.join(FIXTURE, language, file) }
    inputs.concat([__FILE__, File.join(FIXTURE, "ruby/oracle.py"), File.join(ROOT, "formal/ML50/DogfoodPolicy.lean")])
    inputs << ML50::KotlinRuntime::LOCK if language == "kotlin"
    hashes = inputs.to_h { |file| [File.expand_path(file).delete_prefix("#{ROOT}/"), Digest::SHA256.file(file).hexdigest] }
    artifacts = Dir.glob("{original,mutant}*/**/*", base: dir) + Dir.glob("{original,mutant}*", base: dir)
    binaries = artifacts.select { |file| File.file?(File.join(dir, file)) }
    %w[original mutant].each { |name| assert binaries.any? { |file| file.start_with?(name) }, name }
    head = execute(ROOT, %w[git rev-parse HEAD]).strip
    dirty = !execute(ROOT, %w[git status --porcelain --untracked-files=all]).empty?
    lanes = { "rust" => %w[A], "kotlin" => %w[A], "python" => %w[A B], "go" => %w[B], "typescript" => %w[B] }
    record = { task: "W95.2", criterion: "95.G101", contract: "#95 W95.7", language: language,
               lanes: lanes.fetch(language), status: "tested", checkout_head: head, dirty: dirty, toolchain: version, source_sha256: hashes,
               artifact_sha256: binaries.to_h { |file| [file, Digest::SHA256.file(File.join(dir, file)).hexdigest] },
               runs: @runs, domain_size: INPUTS.size, rows: actual, invalid_suffixes: invalid,
               mutant_sha256: Digest::SHA256.hexdigest(changed), mutant_differences: differences,
               limitations: %w[unsigned no_compiler_proof no_native_abi], next_task: "W95.3" }
    File.open(File.join(output, "#{language}.json"), "wx") { |io| io.write(JSON.generate(record)) }
  end

  def test_rust_payment_policy
    rustc = ENV.fetch("RUSTC", "rustc")
    cargo = ENV.fetch("CARGO", "cargo")
    sources = %w[Cargo.toml Cargo.lock main.rs policy/Cargo.toml policy/lib.rs]
    exercise("rust", sources, "policy/lib.rs", [rustc, "--version"], [cargo, "--version"]) do |dir, name|
      target = File.join(dir, name)
      build = [cargo, "build", "--offline", "--locked", "--target-dir", target]
      execute(dir, build)
      binary = File.join(target, "debug", "payment-consumer" + RbConfig::CONFIG.fetch("EXEEXT"))
      lib = File.join(target, "libpolicy.rlib")
      direct = File.join(target, "direct" + RbConfig::CONFIG.fetch("EXEEXT"))
      flags = [rustc, "--edition=2021", "-Dwarnings"]
      execute(dir, flags + ["--crate-type=lib", "--crate-name=policy", "policy/lib.rs", "-o", lib])
      execute(dir, flags + ["main.rs", "--extern", "policy=#{lib}", "-o", direct])
      input = INPUTS.map { |pair| pair.join(" ") + "\n" }.join
      assert_equal execute(dir, [direct], input), execute(dir, [binary], input)
      [binary]
    end
  end

  def test_rust_rejects_stale_dependency_lock
    Dir.mktmpdir("w95-lock-") do |dir|
      %w[Cargo.toml Cargo.lock main.rs policy].each { |file| FileUtils.cp_r(File.join(FIXTURE, "rust", file), dir) }
      manifest = File.join(dir, "policy/Cargo.toml")
      lock = File.join(dir, "Cargo.lock")
      original = File.binread(lock)
      File.binwrite(manifest, File.binread(manifest).sub('version = "0.1.0"', 'version = "0.1.1"'))
      _, err, status = Open3.capture3(ENV.fetch("CARGO", "cargo"), "build", "--offline", "--locked", chdir: dir)
      assert_equal 101, status.exitstatus, err
      assert_match(/--locked/, err)
      assert_equal original, File.binread(lock)
    end
  end

  def test_kotlin_payment_policy
    gradle = ENV.fetch("ML50_GRADLE", Gem.win_platform? ? "gradle.bat" : "gradle")
    sources = %w[Main.kt Policy.kt settings.gradle build.gradle]
    exercise("kotlin", sources, "Policy.kt", ["java", "--version"], [gradle, "--version"]) do |dir, name|
      project = File.join(dir, "gradle-#{name}")
      Dir.mkdir(project)
      sources.each { |file| FileUtils.cp(File.join(dir, file), project) }
      File.write(File.join(project, "compiler-paths.txt"), ML50::KotlinRuntime.jars.join("\n"))
      execute(project, [gradle, "--offline", "--no-daemon", "--no-build-cache", "--max-workers=1", "installDist"])
      distribution = File.join(dir, name)
      FileUtils.cp_r(File.join(project, "build/install/payment-consumer"), distribution)
      lib = File.join(distribution, "lib")
      launcher = File.join(distribution, "bin", Gem.win_platform? ? "payment-consumer.bat" : "payment-consumer")
      assert_equal [ML50::KotlinRuntime::LIB, "payment-consumer.jar"].sort, Dir.children(lib).sort
      stdlib = ML50::KotlinRuntime::LIB
      assert_equal Digest::SHA256.file(File.join(ML50::KotlinRuntime.root, stdlib)).hexdigest,
                   Digest::SHA256.file(File.join(lib, stdlib)).hexdigest
      installed = ["java", "-cp", File.join(lib, "*"), "MainKt"]
      compiler, runner = ML50::KotlinRuntime.commands("java", "Main.kt", "direct-#{name}")
      execute(dir, compiler + ["Policy.kt"])
      input = INPUTS.map { |pair| pair.join(" ") + "\n" }.join
      direct = execute(dir, runner, input)
      assert_equal direct, execute(dir, installed, input)
      assert_equal direct, execute(dir, [launcher], input)
      installed
    end
  end

  def test_python_payment_policy
    python = ENV.fetch("ML50_DOGFOOD_PYTHON", "python3")
    files = %w[main.py ml50_payment.py pyproject.toml]
    pip = [python, "-I", "-m", "pip", "--isolated", "--disable-pip-version-check"]
    exercise("python", files, "ml50_payment.py", [python, "--version"], pip + ["--version"],
             [python, "-I", "-c", "import flit_core; print(flit_core.__version__); raise SystemExit(flit_core.__version__ != '3.12.0')"]) do |dir, name|
      wheels = File.join(dir, name)
      execute(dir, pip + %W[wheel --no-index --no-build-isolation --no-cache-dir --no-deps -w #{wheels} .])
      packages = Dir.glob("*.whl", base: wheels)
      assert_equal ["ml50_payment-0.1.0-py3-none-any.whl"], packages

      env = File.join(dir, "env-#{name}")
      execute(dir, [python, "-I", "-m", "venv", "--without-pip", env])
      runtime = File.join(env, Gem.win_platform? ? "Scripts/python.exe" : "bin/python")
      command = [runtime, "-I", "-B"]
      probe = "import importlib.util; print(importlib.util.find_spec('ml50_payment'))"
      assert_equal "None", execute(dir, command + ["-c", probe]).strip
      execute(dir, pip + ["--python", runtime, "install", "--no-index", "--no-deps", File.join(wheels, packages.first)])
      installed = execute(dir, command + ["-c", "import ml50_payment; print(ml50_payment.__file__)"]).strip
      assert File.expand_path(installed).start_with?("#{env}/")
      assert_equal File.binread(File.join(dir, "ml50_payment.py")), File.binread(installed)
      command + [File.join(dir, "main.py")]
    end
  end

  def test_go_payment_policy
    go = ENV.fetch("ML50_GO", "go")
    exercise("go", %w[main.go policy.go], "policy.go", [go, "version"]) do |dir, name|
      path = File.join(dir, name + RbConfig::CONFIG.fetch("EXEEXT"))
      execute(dir, [go, "build", "-trimpath", "-o", path, "main.go", "policy.go"])
      [path]
    end
  end

  def test_typescript_payment_policy
    node = ENV.fetch("ML50_NODE", "node")
    compiler = ENV["ML50_TSC_JS"] ? [node, ENV.fetch("ML50_TSC_JS")] : ["tsc"]
    exercise("typescript", %w[main.ts policy.ts], "policy.ts",
             [node, "--version"], [*compiler, "--version"]) do |dir, name|
      execute(dir, [*compiler, "--strict", "--noEmitOnError", "--target", "ES2020",
                    "--module", "commonjs", "--outDir", name, "main.ts", "policy.ts"])
      [node, File.join(name, "main.js")]
    end
  end

  def test_recorded_argv_canonicalizes_only_the_repo_oracle_argument
    first_root = File.join(Dir.tmpdir, "checkout-one")
    second_root = File.join(Dir.tmpdir, "checkout-two")
    python = ENV.fetch("ML50_DOGFOOD_PYTHON", "python3")
    first = [python, File.join(first_root, ORACLE_REPO_PATH)]
    second = [python, File.join(second_root, ORACLE_REPO_PATH)]
    expected = [python, "REPO/#{ORACLE_REPO_PATH}"]
    assert_equal expected, recorded_argv(first, checkout_root: first_root)
    assert_equal expected, recorded_argv(second, checkout_root: second_root)

    unrelated = [python, File.join(first_root, "test/fixtures/ml50/dogfood/ruby/other.py")]
    assert_equal unrelated, recorded_argv(unrelated, checkout_root: first_root)
    temporary = [python, File.join(Dir.tmpdir, "w95-python-20270101-1-test", "oracle.py")]
    assert_equal temporary, recorded_argv(temporary, checkout_root: first_root)
    unrelated_shape = [python, File.join(first_root, ORACLE_REPO_PATH), "extra"]
    assert_equal unrelated_shape, recorded_argv(unrelated_shape, checkout_root: first_root)
    executable_role = [File.join(first_root, ORACLE_REPO_PATH), "python"]
    assert_equal executable_role, recorded_argv(executable_role, checkout_root: first_root)
  end
end
