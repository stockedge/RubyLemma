# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "timeout"

module ML50IR
  ROOT = File.expand_path("../..", __dir__)
  BUILD_OLEAN = File.join(ROOT, ".lake", "build", "lib", "lean", "ML50IR.olean")

  class Result
    attr_reader :command, :stdout, :stderr, :exitstatus, :timed_out, :duration

    def initialize(command:, stdout:, stderr:, exitstatus:, timed_out:, duration:)
      @command = command
      @stdout = stdout
      @stderr = stderr
      @exitstatus = exitstatus
      @timed_out = timed_out
      @duration = duration
    end

    def success?
      !timed_out && exitstatus&.zero?
    end

    def status
      return "timed_out" if timed_out
      return "unavailable" if exitstatus.nil?
      exitstatus.zero? ? "ok" : "failed"
    end

    def to_h
      {
        "command" => command,
        "stdout_sha256" => ML50IR.sha256(stdout),
        "stderr_sha256" => ML50IR.sha256(stderr),
        "exitstatus" => exitstatus,
        "timed_out" => timed_out,
        "duration_seconds" => duration.round(3)
      }
    end
  end

  def self.sha256(text)
    Digest::SHA256.hexdigest(text.to_s)
  end

  def self.sha256_file(path)
    Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
  end

  def self.read_json(path)
    JSON.parse(File.read(path, encoding: "UTF-8"))
  end

  def self.run(command, timeout: 120, chdir: ROOT, env: {})
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    out = +""
    err = +""
    timed_out = false
    status = nil

    Open3.popen3(env, *command, chdir: chdir) do |stdin, stdout, stderr, wait_thr|
      stdin.close
      readers = [
        Thread.new { out << stdout.read },
        Thread.new { err << stderr.read }
      ]
      if wait_thr.join(timeout)
        status = wait_thr.value
      else
        timed_out = true
        kill_tree(wait_thr.pid)
        wait_thr.join(5)
      end
      readers.each(&:join)
    end

    finish = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    Result.new(command: command, stdout: out.force_encoding("UTF-8"),
               stderr: err.force_encoding("UTF-8"), exitstatus: status&.exitstatus,
               timed_out: timed_out, duration: finish - started)
  rescue Errno::ENOENT => e
    finish = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    Result.new(command: command, stdout: "", stderr: e.message,
               exitstatus: nil, timed_out: false, duration: finish - started)
  end

  def self.kill_tree(pid)
    if Gem.win_platform?
      system("taskkill", "/F", "/T", "/PID", pid.to_s,
             out: File::NULL, err: File::NULL)
    else
      begin
        Process.kill("KILL", -pid)
      rescue StandardError
        begin
          Process.kill("KILL", pid)
        rescue StandardError
          nil
        end
      end
    end
  end

  def self.windows?
    Gem.win_platform?
  end

  def self.wsl_available?
    @wsl_available ||= begin
      result = run(["wsl", "-e", "true"], timeout: 15)
      result.success?
    end
  end

  def self.wsl(*command, timeout: 120)
    run(["wsl", "-e", *command], timeout: timeout)
  end

  def self.wsl_bash(script, timeout: 120)
    run(["wsl", "-e", "bash", "-lc", script], timeout: timeout)
  end

  def self.wsl_path(path)
    absolute = File.expand_path(path)
    drive = absolute[0].downcase
    rest = absolute[3..].tr("\\", "/")
    "/mnt/#{drive}/#{rest}"
  end

  def self.which(command)
    result = if windows?
               run(["where.exe", command], timeout: 10)
             else
               run(["sh", "-lc", "command -v #{command}"], timeout: 10)
             end
    result.success? ? result.stdout.lines.first&.strip : nil
  end

  def self.wsl_which(command)
    return nil unless wsl_available?

    result = wsl_bash("command -v #{command}", timeout: 15)
    result.success? ? result.stdout.strip : nil
  end

  def self.probe_tool(name, command)
    result = run(command, timeout: 20)
    {
      "name" => name,
      "command" => command,
      "available" => result.success?,
      "status" => result.status,
      "version_line" => result.success? ? result.stdout.lines.first&.strip.to_s : nil,
      "stderr" => result.success? ? nil : result.stderr.strip[0, 500],
      "evidence" => result.to_h
    }
  end

  def self.toolchain
    {
      "ruby" => { "available" => true, "version" => RUBY_VERSION, "version_line" => RUBY_VERSION,
                  "platform" => RUBY_PLATFORM,
                  "engine" => defined?(RUBY_ENGINE) ? RUBY_ENGINE : "ruby" },
      "lean" => probe_tool("lean", ["lean", "--version"]),
      "lake" => probe_tool("lake", ["lake", "--version"]),
      "rustc" => probe_tool("rustc", ["rustc", "--version"]),
      "windows_gcc" => probe_tool("windows-gcc", ["gcc", "--version"]),
      "wsl" => { "available" => wsl_available? },
      "wsl_gcc" => wsl_available? ? probe_tool("wsl-gcc", ["wsl", "-e", "gcc", "--version"]) : { "available" => false },
      "wsl_z3" => wsl_available? ? probe_tool("wsl-z3", ["wsl", "-e", "z3", "--version"]) : { "available" => false },
      "wsl_valgrind" => wsl_available? ? probe_tool("wsl-valgrind", ["wsl", "-e", "valgrind", "--version"]) : { "available" => false },
      "swipl" => wsl_available? ? probe_tool("swipl", ["wsl", "-e", "swipl", "--version"]) : { "available" => false },
      "ghc" => wsl_available? ? probe_tool("ghc", ["wsl", "-e", "ghc", "--version"]) : { "available" => false },
      "runghc" => wsl_available? ? probe_tool("runghc", ["wsl", "-e", "runghc", "--version"]) : { "available" => false },
      "iverilog" => wsl_available? ? probe_tool("iverilog", ["wsl", "-e", "iverilog", "-V"]) : { "available" => false },
      "verilator" => wsl_available? ? probe_tool("verilator", ["wsl", "-e", "verilator", "--version"]) : { "available" => false },
      "yosys" => wsl_available? ? probe_tool("yosys", ["wsl", "-e", "yosys", "-V"]) : { "available" => false }
    }
  end

  def self.ensure_lean_built!
    sources = Dir.glob(File.join(ROOT, "ML50IR", "*.lean")) + [File.join(ROOT, "ML50IR.lean")]
    stale = !File.file?(BUILD_OLEAN) ||
            sources.any? { |source| File.mtime(source) > File.mtime(BUILD_OLEAN) }
    return true unless stale

    result = run(["lake", "build", "ML50IR"], timeout: 600)
    raise "lake build ML50IR failed: #{result.stderr}\n#{result.stdout}" unless result.success?

    true
  end

  def self.with_tmpdir(prefix = "ml50ir-")
    dir = File.join(ROOT, "tmp", prefix + Time.now.strftime("%Y%m%d%H%M%S") + "-" + rand(1_000_000).to_s)
    FileUtils.mkdir_p(dir)
    yield dir
  ensure
    FileUtils.rm_rf(dir) if dir && ENV["ML50IR_KEEP_TMP"] != "1"
  end
end
