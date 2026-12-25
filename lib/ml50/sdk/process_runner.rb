# frozen_string_literal: true

require "fileutils"
require "tmpdir"

module ML50
  module SDK
    # Runs one adapter process without a shell.  The command is an argv array,
    # the environment is scrubbed to an allow-list, the working directory is a
    # caller-provided sandbox, and stdout/stderr are redirected to files so a
    # chatty adapter cannot deadlock on a full pipe.
    #
    # This is process isolation, not an OS-level security sandbox.  On Windows
    # only the direct child can be killed reliably; the limitation is recorded
    # in the documentation and the evidence manifest.
    class ProcessRunner
      Result = Struct.new(
        :argv, :timed_out, :exit_code, :signal, :stdout, :stderr, :duration_ms,
        :spawn_error, :stdout_truncated, :stderr_truncated,
        keyword_init: true
      ) do
        def timed_out?
          timed_out == true
        end

        def spawned?
          spawn_error.nil?
        end
      end

      DEFAULT_OUTPUT_CAP = 1_048_576
      KILL_GRACE_SECONDS = 2.0

      def initialize(stdout_path:, stderr_path:, output_cap: DEFAULT_OUTPUT_CAP, env: nil)
        @stdout_path = stdout_path
        @stderr_path = stderr_path
        @output_cap = output_cap
        @env = env
      end

      def run(argv, timeout_ms:, cwd:, extra_env: {})
        unless argv.is_a?(Array) && !argv.empty? && argv.all? { |part| part.is_a?(String) }
          raise ArgumentError, "argv must be a non-empty array of strings (never a shell command line)"
        end
        unless timeout_ms.is_a?(Integer) && timeout_ms.positive?
          raise ArgumentError, "timeout_ms must be a positive integer"
        end

        FileUtils.mkdir_p(cwd)
        File.write(@stdout_path, "")
        File.write(@stderr_path, "")
        env = sandbox_env(extra_env)
        spawn_options = {
          chdir: cwd,
          unsetenv_others: true,
          in: File::NULL,
          out: @stdout_path,
          err: @stderr_path
        }
        spawn_options[:pgroup] = true unless Gem.win_platform?

        started = monotonic
        pid = begin
          Process.spawn(env, *argv, spawn_options)
        rescue SystemCallError => e
          return Result.new(argv: argv, timed_out: false, exit_code: nil, signal: nil,
                            stdout: "", stderr: e.message, duration_ms: 0,
                            spawn_error: "#{e.class}: #{e.message}", stdout_truncated: false,
                            stderr_truncated: false)
        end

        status = wait_with_timeout(pid, timeout_ms)
        duration = ((monotonic - started) * 1000).round
        stdout, stdout_truncated = read_capped(@stdout_path)
        stderr, stderr_truncated = read_capped(@stderr_path)
        if status == :timeout
          Result.new(argv: argv, timed_out: true, exit_code: nil, signal: nil,
                     stdout: stdout, stderr: stderr, duration_ms: duration,
                     spawn_error: nil, stdout_truncated: stdout_truncated,
                     stderr_truncated: stderr_truncated)
        elsif status == :lost
          Result.new(argv: argv, timed_out: false, exit_code: nil, signal: nil,
                     stdout: stdout, stderr: stderr, duration_ms: duration,
                     spawn_error: "waitpid lost the child", stdout_truncated: stdout_truncated,
                     stderr_truncated: stderr_truncated)
        else
          Result.new(argv: argv, timed_out: false, exit_code: status.exitstatus,
                     signal: status.termsig, stdout: stdout, stderr: stderr,
                     duration_ms: duration, spawn_error: nil,
                     stdout_truncated: stdout_truncated, stderr_truncated: stderr_truncated)
        end
      end

      def sandbox_env(extra_env)
        base = {
          "PATH" => ENV.fetch("PATH", ""),
          "PATHEXT" => ENV.fetch("PATHEXT", ".COM;.EXE;.BAT;.CMD"),
          "SystemRoot" => ENV.fetch("SystemRoot", ""),
          "WINDIR" => ENV.fetch("WINDIR", ""),
          "COMSPEC" => ENV.fetch("COMSPEC", ""),
          "TEMP" => ENV.fetch("TEMP", ""),
          "TMP" => ENV.fetch("TMP", ""),
          "HOME" => ENV.fetch("HOME", ENV.fetch("USERPROFILE", "")),
          "USERPROFILE" => ENV.fetch("USERPROFILE", ""),
          "LANG" => "C.UTF-8",
          "LC_ALL" => "C.UTF-8",
          "NO_COLOR" => "1",
          "DOTNET_ADD_GLOBAL_TOOLS_TO_PATH" => "0",
          "ML50_SANDBOX" => "1"
        }
        merged = (@env || {}).merge(base).merge(extra_env)
        # Windows Go normally discovers its build cache via LocalAppData.
        # Pass only the cache location through the scrubbed environment.
        if Gem.win_platform? && merged["GOTOOLCHAIN"] == "local"
          parent = ENV["LOCALAPPDATA"] || Dir.tmpdir
          merged["GOCACHE"] ||= File.join(parent, "ml50-go-build")
        end
        merged.reject { |_key, value| value.nil? || value.to_s.empty? }
      end

      private

      def wait_with_timeout(pid, timeout_ms)
        deadline = monotonic + (timeout_ms / 1000.0)
        loop do
          reaped = Process.waitpid2(pid, Process::WNOHANG)
          return reaped.last if reaped

          if monotonic >= deadline
            terminate(pid)
            return :timeout
          end
          sleep 0.01
        end
      rescue Errno::ECHILD
        # The child was reaped elsewhere; the caller records a crash rather
        # than inventing a successful status.
        :lost
      end

      def terminate(pid)
        signal_target = Gem.win_platform? ? pid : -pid
        begin
          Process.kill(Gem.win_platform? ? "KILL" : "TERM", signal_target)
        rescue SystemCallError
          begin
            Process.kill("KILL", pid)
          rescue SystemCallError
            nil
          end
        end
        reap_until(pid, monotonic + KILL_GRACE_SECONDS)
        begin
          Process.kill("KILL", signal_target)
        rescue SystemCallError
          nil
        end
        reap_until(pid, monotonic + KILL_GRACE_SECONDS)
      end

      def reap_until(pid, deadline)
        loop do
          reaped = Process.waitpid2(pid, Process::WNOHANG)
          return reaped.last if reaped
          return :still_running if monotonic >= deadline

          sleep 0.01
        end
      rescue Errno::ECHILD
        :already_reaped
      end

      def read_capped(path)
        return ["", false] unless File.exist?(path)

        bytes = File.binread(path)
        truncated = bytes.bytesize > @output_cap
        bytes = bytes.byteslice(0, @output_cap) if truncated
        [bytes.force_encoding(Encoding::UTF_8).scrub, truncated]
      end

      def monotonic
        Process.clock_gettime(Process::CLOCK_MONOTONIC)
      end
    end
  end
end
