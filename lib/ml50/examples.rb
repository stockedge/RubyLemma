# frozen_string_literal: true

require "tmpdir"
require "digest"
require_relative "../rails_formal/ml50"
require_relative "sdk/process_runner"

module ML50
  class Examples
    ROOT = File.expand_path("../..", __dir__)
    DATA = File.join(ROOT, "rails_formal/ml50")
    PLAN = "a2e8e2e0cc3ba789ecb66a160c6f4cc09e4d946621a25a4e01dfd21825f46081"

    def initialize
      raw = File.binread("#{DATA}/examples/examples.json").gsub("\r\n", "\n")
      raise "unreviewed command list" unless Digest::SHA256.hexdigest(raw) == PLAN
      @plans = JSON.parse(raw)
      @issues = JSON.parse(File.read("#{ROOT}/ml50/github_conditions.json")).fetch("issues").to_h do |i|
        [i.fetch("number"), i.fetch("conditions").map { |c| c.fetch("id") }]
      end
      FileUtils.mkdir_p("#{ROOT}/.lake")
    end

    def report
      RailsFormal::ML50.validate!(require_generated: true)
      catalog = JSON.parse(File.read("#{DATA}/capability_matrix.json")).fetch("languages")
      rows = JSON.parse(File.read("#{DATA}/snapshot.json")).fetch("languages").map do |lang|
        rank = lang.fetch("tiobe_rank")
        issue = lang.fetch("issue")
        cells = catalog.fetch(rank - 1).fetch("capabilities")
        raise "release verification required for positive claims" if cells.any? { |c| c.fetch("success") }
        { "id" => lang.fetch("ml50_id"), "language" => lang.fetch("tiobe_name"), "issue" => issue,
          "conditions" => @issues.fetch(issue), "capabilities" => cells,
          "example" => check(rank, lang.fetch("toolchain")) }
      end
      raise "incomplete epic" unless rows.map { |r| r["issue"] }.sort == (110..159).to_a
      { "epic" => 85, "shared_conditions" => @issues.reject { |n, _| (110..159).cover?(n) },
        "example_counts" => rows.map { |r| r.dig("example", "status") }.tally,
        "languages" => rows }
    end

    def check(rank, spec)
      plan = @plans[rank.to_s]
      return { "status" => "unsupported", "reason" => "no reviewed example" } unless plan
      source = File.binread("#{DATA}/examples/#{plan.fetch('source')}").gsub("\r\n", "\n")
      from = plan.fetch("from")
      raise "ambiguous mutation #{rank}" unless source.scan(from).size == 1 && from != plan.fetch("to")
      result = { "status" => "blocked", "source" => plan.fetch("source"), "commands" => [] }
      probe = spec.fetch("probes").first.map { |word| word.gsub("{root}", ROOT) }
      probe = ["pwsh", *probe.drop(1)] if rank == 39
      probe = ["ruby", "-rsqlite3", "-e", "puts SQLite3::SQLITE_VERSION"] if rank == 8
      probe = ["dotnet", "--version"] if rank == 7
      minimum = rank == 7 ? "8.0.0" : spec.fetch("minimum_version")
      result["minimum"] = minimum
      output = workspace(rank) { |run| run.call(probe, result, true) }
      return result unless output
      output = output.sub("(GNU Binutils for Ubuntu)", "(GNU Binutils)") if rank == 20
      version = RailsFormal::ML50.extract_version(output, spec)
      result["version"] = version
      return result.merge("reason" => "version unavailable or too old") unless version && RailsFormal::ML50.compare_versions(version, minimum) >= 0

      result["status"] = "failed"
      [source, source.sub(from, plan.fetch("to"))].zip(%w[1 0]).each do |body, expected|
        item = result[expected == "1" ? "quickstart" : "counterexample"] =
          { "source_sha256" => Digest::SHA256.hexdigest(body), "expected" => expected, "commands" => [] }
        workspace(rank) do |run, dir|
          path = "#{DATA}/examples/#{plan.fetch('source')}"
          FileUtils.cp_r("#{File.dirname(path)}/.", dir)
          File.binwrite(File.join(dir, File.basename(path)), body)
          plan.fetch("steps").each do |argv|
            output = run.call(argv, item, false)
            return result unless output
          end
          item["observed"] = output.strip.slice(0, 80)
          return result unless output.strip == expected
        end
      end
      result.merge("status" => "passed")
    end

    def workspace(rank)
      dir = Dir.mktmpdir("example", "#{ROOT}/.lake")
      begin
        env = {}
        if [5, 7].include?(rank)
          File.write("#{dir}/global.json", JSON.generate(sdk: { version: "8.0.100", rollForward: "latestFeature" }))
          env.merge!(ENV.to_h.select { |k, _| %w[programfiles programfiles(x86) programdata systemdrive].include?(k.downcase) })
          env.merge!("APPDATA" => dir, "LOCALAPPDATA" => dir, "DOTNET_CLI_HOME" => dir,
                     "DOTNET_NOLOGO" => "1", "DOTNET_CLI_TELEMETRY_OPTOUT" => "1",
                     "DOTNET_ADD_GLOBAL_TOOLS_TO_PATH" => "0")
        end
        env["GEM_PATH"] = Gem.path.join(File::PATH_SEPARATOR) if rank == 8
        env.merge!("GOTOOLCHAIN" => "local", "GOPROXY" => "off", "GOENV" => "off") if rank == 14
        runner = SDK::ProcessRunner.new(stdout_path: "#{dir}/stdout", stderr_path: "#{dir}/stderr")
        run = lambda do |argv, item, probe|
          r = runner.run(command(rank, argv), cwd: dir, extra_env: env, timeout_ms: 60_000)
          item["commands"] << { "argv" => argv.map { |a| a.gsub(ROOT, "{root}") }, "exit" => r.exit_code,
            "timeout" => r.timed_out?, "stdout_sha256" => Digest::SHA256.hexdigest(r.stdout),
            "stderr_sha256" => Digest::SHA256.hexdigest(r.stderr) }
          unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
            item["reason"] = r.spawned? ? "command failed, timed out or truncated" : "executable unavailable"
            warn "#{rank}: #{(r.stderr.empty? ? r.stdout : r.stderr)[0, 300]}" if ENV["ML50_EXAMPLE_DEBUG"] && r.spawned?
            next nil
          end
          (probe ? r.stdout + "\n" + r.stderr : r.stdout).dup.force_encoding("UTF-8").scrub
        end
        yield run, dir
      ensure
        attempts = 0
        begin
          FileUtils.remove_entry(dir)
        rescue Errno::EACCES, Errno::ENOTEMPTY
          raise if (attempts += 1) > 10
          sleep 0.1
          retry
        end
      end
    end

    def command(rank, argv)
      exe, *args = argv
      return ["node", ENV["ML50_TSC_JS"], *args] if exe == "tsc" && ENV["ML50_TSC_JS"]
      return [ENV.fetch("ML50_EXAMPLE_GO", exe), *args] if exe == "go"
      return argv unless ENV["ML50_EXAMPLE_WSL"] == "1" && [1, 18, 20, 23, 37].include?(rank)

      base = ENV[exe == "clang" ? "ML50_WSL_LLVM" : "ML50_WSL_SWI"]
      if base && %w[clang swipl].include?(exe)
        prefix = ["env", "LD_LIBRARY_PATH=#{base}/lib/x86_64-linux-gnu"]
        argv = if exe == "clang"
                 [*prefix, "#{base}/lib/llvm-21/bin/clang", *args]
               else
                 args = ["-q", "-g", "current_prolog_flag(version_data,swi(A,B,C,_)),format('SWI-Prolog version ~w.~w.~w',[A,B,C])", "-t", "halt"] if args == ["--version"]
                 [*prefix, "#{base}/lib/swi-prolog/bin/x86_64-linux/swipl", "--home=#{base}/lib/swi-prolog", *args]
               end
      end
      ["wsl.exe", "-e", *argv]
    end
  end
end
