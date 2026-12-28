# frozen_string_literal: true

require "tmpdir"
require "rbconfig"
require "pathname"
require_relative "gen_constraint"
require_relative "gen_db_delta"
require "digest"
require "json"

module RailsFormal
  # Only run trusted specs. A child process is not a security sandbox.
  module GenRuntime
    module_function

    def collect(root, inventory, semantics: false)
      folder = File.directory?(root) ? root : File.dirname(root)
      project = File.basename(folder) == "spec" ? File.dirname(folder) : folder
      files = inventory.fetch("files").to_h do |f|
        path = File.file?(root) ? root : File.expand_path(f.fetch("path"), root)
        [File.realpath(path), f]
      end
      raise ArgumentError, "no spec files" if files.empty?
      target = File.directory?(root) && File.directory?(File.join(root, "spec")) ? File.join(root, "spec") : root
      doc, exit_code = execute(project, target, semantics: semantics)
      rows, issues = [], []
      examples = doc.fetch("examples")
      raise ArgumentError, "invalid runtime log" unless examples.is_a?(Array)
      counts = { "exit_code" => exit_code, "examples" => examples.size, "passed" => 0, "pending" => 0, "failed" => 0 }
      issues << {"reason" => "RSpec failed"} unless exit_code == 0
      issues << {"reason" => "no executed examples"} if examples.empty?
      seen = {}
      examples.each do |example|
        path = File.realpath(File.expand_path(example.fetch("spec_path", example.fetch("path")), project))
        file = files[path]
        status = example.fetch("status")
        counts[status] += 1 if %w[passed failed pending].include?(status)
        site = {"path" => file && file["path"], "line" => example["line"], "example_id" => example.fetch("id")}
        unless file && file["source_sha256"]
          issues << site.merge("reason" => "unbound example")
          next
        end
        seen[path] = true
        assertions = example.fetch("assertions")
        Array(example["issues"]).each { |msg| issues << site.merge("reason" => msg) }
        if status != "passed" || assertions.empty?
          issues << site.merge("reason" => status == "passed" ? "no supported assertion" : status)
          next
        end
        assertions.each_with_index do |a, j|
          definition, sha = a.fetch("definition")
          relative = Pathname.new(File.realpath(definition)).relative_path_from(Pathname.new(File.realpath(project))).to_s
          if relative.start_with?("../") || !relative.end_with?(".rb") || Digest::SHA256.file(definition).hexdigest != sha
            issues << site.merge("reason" => "unbound assertion source")
            next
          end
          args = a.fetch("input")
          positive = a.fetch("positive")
          type = GenConstraint.output_type(a)
          GenConstraint.validate!(a)
          if %w[effect_constraint message_constraint].include?(a["interpretation"])
            # The real matcher passed. Its threshold is an assertion, not a measurement.
            valid = !a.key?("actual") && a.key?("expected")
          else
            actual = a.fetch("actual")
            valid = (type == "Int" ? Integer === actual : [true,false].include?(actual)) &&
                    GenConstraint.holds?(a, actual)
          end
          unless valid && args.is_a?(Array) && !args.empty? && [true,false].include?(positive) &&
                 args.all? { |v| Integer === v || [true,false].include?(v) }
            issues << site.merge("reason" => "unsupported or inconsistent observation")
            next
          end
          rows << site.merge(a.slice("target","input","expected","actual","positive","line","relation","upper","predicate","interpretation","input_projection","implementation"),
            "id" => "#{example.fetch('id')}:exp#{j}", "source_sha256" => sha,
            "path" => relative, "spec_path" => file.fetch("path"))
        end
      end
      files.each do |path, file|
        raise ArgumentError, "source changed during RSpec" unless Digest::SHA256.file(path).hexdigest == file["source_sha256"]
        issues << {"path" => file["path"], "reason" => "no observed example in file"} unless seen[path]
      end
      [rows, issues, counts]
    end

    def execute(project, target, semantics: false, audit: false, db_deltas: false, db_snapshots: nil, job_delivery: false, outbox_table: nil, guard_plan: nil, observe_eq: false, observe_locks: false, observe_memory: false)
      Dir.mktmpdir("gen-rspec") do |dir|
        dest = File.join(dir, "observations.json")
        command = [RbConfig.ruby]
        env = {"GEN_SEMANTICS" => semantics ? "1" : nil, "GEN_RUNTIME_EXTENDED" => "1", "GEN_RUNTIME_OUT" => dest, "RAILS_ENV" => "test", "RACK_ENV" => "test", "SPEC_OPTS" => nil}
        if File.file?(File.join(project, "Gemfile"))
          env["BUNDLE_GEMFILE"] = File.join(project, "Gemfile")
          command << "-rbundler/setup"
        end
        hook = audit ? "gen_audit_hook.rb" : "gen_runtime_hook.rb"
        hook = "yarv_observation_hook.rb" if observe_eq
        hook = "yarv_lock_hook.rb" if observe_locks
        hook = "yarv_memory_hook.rb" if observe_memory
        hook = "yarv_index_hook.rb" if observe_memory == :indexes
        env["YARV_DB_TARGETS"] = observe_eq && db_snapshots ? JSON.generate(db_snapshots) : nil
        env["GEN_DB_SNAPSHOTS"] = audit && db_snapshots ? JSON.generate(GenDbDelta.snapshot_mapping(db_snapshots)) : nil
        env["GEN_WORKER_RUN"] = env["GEN_WORKER_EXAMPLE"] = nil
        env["GEN_OUTBOX_TABLE"] = audit && GenDbDelta.outbox_target?(outbox_table) ? JSON.generate(outbox_table) : nil
        env["GEN_JOB_DELIVERY"] = audit && job_delivery ? "1" : nil
        env["GEN_DB_DELTAS"] = audit && db_deltas ? "1" : nil
        env["GEN_AUDIT_OUT"] = dest if audit
        File.binwrite(dest+".guards",JSON.generate(guard_plan)) if audit && guard_plan && !guard_plan.empty?
        command.concat(["-S", "rspec", "--require", File.expand_path(hook, __dir__), target])
        pid = Process.spawn(env, *command, chdir: project, out: File::NULL, err: File::NULL, in: File::NULL)
        unless Process.waitpid(pid, Process::WNOHANG)
          deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + (observe_locks ? 60 : 300)
          until Process.waitpid(pid, Process::WNOHANG)
            if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
              Process.kill("KILL", pid)
              Process.wait(pid)
              raise ArgumentError, "RSpec timeout"
            end
            sleep 0.1
          end
        end
        code = $?.exitstatus
        raise ArgumentError, "RSpec could not produce observations (exit #{code})" unless File.file?(dest)
        [JSON.parse(File.binread(dest)), code]
      end
    end
  end
end
