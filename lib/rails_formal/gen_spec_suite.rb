# frozen_string_literal: true
require "tmpdir"
require "json"
require "rbconfig"
require "fileutils"
require_relative "gen_spec_input"

module RailsFormal
  module GenSpecSuite
    module_function

    def run(root, manifest, seed, output)
      cmd = [RbConfig.ruby]
      env = {
        "RAILS_ENV"=>"test", "RACK_ENV"=>"test", "SPEC_OPTS"=>nil
      }

      if File.file?(File.join(root, "Gemfile"))
        env["BUNDLE_GEMFILE"] = File.join(root, "Gemfile")
        cmd << "-rbundler/setup"
      end

      cmd.concat([File.expand_path("gen_suite_capture.rb",__dir__), manifest, output, seed.to_s])

      pid = Process.spawn(
        env, *cmd,
        chdir: root,
        in: File::NULL,
        out: File::NULL,
        err: File::NULL
      )

      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 30

      loop do
        waited = Process.waitpid(pid, Process::WNOHANG)
        if waited
          return $?.exitstatus
        end

        if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
          Process.kill("KILL", pid)
          Process.waitpid(pid)
          return nil
        end

        sleep 0.1
      end
    end

    def verify_file(path,source,events,dir,id)
      unknown = {"status"=>"unknown","reason"=>"unmatched_suite_observation"}
      parsed = Prism.parse(source)
      return unknown unless parsed.success? && !events.empty?
      catch(:unsupported) do
        scanner = GenSpecInput.new
        scanner.visit(parsed.value)
        return unknown unless events.size == scanner.examples.size
        compiled = RubyVM::InstructionSequence.compile_file(path)
        frames = scanner.frames(compiled)
        grouped = events.group_by { |e| e[1] }
        inputs = scanner.examples.map do |block|
          key = scanner.extract(block,frames).last.fetch("location")
          return unknown unless grouped[key]&.one?
          _,_,line,value,hash = grouped[key].first
          frame = frames.fetch(key).first
          return unknown unless line == block.body.body.last.receiver.location.start_line &&
            hash == Digest::SHA256.hexdigest(Marshal.dump(frame.values_at(10,12,13)))
          value
        end
        subdir = "spec_input_#{id}"
        target = File.join(dir,subdir)
        FileUtils.mkdir_p(target)
        proof = GenSpecInput.check(source,target,expected:inputs,compiled:compiled)
        proof["file"] = File.join(subdir,proof["file"]) if proof["file"]
        return proof.merge("inputs"=>inputs)
      end
      unknown
    end

    def check(root,dir,seed:42)
      result = {"scope"=>"suite_integer_inputs","status"=>"unknown","whole_program"=>"unknown","files"=>[]}
      root = File.realpath(root)
      paths = Dir.glob("spec/**/*_spec.rb",base:root).sort
      return result if paths.empty? || !(Integer === seed)
      files = {}
      paths.each do |relative|
        path = File.realpath(relative,root)
        return result unless path.start_with?(root+"/") && !files.key?(path)
        files[path] = relative
      end
      sources = files.keys.to_h { |p| [p,File.binread(p)] }
      Dir.mktmpdir do |tmp|
        manifest = File.join(tmp,"paths.json")
        output = File.join(tmp,"events.json")
        File.binwrite(manifest,JSON.generate(files.keys))
        code = run(root,manifest,seed,output)
        result["exit_code"] = code
        return result unless code == 0 && File.file?(output)
        digests,events = JSON.parse(File.binread(output))
        return result unless digests == sources.transform_values { |s| Digest::SHA256.hexdigest(s) } &&
          Array === events && events.all? { |e| Array === e && e.size == 5 && files.key?(e[0]) && Integer === e[3] }
        grouped = events.group_by(&:first)
        result["execution_order"] = events.map { |e| [files.fetch(e[0]),e[1]] }
        result["seed"] = seed
        files.each_with_index do |(path,relative),id|
          return result unless File.binread(path) == sources[path]
          proof = verify_file(path,sources[path],grouped.fetch(path,[]),dir,id)
          result["files"] << proof.merge("relative_path"=>relative)
        end
        statuses = result["files"].map { |f| f["status"] }
        result["status"] = "blocked" if statuses.include?("blocked")
        result["status"] = "proved" if statuses.all?("proved")
      end
      result
    rescue SyntaxError, SystemCallError, JSON::ParserError, ArgumentError, EncodingError
      result.merge("status"=>"unknown","reason"=>"suite_unavailable")
    end
  end
end
