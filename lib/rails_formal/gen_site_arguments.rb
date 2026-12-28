# frozen_string_literal: true
require "tmpdir"
require "json"
require "rbconfig"
require "fileutils"
require_relative "gen_spec_suite"

module RailsFormal
  module GenSiteArguments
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

      cmd << "-r" << File.expand_path("gen_site_capture.rb",__dir__)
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
        calls = JSON.parse(File.binread(output+".arguments"))
        return result unless Array === calls && calls.size == events.size &&
          calls.all? { |e| Array === e && e.size == 6 && files.key?(e[0]) }
        arguments = calls.group_by { |path,loc,*| [path,loc] }
        grouped = events.group_by(&:first)
        result["execution_order"] = events.map { |e| [files.fetch(e[0]),e[1]] }
        result["seed"] = seed
        files.each_with_index do |(path,relative),id|
          return result unless File.binread(path) == sources[path]
          proof = GenSpecSuite.verify_file(path,sources[path],grouped.fetch(path,[]),dir,id)
          if proof["status"] == "proved"
            proof["calls"] = proof.fetch("sites").map do |site|
              records = arguments[[path,site.fetch("location")]]
              return result unless records&.one?
              records.first.drop(2)
            end
          end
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
