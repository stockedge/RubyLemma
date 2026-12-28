# frozen_string_literal: true
require "tmpdir"
require "json"
require "rbconfig"
require_relative "gen_spec_input"

module RailsFormal
  module GenSpecObservation
    module_function

    def run(root, path, seed, output)
      cmd = [RbConfig.ruby]
      env = {
        "RAILS_ENV"=>"test", "RACK_ENV"=>"test", "SPEC_OPTS"=>nil,
        "GEN_SPEC_EVENTS" => output,
        "GEN_SPEC_PATH" => File.expand_path(path, root)
      }

      if File.file?(File.join(root, "Gemfile"))
        env["BUNDLE_GEMFILE"] = File.join(root, "Gemfile")
        cmd << "-rbundler/setup"
      end

      cmd.concat([
        "-S", "rspec",
        "--order", "rand:#{seed}",
        "--require", File.expand_path("gen_spec_capture.rb", __dir__),
        File.expand_path(path, root)
      ])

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

    def check(path,dir,seed:42,root:File.dirname(path))
      path = File.realpath(path)
      root = File.realpath(root)
      source = File.binread(path)
      parsed = Prism.parse(source)
      unknown = {"status"=>"unknown","reason"=>"unmatched_example_observation"}
      return unknown unless parsed.success? && Integer === seed
      catch(:unsupported) do
        scanner = GenSpecInput.new
        scanner.visit(parsed.value)
        return unknown if scanner.examples.empty?
        compiled = RubyVM::InstructionSequence.compile_file(path)
        index = scanner.frames(compiled)
        sites = scanner.examples.map { |block| scanner.extract(block,index).last }
        Dir.mktmpdir do |tmp|
          output = File.join(tmp,"events.json")
          code = run(root,path,seed,output)
          return unknown.merge("reason"=>"rspec_failed","exit_code"=>code) unless code == 0
          return unknown unless File.file?(output)
          observed,digest,events = JSON.parse(File.binread(output))
          return unknown unless observed == path && digest == Digest::SHA256.hexdigest(source) &&
            File.binread(path) == source && Array === events && events.size == sites.size &&
            events.all? { |e| Array === e && e.size == 4 && Integer === e[2] }
          grouped = events.group_by(&:first)
          inputs = sites.each_with_index.map do |site,i|
            key = site.fetch("location")
            return unknown unless grouped[key]&.one?
            _,line,value,hash = grouped[key].first
            call = scanner.examples[i].body.body.last.receiver
            frame = index.fetch(key).first
            return unknown unless line == call.location.start_line &&
              hash == Digest::SHA256.hexdigest(Marshal.dump(frame.values_at(10,12,13)))
            value
          end
          proof = GenSpecInput.check(source,dir,expected:inputs,compiled:compiled)
          return proof.merge("inputs"=>inputs,"execution_order"=>events.map(&:first),"seed"=>seed)
        end
      end
      unknown
    rescue SyntaxError, SystemCallError, JSON::ParserError, ArgumentError, EncodingError
      {"status"=>"unknown","reason"=>"observation_unavailable"}
    end
  end
end
