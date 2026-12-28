# frozen_string_literal: true
require "tmpdir"
require_relative "gen03"
require_relative "gen_constraint"

module RailsFormal
  class GenOpencode
    MODEL = "opencode-go/deepseek-v4.1-flash"

    def propose(request)
      content = Gen03.provider_content(request)
      constraints = content.fetch("expectations").map do |row|
        if row.key?("relation")
          next GenConstraint.render(row, "rule(#{row.fetch('input').join(', ')})") { |v| v.to_s }
        end
        expected = row.fetch("expected")
        equality = row.fetch("positive")
        if !equality && [true, false].include?(expected)
          expected = !expected
          equality = true
        end
        "rule(#{row.fetch('input').join(', ')}) #{equality ? '==' : '!='} #{expected}"
      end
      prompt = <<~PROMPT
        #{Gen03::SYSTEM_INSTRUCTION}
        Return raw JSON without fences. Exactly these keys: id (use "deepseek"), target (use "rule"),
        input_type, output_type, pre, body, evidence_ids (array of all supplied aliases).
        Prefer the simplest rule with pre {"op":"const","value":true}. Do not call tools.
        positive=false means NOT EQUAL to expected. Check every constraint below before returning.
        All operations require "args" containing two ASTs except unary not, const and var.
        Use only lt and le for ordering. To express x >= k, use le with constant k FIRST and x SECOND.
        Do not emit ge, gt, gte, lte, raw numbers in args, or extra fields.
        For boolean outputs consider lower and upper bounds together. Include every cited id.
        #{constraints.join("\n")}
        #{JSON.generate(content)}
      PROMPT
      parts = invoke(prompt).lines.filter_map do |line|
        event = JSON.parse(line)
        raise ArgumentError, "provider event rejected" if %w[tool_use error].include?(event["type"])
        event.dig("part", "text") if event["type"] == "text"
      end
      candidate = JSON.parse(parts.join.strip)
      raise ArgumentError, "invalid provider object" unless candidate.is_a?(Hash)
      Gen03.restore_references(request, candidate)
    rescue JSON::ParserError
      raise ArgumentError, "invalid provider JSON"
    end

    class TimeoutError < ArgumentError; end

    def invoke(prompt)
      exe = Gem.win_platform? ? "opencode.cmd" : "opencode"
      run_provider(prompt,[exe,"run","-m",MODEL,"--format","json","--archived"],150)
    end

    private

    def stop_provider(pid)
      if Gem.win_platform?
        # The npm .cmd launcher and its worker share the output handle.
        taskkill = File.join(ENV.fetch("SystemRoot"),"System32","taskkill.exe")
        return if system(taskkill,"/PID",pid.to_s,"/T","/F",out:File::NULL,err:File::NULL)
      end
      Process.kill("KILL",Gem.win_platform? ? pid : -pid)
    rescue Errno::ESRCH
      # Process exited between the last poll and termination.
    end

    def run_provider(prompt,command,timeout)
      Dir.mktmpdir("gen-inference") do |dir|
        input = File.join(dir, "input.txt")
        output = File.join(dir, "events.jsonl")
        File.binwrite(input, prompt)
        env = {"OPENCODE_CONFIG_CONTENT"=>JSON.generate("permission"=>{"*"=>"deny"})}
        options = {chdir: dir, in: input, out: output, err: File::NULL}
        options[:pgroup] = true unless Gem.win_platform?
        status = Thread.handle_interrupt(Exception => :never) do
          pid = Process.spawn(env,*command,**options)
          begin
            deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout
            until (finished = Process.waitpid2(pid,Process::WNOHANG))
              raise TimeoutError, "OpenCode timeout" if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
              Thread.handle_interrupt(Exception => :immediate) { sleep 0.15 }
            end
            finished.last
          ensure
            unless finished
              stop_provider(pid)
              Process.wait(pid)
            end
          end
        end
        raise ArgumentError, "OpenCode failed" unless status.success? && File.size(output) < 2_000_000
        File.binread(output)
      end
    end
  end
end
