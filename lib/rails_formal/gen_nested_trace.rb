# frozen_string_literal: true
require "digest"
require "json"
require_relative "gen_matcher_translation"

module RailsFormal
  module GenNestedTrace
    module_function

    def watch(child, entry, events, traces)
      results = events[entry.fetch("id")] ||= []
      names = [child.to_a[10].first, *entry.fetch("captures").map(&:to_sym)]
      stacks = Hash.new { |hash, fiber| hash[fiber] = [] }

      trace = TracePoint.new(:b_call, :b_return) do |tp|
        next unless tp.method_id == :matches? && RSpec::Matchers::DSL::Matcher === tp.self
        next unless tp.self.name.to_s == entry["name"]

        fiber = Fiber.current

        if tp.event == :b_call
          inputs = begin
            binding = tp.binding
            values = names.map { |name| binding.local_variable_get(name) }
            values.all? { |value| Integer === value } ? values : nil
          rescue NameError, NoMethodError, TypeError
            nil
          end
          # A call without a Boolean return must remain visible, including
          # when a fiber suspends or an exception unwinds the matcher.
          slot = []
          results << slot
          stacks[fiber] << [inputs,slot]
        else
          inputs,slot = stacks[fiber].pop
          stacks.delete(fiber) if stacks[fiber].empty?
          value = tp.return_value
          if slot.nil?
            results << []
          elsif true.equal?(value) || false.equal?(value)
            slot.replace([inputs,value])
          end
        end
      end

      trace.enable(target: child)
      traces << trace
    end

    def walk(parent, entries, events, traces)
      parent.each_child do |child|
        identity = GenMatcherTranslation.identity(child.to_a)
        entries.each do |entry|
          next unless entry["location"] == identity["location"] && entry["iseq_digest"] == identity["iseq_digest"]
          next unless entry["captures"] == parent.to_a[10].map(&:to_s)
          watch(child,entry,events,traces)
        end
        walk(child,entries,events,traces)
      end
    end

    path = ENV.delete("GEN_NESTED_PLAN")
    files, dynamic = JSON.parse(File.binread(path)).partition { |r| r["file_path"] }
    plan = dynamic.group_by { |r| r.fetch("sha256_source") }
    by_path = files.group_by { |r| r.fetch("file_path") }
    traces = []
    events = {}
    compiler = TracePoint.new(:script_compiled) do |tp|
      text = tp.eval_script
      entries = if text
        plan[Digest::SHA256.hexdigest(text)]
      elsif !by_path.empty? && (absolute = tp.instruction_sequence.absolute_path)
        begin
          file = File.realpath(absolute)
          if (candidates = by_path[file])
            digest = Digest::SHA256.file(file).hexdigest
            candidates.select { |entry| entry["sha256_source"] == digest }
          end
        rescue SystemCallError, ArgumentError
          nil
        end
      end
      walk(tp.instruction_sequence,entries,events,traces) if entries
    end
    compiler.enable
    at_exit do
      compiler.disable
      traces.each(&:disable)
      File.binwrite(path+".events",JSON.generate(events))
    end
  end
end
