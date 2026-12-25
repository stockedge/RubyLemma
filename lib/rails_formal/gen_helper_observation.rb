# frozen_string_literal: true
require "digest"

module RailsFormal
  # Generate extra obligations for observed calls. A trace is evidence for
  # these particular inputs, never a proof of Ruby method resolution.
  module GenHelperObservation
    module_function

    def collect(source,path,audit,sites,terms)
      sha = Digest::SHA256.hexdigest(source)
      units = audit.fetch("units").select { |u| u["path"] == path && u["origin"] == "file" }
      raise ArgumentError,"source mismatch" unless path && units.one? && units.first["sha256"] == sha
      r = audit.fetch("runtime")
      unless r["errors"] == 0 && r["truncated"] == false && r["exit_code"] == 0
        raise ArgumentError,"incomplete runtime"
      end
      names = sites.map { |s| s[:name] }.uniq
      pending = {}
      rows = []
      r.fetch("events").each_with_index do |e,index|
        next unless %w[matcher_helper_call matcher_body].include?(e["kind"]) && names.include?(e["matcher_name"])
        key = e.values_at("example","thread","matcher_name")
        unless r.fetch("examples")[key[0]] == "passed" && Integer === key[1] && e["path"] == path && e["sha256"] == sha
          raise ArgumentError,"event provenance mismatch"
        end
        if e["kind"] == "matcher_helper_call"
          (pending[key] ||= []) << e
          next
        end
        candidates = sites.select do |s|
          s[:name] == key.last && s[:method] == e["method"] && identity?(s,e)
        end
        raise ArgumentError,"unresolved block" unless candidates.one?
        site = candidates.first
        calls = pending.delete(key)
        frame = arguments(site,e,calls,path)
        i = site[:index]
        n = rows.size
        append_helper_results(terms,site,calls,n)
        terms << <<~LEAN
          theorem observedCall#{n} :
              Option.map Prod.snd (blockRun#{i} (frame #{frame.inspect})) = some (#{e["result"] ? 1 : 0} : Int) := by
            rw [matcherBlock#{i}]
            decide +kernel
        LEAN
        rows << {event:index,block:i,theorem:"observedCall#{n}",example:key.first}
      end
      raise ArgumentError,"unpaired calls" unless pending.empty? && !rows.empty?
      rows
    rescue KeyError,TypeError,NoMethodError
      raise ArgumentError,"malformed audit"
    end

    def append_helper_results(terms,site,calls,n)
      calls.each_with_index do |call,j|
        ret = call["return"]
        raise ArgumentError,"missing helper return; regenerate audit" unless Hash === ret
        raise ArgumentError,"missing mutation watch; regenerate audit" unless call["mutation_watch"] == true
        unless ret["lookup"] == "same" && !ret.key?("intermediate")
          raise ArgumentError,"helper lookup changed or incomplete"
        end
        value = ret.fetch("value")
        args = call.fetch("arguments").inspect
        if calls.size == 2 && j.zero?
          raise ArgumentError,"expected Boolean helper" unless [true,false].include?(value)
          expr = "helperSpec#{site.fetch(:helper)} (frame #{args})"
          value = value ? 1 : 0
        else
          raise ArgumentError,"expected integer helper" unless Integer === value && value.bit_length <= 256
          body = calls.one? ? "blockBody#{site.fetch(:index)}" : "callee#{site.fetch(:helper)}"
          expr = "denote #{body} (frame #{args})"
        end
        terms << <<~LEAN
          theorem observedHelper#{n}_#{j} :
              (#{expr}).2 = (#{value} : Int) := by decide +kernel
        LEAN
      end
    end

    def identity?(site,event)
      site[:id].all? { |key,value| event[key] == value }
    end

    def arguments(site,e,calls,path)
      inputs = e["inputs"]
      chain = site[:chain]
      unless calls && calls.size == chain.size && Array === inputs && inputs.size == site[:captures]+1 &&
             inputs.all? { |x| Integer === x && x.bit_length <= 256 } && [true,false].include?(e["result"])
        raise ArgumentError,"incomplete matcher frame"
      end
      frame = inputs.dup
      frame.insert(1,0) if chain.one? # local overwritten before first read
      values = frame
      chain.zip(calls).each do |callee,event|
        values = callee[:slots].map { |slot| values.fetch(slot) }
        unless identity?(callee,event) && event["method"] == callee[:name] &&
               event["caller_path"] == path && event["caller_line"] == callee[:line] &&
               values.eql?(event["arguments"])
          raise ArgumentError,"helper call mismatch"
        end
      end
      frame
    end
  end
end
