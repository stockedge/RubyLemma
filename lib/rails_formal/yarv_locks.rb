# frozen_string_literal: true
require_relative "gen_audit"

module RailsFormal
  module YarvLocks
    module_function

    def proof(rows)
      raise ArgumentError,"missing wait cycle" unless Array === rows && rows.size >= 2
      waits = rows.map do |row|
        completion = %w[join value].include?(row["method"])
        raise ArgumentError,"ambiguous wait" if row.key?(completion ? "requested" : "target")
        actor,key,held = row.values_at("thread",completion ? "target" : "requested","held")
        raise ArgumentError,"invalid ownership" unless Array === held &&
          [actor,key,*held].all? { |n| Integer === n && n >= 0 }
        "waitFor #{actor} (#{completion ? '.completion' : '.mutex'} #{key}) [#{held.join(',')} ]"
      end
      GenAudit.base("ObservedWait") + <<~LEAN

        -- Wait records SHA-256: #{Digest::SHA256.hexdigest(JSON.generate(rows))}
        open ObservedWait
        def firstWait : Wait := #{waits.first}
        def remainingWaits : List Wait := [#{waits.drop(1).join(', ')}]
        theorem observedCycle : check firstWait remainingWaits = true := by rfl
        theorem noWakeOrder (time : Nat → Nat) :
            ¬ order time firstWait firstWait remainingWaits :=
          noFirstAdvance firstWait remainingWaits observedCycle time
        theorem noPartialWake (advanced : Nat → Nat → Prop)
            (h : respects (firstWait :: remainingWaits) advanced) (t : Nat) :
            ∀ a ∈ firstWait :: remainingWaits, ¬ advanced a.actor t :=
          noMemberAdvances firstWait remainingWaits observedCycle advanced h t
      LEAN
    end

    def sources(root)
      Dir.glob("{app,lib,spec}/**/*.rb",base:root).sort.to_h do |path|
        [path,Digest::SHA256.file(File.join(root,path)).hexdigest]
      end
    end

    def analyze(root:,dir:)
      result = {"status"=>"unknown","scope"=>"observed_mutex_waits","project_proof"=>"unknown"}
      root = File.realpath(root)
      files = sources(root)
      raise ArgumentError,"no specs" unless files.keys.any? { |p| p.start_with?("spec/") }
      doc,exit_code = GenRuntime.execute(root,"spec",observe_locks:true)
      result.merge!("process_exit"=>exit_code,"source_sha256"=>Digest::SHA256.hexdigest(JSON.generate(files)))
      raise ArgumentError,"source changed" unless files == sources(root)
      if exit_code == 86 && doc["cycle"]
        rows = doc.fetch("cycle")
        raise ArgumentError,"unbound wait" unless rows.map { |r| r["example"] }.uniq.one? &&
          rows.all? { |r| files.key?(r["path"]) && %w[lock synchronize join value].include?(r["method"]) }
        cert = GenAudit.verify(dir,"wait.lean",proof(rows))
        result.merge!("cycle"=>rows,"certificate"=>cert,"reason"=>"mutex_wait_cycle")
        if rows.any? { |r| r.key?("target") }
          result.merge!("scope"=>"observed_thread_waits","reason"=>"thread_wait_cycle")
        end
        result["status"] = cert["status"] == "proved" ? "refuted" : cert["status"]
      elsif exit_code == 0 && doc.fetch("completed").positive? &&
            !doc.fetch("examples").empty? && doc["examples"].values.all?("passed")
        result.merge!("status"=>"observed","examples"=>doc["examples"],"completed"=>doc["completed"])
      end
      result
    rescue ArgumentError, KeyError, SystemCallError, JSON::ParserError => e
      result.merge("reason"=>e.message)
    end
  end
end
