# frozen_string_literal: true

module RailsFormal
  # Correlate existing proofs and runtime evidence without changing their statuses.
  module GenEvalObservation
    module_function

    def bind(units,doc,candidates)
      sites = Hash.new { |h,k| h[k] = [] }
      units.each do |unit|
        next unless unit["origin"] == "file"
        unit.fetch("dynamic").each do |site|
          next unless site["kind"] == "eval" && site["selected_eval"]
          sites[unit.values_at("path","sha256") + site.values_at("line","node_id")] << site
        end
      end
      models = candidates.group_by { |r| r.values_at("path","source_sha256","line","node_id","candidate_sha256") }
      doc.fetch("events").each do |event|
        event.delete("eval_selection")
        next unless event["kind"] == "dynamic_compile" && event.dig("caller","method") == "eval"
        key = event["caller"].values_at("path","sha256","line","node_id")
        next unless sites.key?(key)
        rows = models.fetch(key + [event["sha256"]],[])
        event["eval_selection"] = correlate(units,doc,event,sites[key],rows)
      end
    end

    def unknown(reason)
      {"status"=>"unknown","reason"=>reason}
    end

    def correlate(units,doc,event,sites,rows)
      return unknown("incomplete_runtime") unless doc.values_at("exit_code","errors","truncated") == [0,0,false]
      return unknown("ambiguous_site") unless sites.one? && rows.one?
      site,model = sites.first,rows.first
      selection = site.fetch("selected_eval")
      return unknown("unproved_selection") unless selection.values_at("model_status","replay_status") == %w[proved proved]
      scope = event["eval_scope"]
      return unknown("unproved_execution") unless scope && scope.values_at("status","runtime_comparison") == %w[proved matched]
      return unknown("different_instructions") unless model["model_status"] == "proved" &&
        model["instruction_sha256"] && model["instruction_sha256"] == scope["instruction_sha256"]
      digest = event["sha256"]
      runtime = event["unit"]
      return unknown("different_runtime_unit") unless Integer === runtime && runtime >= 0 &&
        units[runtime]&.values_at("origin","status","sha256") == ["runtime","compiled",digest]
      ids = site.fetch("candidates",[]).select do |id|
        units.fetch(id).values_at("origin","status","sha256") == ["candidate","compiled",digest]
      end
      return unknown("ambiguous_candidate") unless ids.one? && !site["truncated"]
      return unknown("missing_iseq") unless site["iseq_sha256"]
      tests = event.dig("guard_frame","tests")
      if tests
        keys = site.fetch("candidate_guards").flatten.flat_map(&:keys).uniq
        return unknown("incomplete_tests") unless Hash === tests && tests.size == keys.size &&
          keys.all? { |key| [true,false].include?(tests[key]) }
      end
      result = GenGuardRuntime.compare(site,event["guard_frame"],ids.first)
      return result unless result["status"] == "observed"
      result.merge("scope"=>"integer_eval_selection","selection_sha256"=>selection.fetch("sha256"),
                   "instruction_sha256"=>model["instruction_sha256"])
    end
  end
end
