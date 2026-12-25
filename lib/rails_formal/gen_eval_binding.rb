# frozen_string_literal: true
module RailsFormal
  # A correspondence between two translations, never a reachability proof.
  module GenEvalBinding
    module_function

    def unknown(reason)
      {"status"=>"unknown","reason"=>reason}
    end

    def bind(scan,doc)
      sites = Hash.new { |h,k| h[k] = [] }
      scan.units.each_with_index do |unit,index|
        next unless unit["origin"] == "file"
        unit["dynamic"].each do |call|
          call["observed_candidates"] = []
          sites[[unit["path"],call["line"],call["kind"]]] << [index,call]
        end
      end
      clean = doc["exit_code"] == 0 && doc["errors"] == 0 && doc["truncated"] == false
      counts = Hash.new(0)
      doc["events"].each do |event|
        next unless event["kind"] == "dynamic_compile" && event["unit"]
        event["candidate_binding"] = if clean
          match(scan,sites,event)
        else
          unknown("incomplete_runtime")
        end
        binding = event["candidate_binding"]
        counts[binding.fetch("reason",binding["status"])] += 1
      end
      doc["eval_bindings"] = counts
    end

    def match(scan,sites,event)
      caller = event["caller"]
      return unknown("missing_caller") unless caller
      rows = sites[[caller["path"],caller["line"],caller["method"]]]
      return unknown("missing_site") if rows.empty?
      if caller.key?("node_id")
        id = caller["node_id"]
        return unknown("invalid_node_id") unless Integer === id && id.positive?
        rows = rows.select { |_,row| row["node_id"] == id }
        return unknown("node_mismatch") if rows.empty?
      end
      return unknown("ambiguous_site") unless rows.one?
      index,site = rows.first
      file = scan.units.fetch(index)
      return unknown("changed_source") unless file["sha256"] == caller["sha256"]
      return unknown("truncated") if site["truncated"]
      options = site.key?("unit") ? [site["unit"]] : site.fetch("candidates",[])
      candidates = options.select { |id| scan.units.fetch(id)["sha256"] == event["sha256"] }
      return unknown("no_unique_candidate") unless candidates.one?
      candidate = scan.units.fetch(candidates.first)
      runtime = scan.units.fetch(event["unit"])
      return unknown("changed_compilation") unless runtime["sha256"] == candidate["sha256"] &&
        runtime["origin"] == "runtime" && candidate["origin"] == "candidate" &&
        [runtime,candidate].all? { |u| u["status"] == "compiled" && u.dig("binary_roundtrip","status") != "different" }
      expected = candidate["methods"]
      actual = runtime["methods"]
      return unknown("method_count") if expected.empty? || expected.size != actual.size
      methods = expected.zip(actual).map do |left,right|
        return unknown("unproved_method") unless [left,right].all? { |m| m["status"] == "proved" }
        keys = %w[name line kind method arity scope parameters]
        a,b = [left,right].map { |m| scan.proofs.fetch(m.fetch("proof_index")) }
        return unknown("translation_mismatch") unless left.values_at(*keys) == right.values_at(*keys) &&
          a.first.equal?(left) && b.first.equal?(right) && a.drop(1) == b.drop(1)
        {"name"=>left["name"],"static_proof"=>left["proof_index"],"runtime_proof"=>right["proof_index"]}
      end
      site["observed_candidates"] |= candidates
      {"status"=>"observed","scope"=>"normalized_method_translations","file_unit"=>index,
       "attribution"=>caller.key?("node_id") ? "node_id" : "unique_line",
       "candidate_unit"=>candidates.first,"column"=>site["column"],"methods"=>methods}
    end
  end
end
