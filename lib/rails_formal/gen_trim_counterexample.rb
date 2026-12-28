# frozen_string_literal: true

module RailsFormal
  module GenTrimCounterexample
    module_function

    LIMIT = 96

    def thresholds(node, ints, bounds)
      return unless Hash === node
      ordinal, value = node.fetch("lt")
      bounds[ints.fetch(ordinal)].concat([value - 1, value, value + 1])
      thresholds(node["then"], ints, bounds)
      thresholds(node["else"], ints, bounds)
    end

    def probes(rows, table)
      inputs = rows.first.fetch("inputs")
      ints = inputs.each_index.select { |i| Integer === inputs[i] }
      bounds = Hash.new { |h,k| h[k] = [] }
      if Hash === table && table["piecewise"]
        table["piecewise"].each { |tree| thresholds(tree, ints, bounds) }
      end
      seen = {}
      rows.each do |row|
        seed = row.fetch("inputs")
        seen[seed] = true
        return seen.keys if seen.size >= LIMIT
        seed.each_with_index do |v, i|
          choices = Integer === v ? bounds[i] + [v-1, v+1, 0, -1, 1] : [!v]
          choices.each do |value|
            seen[seed.dup.tap { |copy| copy[i] = value }] = true
            return seen.keys if seen.size >= LIMIT
          end
        end
      end
      seen.keys
    end

    def find(rows, table, source, dir, key, args)
      vectors = probes(rows, table)
      positions = args.map { |arg| Integer(arg.delete_prefix("a"), 10) }
      calls = vectors.map do |vector|
        values = vector.map { |value| "(#{value})" }
        ["trimReturn #{values.values_at(*positions).join(' ')}", "trimPrediction #{values.join(' ')}"]
      end
      pairs = calls.map { |a,b| "(#{a}, #{b})" }.join(", ")
      search = <<~LEAN
        #eval ([#{pairs}] : List (Prod (Option Int) Int)).zipIdx.forM fun ((v,p),i) => do
          if let some a := v then
            if a != p then IO.println s!"TRIM {i} {a} {p}"
      LEAN
      out, _, status, timeout = Gen05.run_lean(source + "\n" + search)
      return {"status"=>"blocked"} unless status
      return {"status"=>"unknown", "reason"=>"search_failed"} unless status.success? && !timeout

      match = out.match(/^TRIM (\d+) (-?\d+) (-?\d+)\r?$/)
      index, actual, predicted = match.captures.map(&:to_i) if match
      unless match && index < calls.size && actual != predicted
        return {"status"=>"unknown", "reason"=>"no_witness", "tested"=>vectors.size}
      end

      model, law = calls.fetch(index)
      proof = <<~LEAN
        theorem trimCounterexample :
            And (#{model} = some (#{actual} : Int))
              (And (#{law} = (#{predicted} : Int)) (Not (#{model} = some (#{law})))) := by decide
      LEAN
      check = GenAudit.verify(dir, "trim_counterexample_#{key}.lean", source + "\n" + proof)
      result = {"status"=>check.fetch("status"), "proof"=>check, "tested"=>vectors.size}
      return result unless check["status"] == "proved"
      result.merge("inputs"=>vectors.fetch(index), "actual"=>actual, "predicted"=>predicted)
    end
  end
end
