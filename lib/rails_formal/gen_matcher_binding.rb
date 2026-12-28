# frozen_string_literal: true
module RailsFormal
  module GenMatcherBinding
    module_function

    def key(file,method)
      [file["path"],file["sha256"],method["name"],method["method"],method["location"],method["iseq_digest"]]
    end

    def bind(scan,doc)
      index = Hash.new { |h,k| h[k] = [] }
      scan.units.each do |file|
        file["methods"].each do |m|
          next unless m["kind"] == "matcher_block" && m["iseq_digest"] && m.key?("proof_index")
          index[key(file,m)] << m
        end
      end
      rows = doc["events"].select { |e| e["kind"] == "matcher_body" }
      rows.each do |event|
        event.delete("proof_index")
        event.delete("instance_certificate")
        event["predicate_check"] = "unknown"
        event.delete("predicate")
        event.delete("predicate_certificate")
        event["universal_check"] = "unknown"
        event.delete("universal_predicate")
        event.delete("universal_certificate")
        event["instance_check"] = "unknown"
        event["binding"] = "unknown"
      end
      return {} unless doc["errors"] == 0 && doc["truncated"] == false && doc["exit_code"] == 0
      rows.first(256).each do |event|
        next unless doc["examples"][event["example"]] == "passed"
        candidates = index[key(event,event.merge("name"=>event["matcher_name"]))]
        next unless candidates.one?
        entry = candidates.first
        event["binding"] = "observed"
        args = event["inputs"]
        hash = entry["scope"] == "literal_hash_key"
        next unless hash == event.key?("hash_slot")
        if hash
          slot = event["hash_slot"]
          id = scan.proofs.fetch(entry["proof_index"])[1].fetch(1)
          next unless Hash === slot && %w[exact indifferent].include?(slot["mode"])
          stored = slot["mode"] == "indifferent" ? [0,*id.drop(1)] : id
          next unless slot["storage_digest"] == Digest::SHA256.hexdigest(stored.pack("C*"))
          next unless slot["key_digest"] == Digest::SHA256.hexdigest(id.pack("C*")) &&
            [true,false].include?(slot["present"]) && slot["present"] == slot.key?("value") &&
            (slot["value"].nil? || (Integer === slot["value"] && slot["value"].bit_length <= 256))
        end
        shared = entry["scope"] == "string_or_array_cardinality"
        count = event.key?("array_length")
        next if count && !(shared && Integer === event["array_length"] && event["array_length"] >= 0)
        value = entry["scope"] == "utf8_string_value"
        if value
          literal = scan.proofs.fetch(entry["proof_index"])[1].fetch(3)
          next unless event["literal_digest"] == Digest::SHA256.hexdigest(literal.pack("C*")) &&
            [true,false].include?(event["literal_equal"]) && Array === event["text_metrics"]
          next if event["literal_equal"] && event["text_metrics"].last != literal.size
        end
        text = value || entry["scope"] == "utf8_string_metrics" || (shared && !count)
        array = entry["scope"] == "optional_integer_array"
        next unless array == event.key?("array_values")
        next unless text == event.key?("text_metrics")
        if text
          metrics = event["text_metrics"]
          next unless Array === metrics && metrics.size == 2 && metrics.all? { |n| Integer === n && n >= 0 } &&
            metrics.last.between?(metrics.first,4*metrics.first)
        end
        next unless Array === args && args.size == entry["arity"] - ((text || array || count || hash) ? 1 : 0) && args.all? { |v| Integer === v && v.bit_length <= 256 }
        if array
          values = event["array_values"]
          next unless Array === values && values.size <= 64 &&
            values.all? { |v| nil.equal?(v) || (Integer === v && v.bit_length <= 256) }
          operand = scan.proofs.fetch(entry["proof_index"])[1].fetch(1)
          position = operand.first == "lit" ? operand.last : args.fetch(operand.last-1)
          next unless GenArray::RANGE.cover?(position)
        end
        next unless [true,false].include?(event["result"])
        event["proof_index"] = entry.fetch("proof_index")
      end
      rows.select { |e| e.key?("proof_index") }.group_by { |e| e["proof_index"] }
    end

    def theorem(i,j,tree,event)
      args = event.fetch("inputs").map { |v| "(#{Integer(v)} : Int)" }
      result = event.fetch("result")
      if tree.first == "hash"
        slot = event.fetch("hash_slot")
        value = slot["value"].nil? ? "none" : "some (#{Integer(slot["value"])} : Int)"
        source = "(source#{i} #{args.join(" ")})"
        id = tree[1]
        if slot["mode"] == "indifferent"
          id = [0,*id.drop(1)]
          source = "(GenHash.indifferent #{source})"
        end
        xs = slot["present"] ? "[(#{id}, #{value})]" : "[]"
        goal = "GenHash.denote #{xs} #{source} = some #{result ? "true" : "false"}"
      elsif tree.first == "array"
        values = event.fetch("array_values").map { |v| v.nil? ? "none" : "some (#{Integer(v)} : Int)" }
        goal = "GenArray.denote [#{values.join(', ')}] (source#{i} #{args.join(' ')}) = some #{result ? "true" : "false"}"
      elsif tree.first == "text" && tree[1] == "value"
        goal = "GenText.valueOnEquality #{event.fetch("literal_equal")} (source#{i} #{args.join(" ")}) = #{result ? 'true' : 'false'}"
      elsif tree.first == "text" && event.key?("array_length")
        goal = "GenText.cardinality #{Integer(event.fetch("array_length"))} (source#{i} #{args.join(" ")}) = some #{result ? "true" : "false"}"
      elsif tree.first == "text"
        chars,bytes = event.fetch("text_metrics").map { |v| Integer(v) }
        goal = "GenText.denote (GenText.Metrics.mk #{chars} #{bytes}) (source#{i} #{args.join(' ')}) = #{result ? "true" : "false"}"
      elsif tree.first == "locals"
        env = "(fun k : Nat => ([#{args.join(', ')}] : List Int).getD k 0)"
        goal = "(GenLocals.denote source#{i} #{env}).2 = (#{result ? 1 : 0} : Int)"
      else
        goal = "GenBranch.denote #{args.first} (source#{i} #{args.drop(1).join(' ')}) = .inr (.inl #{result ? 'true' : 'false'})"
      end
      "theorem observedMatcher#{i}_#{j} : #{goal} := by decide +kernel"
    end
  end
end
