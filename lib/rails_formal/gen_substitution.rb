# frozen_string_literal: true
require "digest"
module RailsFormal
  module GenSubstitution
    module_function

    def observe(units,doc,site,unit)
      return unless doc && site.dig("substitution_bytes","status") == "proved"

      unit_data = units.fetch(unit)
      return unless unit_data["origin"] == "file"

      clean = doc["exit_code"] == 0 && doc["errors"] == 0 && doc["truncated"] == false
      doc["events"].each do |event|
        next unless event["kind"] == "dynamic_compile"

        caller = event["caller"]
        next unless caller &&
          caller["path"] == unit_data["path"] &&
          caller["sha256"] == unit_data["sha256"] &&
          caller["method"] == "eval"

        id = caller["node_id"]
        next unless Integer === id && id.positive?

        sites = unit_data["dynamic"].select do |candidate|
          candidate["node_id"] == id && candidate["kind"] == "eval"
        end
        next unless sites.one? && sites.first.equal?(site) && caller["line"] == site["line"] && event["sha256"].is_a?(String)

        event["substitution_observation"] = if clean &&
          Integer === event["unit"] && event["unit"] >= 0
          candidates = sites.first.fetch("candidates", []).select do |candidate_unit|
            candidate = units.fetch(candidate_unit)
            runtime = units.fetch(event["unit"])
            candidate["origin"] == "candidate" &&
              candidate["status"] == "compiled" &&
              runtime["origin"] == "runtime" &&
              runtime["status"] == "compiled" &&
              candidate["sha256"] == event["sha256"] &&
              runtime["sha256"] == event["sha256"]
          end
          if candidates.one?
            {"status"=>"observed","scope"=>"substitution_output_bytes","candidate_unit"=>candidates.first}
          end
        end
      end
    end

    def certificate(rows, site, units)
      return unless rows.is_a?(Array) && rows.length <= 16
      return unless site.is_a?(Hash) && units.respond_to?(:fetch)
      return unless site["candidates"].is_a?(Array)

      rows.each do |row|
        return unless row.is_a?(Array) && row.length == 5
        op, text, pattern, replacement, output = row
        return unless [:sub, :gsub].include?(op)
        return unless [text, pattern, replacement, output].all? { |value| value.is_a?(String) && value.ascii_only? && value.bytesize <= 512 }
        return if pattern.empty? || replacement.include?("\\")
      end

      return if rows.empty? || site["truncated"]
      expected = site["candidates"].map do |index|
        return unless Integer === index && index >= 0
        units.fetch(index).fetch("sha256")
      end
      outputs = rows.map { |row| Digest::SHA256.hexdigest(row.last) }.uniq
      return unless outputs.sort == expected.sort

      lines = rows.each_with_index.map do |(op, text, pattern, replacement, output), index|
        all = op == :gsub
        "theorem substitution#{index} : replaceBytes #{all ? 'true' : 'false'} #{pattern.bytes.inspect} #{replacement.bytes.inspect} #{text.bytesize} #{text.bytes.inspect} = #{output.bytes.inspect} := by decide"
      end

      <<~LEAN
        def replaceBytes (all : Bool) (pattern replacement : List Nat) : Nat → List Nat → List Nat
          | 0, input => input
          | fuel + 1, input =>
            if pattern.isPrefixOf input then
              replacement ++ if all then replaceBytes all pattern replacement fuel (input.drop pattern.length) else input.drop pattern.length
            else
              match input with
              | [] => []
              | head :: tail => head :: replaceBytes all pattern replacement fuel tail

        #{lines.join("\n")}
      LEAN
    rescue StandardError
      nil
    end
  end
end
