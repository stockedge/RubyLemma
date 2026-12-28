# frozen_string_literal: true

require_relative "gen_trim_chain"

module RailsFormal
  module GenTrimObservation
    module_function

    def bind(scan, doc, candidates)
      file_sites = Hash.new { |h, k| h[k] = [] }
      scan.units.each do |unit|
        next unless unit["origin"] == "file"

        unit.fetch("dynamic").each do |site|
          next unless site["kind"] == "eval"

          key = unit.values_at("path", "sha256") + site.values_at("line", "node_id")
          file_sites[key] << [unit, site]
        end
      end

      models = candidates.group_by do |row|
        row.values_at("path", "source_sha256", "line", "node_id", "candidate_sha256")
      end
      chain_cache = {}

      doc.fetch("events").each do |event|
        event.delete("trim_observation")
        next unless event["kind"] == "dynamic_compile" &&
          event.dig("caller", "method") == "eval"

        key = event["caller"].values_at("path", "sha256", "line", "node_id")
        sites = file_sites.fetch(key, [])
        next unless sites.one?

        unit, site = sites.first
        next unless unit["status"] == "compiled" && site.dig("trim_chain", "status") == "proved"
        next unless Integer === site["node_id"] && site["node_id"].positive?
        chain = site.fetch("trim_chain")
        unless chain_cache.key?(site.object_id)
          source = GenTrimChain.certificate(scan.trim_rows[site.object_id],
            scan.trim_links[site.object_id], site, scan.units)
          chain_cache[site.object_id] = source && Digest::SHA256.hexdigest(source)
        end
        next unless chain["sha256"] && chain["sha256"] == chain_cache[site.object_id]

        runtime = event["unit"]
        digest = event["sha256"]
        next unless doc.values_at("exit_code", "errors", "truncated").eql?([0, 0, false])
        next unless Integer === runtime && runtime >= 0
        next unless String === digest && /\A[0-9a-f]{64}\z/.match?(digest)
        next if event["truncated"]
        next unless scan.units[runtime]&.values_at("origin", "status", "sha256") ==
          ["runtime", "compiled", digest]

        matching_ids = site.fetch("candidates", []).select do |id|
          scan.units.fetch(id).values_at("origin", "status", "sha256") ==
            ["candidate", "compiled", digest]
        end.uniq
        next unless matching_ids.one?

        model_key = key + [digest]
        rows = models.fetch(model_key, [])
        next unless rows.one?
        next unless rows.all? do |row|
          row["model_status"] == "proved" &&
            row["instruction_comparison"] == "matched" &&
            row["raw_instruction_comparison"] == "matched"
        end

        scope = event["eval_scope"]
        next unless scope &&
          scope.values_at("status", "runtime_comparison") == ["proved", "matched"]

        instruction_digest = scope["instruction_sha256"]
        raw_instruction_digest = scope["raw_instruction_sha256"]
        next unless [instruction_digest, raw_instruction_digest].all? do |value|
          String === value && /\A[0-9a-f]{64}\z/.match?(value)
        end
        next unless rows.first["instruction_sha256"] == instruction_digest &&
          rows.first["raw_instruction_sha256"] == raw_instruction_digest

        event["trim_observation"] = {
          "status" => "observed",
          "scope" => "trimmed_eval_instructions",
          "candidate_unit" => matching_ids.first,
          "chain_sha256" => chain.fetch("sha256")
        }
      end
    end
  end
end
