# frozen_string_literal: true

require "digest"
require_relative "gen_trim_observation"
require_relative "gen_trim_decode"
require_relative "gen_guard_runtime"

require_relative "gen_trim_selection"

module RailsFormal
  module GenTrimCaller
    module_function

    def bind(scan, doc, candidates)
      GenTrimObservation.bind(scan, doc, candidates)
      file_sites = Hash.new { |h, k| h[k] = [] }
      scan.units.each do |unit|
        next unless unit["origin"] == "file"

        unit.fetch("dynamic").each do |site|
          next unless site["kind"] == "eval"

          key = unit.values_at("path", "sha256") + site.values_at("line", "node_id")
          file_sites[key] << [unit, site]
        end
      end
      cache = {}
      proofs = {}
      doc.fetch("events").each do |event|
        event.delete("trim_selection")
        event.delete("trim_caller")
        next unless event.dig("trim_observation", "status") == "observed"

        key = event.dig("caller")&.values_at("path", "sha256", "line", "node_id")
        next unless key

        sites = file_sites.fetch(key, [])
        next unless sites.one?

        _, site = sites.first
        decode = site["trim_decode"]
        bytecode = site["trim_bytecode"]
        next unless decode&.fetch("status", nil) == "proved"
        next unless bytecode&.fetch("status", nil) == "proved"

        builder = scan.trim_bytecode[site.object_id]
        next unless builder

        unless cache.key?(site.object_id)
          code = builder.build(site, scan.units,
            scan.trim_rows[site.object_id], scan.trim_links[site.object_id])
          next unless code
          certificate = GenTrimDecode.certificate(builder.sequence, code)
          next unless certificate
          cache[site.object_id] = [
            Digest::SHA256.hexdigest(certificate),
            Digest::SHA256.hexdigest(code)
          ]
        end

        decode_sha256, bytecode_sha256 = cache.fetch(site.object_id)
        next unless decode["sha256"] == decode_sha256
        next unless bytecode["sha256"] == bytecode_sha256

        digest = GenGuardRuntime.digest(builder.sequence)
        next unless digest && digest == event.dig("guard_frame", "iseq_sha256")

        event["trim_caller"] = {
          "status" => "observed",
          "iseq_sha256" => digest,
          "decode_sha256" => decode["sha256"]
        }
        event["trim_selection"] = GenTrimSelection.compare(site, event) do |source|
          key = Digest::SHA256.hexdigest(source)
          proofs[key] ||= yield(source, key) if block_given?
        end
      end
    end
  end
end
