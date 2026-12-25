# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "set"
require "time"

module RailsFormal
  # #28 Independent evaluation support for LLM atom proposals.
  #
  # The module keeps a pre-generation split manifest, normalizes rows before
  # hashing, detects duplicates/renames/order changes and same-entity or
  # same-trace splits, records who read final-holdout labels, and requires
  # execution provenance for an intervention to count as `supported`.
  module PolicyExpressionEvaluation
    ROW_METADATA_KEYS = %w[example example_id row_id id path].freeze
    DATASET_NAMES = %w[training exploration holdout intervention].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/

    module_function

    def rows(dataset)
      return [] if dataset.nil?

      value = dataset.is_a?(Hash) ? dataset["rows"] : dataset
      Array(value)
    end

    # Normalize JSON-shaped values so deep copies, row order, and changed
    # example/row identifiers do not produce a different dataset digest.
    def normalize_scalar(value)
      case value
      when String
        text = value.strip
        if text.match?(/\ASet\(.*\)\z/m)
          elements = text.delete_prefix("Set(").delete_suffix(")").split(",").map(&:strip).reject(&:empty?)
          normalized = elements.map { |element| normalize_scalar(element) }
          return "Set(#{normalized.sort_by { |item| JSON.generate(item) }.map { |item| set_element_source(item) }.join(', ')})"
        end
        begin
          JSON.parse(text)
        rescue JSON::ParserError
          value
        end
      when Set
        normalize_scalar("Set(#{value.to_a.join(', ')})")
      when Array
        value.map { |item| normalize_scalar(item) }
      else
        value
      end
    end

    def set_element_source(value)
      case value
      when String then JSON.generate(value)
      when true, false then value.to_s
      else value.to_s
      end
    end

    def normalized_row(row, value_ignore: [])
      values = row.fetch("values").reject { |name, _value| Array(value_ignore).map(&:to_s).include?(name.to_s) }
      {
        "values" => values.map { |name, value| [name.to_s, normalize_scalar(value)] }.sort_by(&:first).to_h,
        "result" => normalize_scalar(row["result"])
      }
    end

    def row_digest(row, value_ignore: [])
      Digest::SHA256.hexdigest(JSON.generate(normalized_row(row, value_ignore: value_ignore)))
    end

    def dataset_digest(dataset, value_ignore: [])
      Digest::SHA256.hexdigest(JSON.generate(rows(dataset).map { |row| row_digest(row, value_ignore: value_ignore) }.sort))
    end

    def row_digests(dataset, value_ignore: [])
      rows(dataset).map { |row| row_digest(row, value_ignore: value_ignore) }
    end

    def group_values(dataset, fields)
      fields = Array(fields).map(&:to_s)
      return Set.new if fields.empty?

      rows(dataset).flat_map do |row|
        fields.filter_map do |field|
          value = row.key?(field) ? row[field] : row.dig("values", field)
          "#{field}=#{value}" unless value.nil?
        end
      end.to_set
    end

    def dataset_summary(dataset, value_ignore: [])
      digests = row_digests(dataset, value_ignore: value_ignore)
      {
        "row_count" => digests.length,
        "unique_row_count" => digests.uniq.length,
        "sha256" => dataset_digest(dataset, value_ignore: value_ignore),
        "row_digests" => digests
      }
    end

    # Build the manifest before any candidate generation. The caller is
    # responsible for persisting it; verification later compares every dataset
    # digest and the access record.
    def build_manifest(training:, holdout:, exploration: nil, intervention: nil, seed:,
                       provenance:, created_at: Time.now.utc, entity_fields: [], trace_fields: [],
                       access: nil)
      datasets = {
        "training" => dataset_summary(training),
        "exploration" => dataset_summary(exploration),
        "holdout" => dataset_summary(holdout),
        "intervention" => intervention.nil? ? nil : dataset_summary(intervention)
      }.compact
      {
        "schema_version" => 1,
        "kind" => "rails_formal_split_manifest",
        "created_at" => created_at.utc.iso8601,
        "seed" => seed,
        "provenance" => provenance,
        "entity_fields" => Array(entity_fields),
        "trace_fields" => Array(trace_fields),
        "datasets" => datasets,
        "access" => access
      }
    end

    def manifest_digest(manifest)
      Digest::SHA256.hexdigest(JSON.generate(manifest))
    end

    # Verify a split against a pre-generation manifest. Missing manifest,
    # missing access record, duplicate data, label leakage, or any manifest
    # digest mismatch keeps the split incomplete/leaked, never independent.
    def verify_split(training:, holdout:, exploration: nil, intervention: nil, manifest: nil,
                     entity_fields: nil, trace_fields: nil, access: nil, value_ignore: [])
      issues = []
      if manifest.nil?
        issues << "split manifest was not fixed before generation"
        manifest = build_manifest(
          training: training, holdout: holdout, exploration: exploration, intervention: intervention,
          seed: nil, provenance: nil, entity_fields: entity_fields || [], trace_fields: trace_fields || []
        )
      end
      entity_fields = entity_fields.nil? ? Array(manifest["entity_fields"]) : Array(entity_fields)
      trace_fields = trace_fields.nil? ? Array(manifest["trace_fields"]) : Array(trace_fields)
      access = access || manifest["access"]

      issues << "training dataset is empty" if rows(training).empty?
      issues << "holdout dataset is empty" if rows(holdout).empty?
      issues << "split manifest has no seed" if manifest["seed"].nil? || manifest["seed"].to_s.strip.empty?
      issues << "split manifest has no provenance" unless provenance_present?(manifest["provenance"])
      issues << "split manifest has no created_at" if manifest["created_at"].to_s.strip.empty?

      train_digest = dataset_digest(training, value_ignore: value_ignore)
      holdout_digest = dataset_digest(holdout, value_ignore: value_ignore)
      exploration_digest = dataset_digest(exploration, value_ignore: value_ignore)
      train_rows = row_digests(training, value_ignore: value_ignore)
      holdout_rows = row_digests(holdout, value_ignore: value_ignore)
      exploration_rows = row_digests(exploration, value_ignore: value_ignore)

      issues << "training and holdout have the same dataset digest" if train_digest == holdout_digest
      overlap = train_rows & holdout_rows
      issues << "training and holdout reuse #{overlap.uniq.length} identical row(s)" unless overlap.empty?
      issues << "holdout contains duplicate rows" if holdout_rows.length != holdout_rows.uniq.length
      if exploration && !exploration_rows.empty?
        selection_overlap = exploration_rows & holdout_rows
        issues << "selection/exploration set overlaps the final holdout by #{selection_overlap.uniq.length} row(s)" unless selection_overlap.empty?
      end

      { "entity_fields" => entity_fields, "trace_fields" => trace_fields }.each do |kind, fields|
        training_groups = group_values(training, fields)
        holdout_groups = group_values(holdout, fields)
        shared = training_groups & holdout_groups
        label = kind == "trace_fields" ? "trace" : "entity"
        issues << "#{label} overlap between training and holdout: #{shared.to_a.sort.first(5).join(', ')}" unless shared.empty?
      end

      expected = manifest["datasets"] || {}
      {
        "training" => [training, train_digest],
        "exploration" => [exploration, exploration_digest],
        "holdout" => [holdout, holdout_digest],
        "intervention" => [intervention, intervention.nil? ? nil : dataset_digest(intervention, value_ignore: value_ignore)]
      }.each do |name, (dataset, digest)|
        next if dataset.nil?

        declared = expected.dig(name, "sha256")
        issues << "manifest #{name} digest does not match the supplied data" if declared && declared != digest
        issues << "manifest has no #{name} dataset" if declared.nil?
      end
      if access.nil?
        issues << "holdout access record is missing"
      else
        if manifest["access"].is_a?(Hash) && manifest["access"] != access
          issues << "holdout access record differs from the fixed manifest"
        end
        issues << "candidate generation read final-holdout labels" if access["generation_used_holdout_labels"] == true
        issues << "candidate selection/tuning read final-holdout labels" if access["selection_used_holdout_labels"] == true
        issues << "final holdout was not read for evaluation" unless access["evaluation_used_holdout_labels"] == true
      end

      leaked = issues.any? do |issue|
        issue.match?(/same dataset digest|reuse|duplicate rows|overlap|read final-holdout labels/)
      end
      incomplete = issues.any?
      {
        "schema_version" => 1,
        "kind" => "rails_formal_split_verification",
        "status" => leaked ? "leaked" : (incomplete ? "incomplete" : "verified"),
        "independent" => !incomplete,
        "issues" => issues.uniq,
        "datasets" => {
          "training" => { "rows" => rows(training).length, "sha256" => train_digest },
          "exploration" => { "rows" => rows(exploration).length, "sha256" => exploration_digest },
          "holdout" => { "rows" => rows(holdout).length, "sha256" => holdout_digest },
          "intervention" => { "rows" => rows(intervention).length,
                              "sha256" => intervention.nil? ? nil : dataset_digest(intervention, value_ignore: value_ignore) }
        },
        "manifest_sha256" => manifest_digest(manifest),
        "access" => access,
        "checks" => {
          "distinct_dataset_digests" => train_digest != holdout_digest,
          "row_disjoint" => overlap.empty?,
          "holdout_rows_unique" => holdout_rows.length == holdout_rows.uniq.length,
          "selection_disjoint" => exploration.nil? || (exploration_rows & holdout_rows).empty?,
          "label_access_separated" => access.is_a?(Hash) && access["generation_used_holdout_labels"] != true &&
                                      access["selection_used_holdout_labels"] != true &&
                                      access["evaluation_used_holdout_labels"] == true
        },
        "limitations" => [
          "Digests prove byte-equivalence after normalization, not statistical independence.",
          "The access record is an assertion by the caller; it is not proof that a model prompt never saw the labels.",
          "Group overlap is checked only for the declared entity/trace fields."
        ]
      }
    end

    def provenance_present?(provenance)
      return false if provenance.nil?
      return !provenance.to_s.strip.empty? if provenance.is_a?(String)

      provenance.is_a?(Hash) && provenance.any? { |_key, value| !value.to_s.strip.empty? }
    end

    # A `supported` self-report is not evidence. The record must carry a real
    # execution, an artifact digest, and runner provenance. When `root` is
    # supplied the artifact digest is re-read from disk.
    def verify_intervention_records(records, root: nil)
      return { "status" => "not_observed", "atoms" => {}, "issues" => [] } if records.nil?

      verified = {}
      issues = []
      records.each do |atom, record|
        record = {} unless record.is_a?(Hash)
        status = record["status"].to_s
        if status == "proxy"
          verified[atom] = record.merge("verified_status" => "proxy")
          next
        end
        unless status == "supported"
          verified[atom] = record.merge("verified_status" => status.empty? ? "unverified" : status)
          next
        end

        evidence = record["evidence"]
        errors = []
        unless evidence.is_a?(Hash)
          errors << "supported is self-reported without execution evidence"
        else
          execution = evidence["execution"]
          unless execution.is_a?(Hash) && execution["exit_status"].to_i.zero? && execution["skipped"] != true &&
                 !Array(execution["command"]).empty?
            errors << "intervention execution is missing, failed, or skipped"
          end
          artifact = evidence["artifact"]
          unless artifact.is_a?(Hash) && artifact["path"].to_s.strip != "" && artifact["sha256"].to_s.match?(HASH_PATTERN)
            errors << "intervention artifact path/digest is missing"
          else
            if root
              absolute = File.expand_path(artifact["path"], root)
              if !File.file?(absolute)
                errors << "intervention artifact is missing: #{artifact['path']}"
              elsif Digest::SHA256.file(absolute).hexdigest != artifact["sha256"]
                errors << "intervention artifact digest is stale: #{artifact['path']}"
              end
            end
          end
          errors << "intervention has no runner provenance" unless provenance_present?(evidence["provenance"])
        end
        if errors.empty?
          verified[atom] = record.merge("verified_status" => "supported")
        else
          issues.concat(errors)
          verified[atom] = record.merge("verified_status" => "self_reported_supported", "issues" => errors)
        end
      end
      statuses = verified.values.map { |record| record["verified_status"] }
      status = if statuses.empty?
        "not_applicable_no_extra_atoms"
      elsif statuses.any? { _1 == "proxy" }
        "proxy_atom_used"
      elsif statuses.any? { _1 == "refuted" }
        "refuted"
      elsif statuses.all? { _1 == "supported" }
        "supported"
      elsif statuses.any? { _1 == "self_reported_supported" }
        "self_reported_supported"
      else
        "unverified"
      end
      { "status" => status, "atoms" => verified, "issues" => issues.uniq }
    end

    # Run a neutral intervention command and persist its output. This makes a
    # `supported` record carry actual execution provenance instead of a flag.
    def record_intervention(atom:, command:, root:, run_id:, provenance:, name: "intervention")
      directory = File.join(root, "tmp", "rails_formal_interventions")
      FileUtils.mkdir_p(directory)
      output, status = Open3.capture2e(*Array(command))
      path = File.join(directory, "#{run_id}.json")
      File.write(path, JSON.pretty_generate({
        "kind" => "rails_formal_intervention_run", "run_id" => run_id,
        "command" => Array(command), "exit_status" => status.exitstatus,
        "output" => output, "provenance" => provenance
      }))
      relative = path.delete_prefix(File.expand_path(root) + File::SEPARATOR)
      {
        "status" => status.success? ? "supported" : "refuted",
        "evidence" => {
          "kind" => "intervention_run",
          "run_id" => run_id,
          "execution" => { "command" => Array(command), "exit_status" => status.exitstatus, "skipped" => false },
          "artifact" => { "path" => relative, "sha256" => Digest::SHA256.file(path).hexdigest },
          "provenance" => provenance
        }
      }
    end
  end
end
