# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "securerandom"
require "time"
require "tmpdir"
require "timeout"
require_relative "stable_digest"

module RailsFormal
  # #49 boundary/composition report plus the bounded bidirectional checks used by
  # #48. It checks that theorem names in the machine-readable boundary manifest
  # are declared in a Lean source, composes the proved/conditional/differential
  # segments without merging them into one unqualified claim, and can execute the
  # same reduced business spec through a compiler-free and a compiler-backed
  # path. A declaration link is never reported as a re-checked proof.
  module Architecture
    class InvalidBoundaries < ArgumentError; end

    REQUIRED_LAYERS = {
      "evidence" => "What is observed or cited before interpretation.",
      "common_ir" => "The shared intermediate representation the tools exchange.",
      "formal_spec" => "The reduced, machine-checkable business property.",
      "verification" => "The property/model/proof checker and its assumptions.",
      "compiler" => "The source-to-IR and IR-to-source translation steps.",
      "implementation_replay" => "Executing the generated or native implementation at its boundary.",
      "comprehension" => "What a human or agent can read and review, and what remains external."
    }.freeze
    LAYER_TRUST = %w[untrusted tested proved contract unverifiable].freeze
    ASSUMPTION_KINDS = %w[proved kernel_checked tested contract assumed unverifiable].freeze
    STATUS_RANK = %w[S0 S1 S2 S3 S4 S5].freeze

    module_function

    def report(boundaries, root: Dir.pwd, sources: nil)
      levels = boundaries.fetch("compiler_levels")
      raise InvalidBoundaries, "compiler_levels must be a nonempty object" unless levels.is_a?(Hash) && !levels.empty?
      files = sources || lean_sources(root)
      text = files.select { |path| File.file?(path) }.map { |path| File.read(path, encoding: "utf-8") }.join("\n")
      rows = levels.map do |key, level|
        theorems = Array(level.dig("proved_in_lean", "key_theorems"))
        missing = theorems.reject { |theorem| declared?(text, theorem) }
        {
          "level" => key,
          "name" => level["name"],
          "theorem_count" => theorems.length,
          "missing_theorems" => missing,
          "proved_modules" => Array(level.dig("proved_in_lean", "lean_modules")),
          "unproved_boundaries" => Array(level["unproved_boundaries"]),
          "status" => missing.empty? ? "linked" : "broken"
        }
      end
      layers = boundaries["layer_boundaries"] ? layer_report(boundaries.fetch("layer_boundaries"), root: root) : nil
      composition = boundaries["composition_chains"] ? composition_report(boundaries.fetch("composition_chains"), root: root, sources: files) : nil

      level_status = rows.all? { |row| row.fetch("status") == "linked" } ? "linked" : "broken"
      overall = overall_status(level_status, layers, composition)
      {
        "schema_version" => 1,
        "kind" => "rails_formal_architecture_composition",
        "levels" => rows,
        "chains" => chain(rows),
        "layer_boundaries" => layers,
        "composition" => composition,
        "status" => level_status,
        "overall_status" => overall,
        "guarantee_composition" => {
          "proved_segments" => rows.sum { |row| row.fetch("theorem_count") - row.fetch("missing_theorems").length },
          "conditional_segments" => rows.flat_map { |row| row.fetch("unproved_boundaries") }.length,
          "layer_count" => layers ? layers.fetch("layers").length : 0,
          "composition_chain_count" => composition ? composition.fetch("chains").length : 0,
          "unproved_assumptions" => composition ? composition.fetch("unproved_assumptions").length : 0,
          "note" => "Theorem declarations and their boundary labels are composed; the unproved boundaries remain explicit."
        },
        "limitations" => [
          "A declared theorem name is not a re-check of its proof in this report; test/verify_proofs.lean remains the axiom gate.",
          "A composition chain lists the assumptions that each semantics-preservation theorem needs; it is not a new end-to-end theorem.",
          "Unmodelled Ruby, Gem, and DB behavior remains in unproved_boundaries or contract/unverifiable assumptions."
        ]
      }
    end

    def lean_sources(root)
      Dir.glob(File.join(root, "{LeanRuby,Rails,ImportedExamples,Examples}/**/*.lean")) +
        Dir.glob(File.join(root, "RubyLeanBridge.lean")) +
        Dir.glob(File.join(root, "RubyLeanBridge/**/*.lean")) +
        Dir.glob(File.join(root, "vendor/ruby-lean/books/**/*.lean"))
    end

    def overall_status(level_status, layers, composition)
      return "broken" if level_status == "broken"
      return "broken" if layers && layers.fetch("status") == "broken"
      return "broken" if composition && composition.fetch("status") == "broken"
      return "linked_with_contracts" if composition && composition.fetch("status") == "conditional"
      return "linked_with_contracts" if layers && layers.fetch("layers").any? { |layer| %w[contract unverifiable untrusted].include?(layer.fetch("trust")) }

      "linked"
    end

    def layer_report(document, root:)
      raise InvalidBoundaries, "layer_boundaries must be an object" unless document.is_a?(Hash)

      missing = REQUIRED_LAYERS.keys - document.keys
      unknown = document.keys - REQUIRED_LAYERS.keys
      raise InvalidBoundaries, "layer_boundaries is missing: #{missing.join(', ')}" unless missing.empty?
      raise InvalidBoundaries, "layer_boundaries has unknown layers: #{unknown.join(', ')}" unless unknown.empty?

      rows = document.map do |key, layer|
        raise InvalidBoundaries, "layer #{key} must be an object" unless layer.is_a?(Hash)

        trust = layer.fetch("trust")
        unless LAYER_TRUST.include?(trust)
          raise InvalidBoundaries, "layer #{key} has unknown trust #{trust.inspect}"
        end
        artifacts = Array(layer.fetch("artifacts")).map { |artifact| artifact_status(artifact, root: root) }
        status = artifacts.all? { |artifact| artifact.fetch("exists") && !artifact.fetch("stale") } ? "linked" : "broken"
        {
          "layer" => key,
          "question" => REQUIRED_LAYERS.fetch(key),
          "role" => layer["role"],
          "trust" => trust,
          "inputs" => Array(layer["inputs"]),
          "outputs" => Array(layer["outputs"]),
          "handoff" => layer["handoff"],
          "artifacts" => artifacts,
          "status" => status
        }
      end
      {
        "layers" => rows,
        "status" => rows.all? { |row| row.fetch("status") == "linked" } ? "linked" : "broken",
        "unverifiable_layers" => rows.select { |row| %w[contract unverifiable].include?(row.fetch("trust")) }.map { |row| row.fetch("layer") }
      }
    end

    def composition_report(document, root:, sources:)
      raise InvalidBoundaries, "composition_chains must be an object" unless document.is_a?(Hash) && !document.empty?

      text = sources.select { |path| File.file?(path) }.map { |path| File.read(path, encoding: "utf-8") }.join("\n")
      chains = document.map do |id, raw|
        compose_chain(id, raw, root: root, text: text)
      end
      unproved = chains.flat_map { |chain| chain.fetch("unproved_assumptions") }
      {
        "chains" => chains,
        "unproved_assumptions" => unproved,
        "status" => if chains.any? { |chain| chain.fetch("status") == "broken" }
          "broken"
        elsif chains.any? { |chain| chain.fetch("status") == "conditional" }
          "conditional"
        else
          "declaration_linked"
        end,
        "note" => "Chains compose theorem declarations and their assumption ledgers; proof re-checking stays in the axiom/proof gate."
      }
    end

    def compose_chain(id, raw, root:, text:)
      raise InvalidBoundaries, "chain #{id} must be an object" unless raw.is_a?(Hash)

      claim = raw.fetch("claim")
      %w[id property boundary].each do |key|
        raise InvalidBoundaries, "chain #{id} claim is missing #{key}" if claim[key].to_s.strip.empty?
      end
      segments = raw.fetch("segments")
      raise InvalidBoundaries, "chain #{id} needs at least one segment" unless segments.is_a?(Array) && !segments.empty?

      rows = segments.map do |segment|
        raise InvalidBoundaries, "chain #{id} segment must be an object" unless segment.is_a?(Hash)

        theorem = segment["theorem"]
        theorem_missing = theorem && !declared?(text, theorem)
        evidence = Array(segment["evidence"]).map { |artifact| artifact_status(artifact, root: root) }
        assumptions = Array(segment["assumptions"]).map do |assumption|
          raise InvalidBoundaries, "chain #{id} assumption must be an object" unless assumption.is_a?(Hash)

          kind = assumption.fetch("kind")
          unless ASSUMPTION_KINDS.include?(kind)
            raise InvalidBoundaries, "chain #{id} assumption has unknown kind #{kind.inspect}"
          end
          raise InvalidBoundaries, "chain #{id} assumption needs text" if assumption["text"].to_s.strip.empty?

          assumption.merge("discharged" => %w[proved kernel_checked].include?(kind))
        end
        replay = segment["kernel_replay"] ? artifact_status(segment.fetch("kernel_replay"), root: root) : nil
        broken = theorem_missing || evidence.any? { |artifact| !artifact.fetch("exists") } || (replay && !replay.fetch("exists"))
        status = if broken
          "broken"
        elsif assumptions.any? { |assumption| !assumption.fetch("discharged") }
          "conditional"
        else
          "declaration_linked"
        end
        {
          "id" => segment.fetch("id", "unnamed"),
          "from" => segment["from"],
          "to" => segment["to"],
          "theorem" => theorem,
          "theorem_declared" => theorem.nil? || !theorem_missing,
          "theorem_missing" => theorem_missing,
          "evidence" => evidence,
          "assumptions" => assumptions,
          "kernel_replay" => replay,
          "kernel_replay_verified" => replay ? replay.fetch("exists") : false,
          "status" => status
        }
      end
      unproved = rows.flat_map do |row|
        row.fetch("assumptions").reject { |assumption| assumption.fetch("discharged") }.map do |assumption|
          { "segment" => row.fetch("id"), "kind" => assumption.fetch("kind"), "text" => assumption.fetch("text") }
        end
      end
      status = if rows.any? { |row| row.fetch("status") == "broken" }
        "broken"
      elsif unproved.any?
        "conditional"
      elsif rows.select { |row| row["theorem"] }.all? { |row| row.fetch("kernel_replay_verified") }
        "declaration_linked"
      else
        "conditional"
      end
      {
        "id" => id,
        "claim" => claim,
        "scope" => raw["scope"],
        "segments" => rows,
        "unproved_assumptions" => unproved,
        "status" => status,
        "proof_rechecked" => rows.select { |row| row["theorem"] }.all? { |row| row.fetch("kernel_replay_verified") },
        "claim_is_new_theorem" => false,
        "note" => "The chain composes existing theorem declarations and assumption ledgers; it does not create a new end-to-end theorem."
      }
    end

    def artifact_status(artifact, root:)
      path, digest = case artifact
      when String
        [artifact, nil]
      when Hash
        [artifact["path"], artifact["sha256"]]
      else
        raise InvalidBoundaries, "artifact must be a path or an object"
      end
      raise InvalidBoundaries, "artifact path is missing" if path.to_s.strip.empty?

      absolute = File.expand_path(path, root)
      inside = absolute.start_with?("#{File.expand_path(root)}/")
      exists = inside && File.file?(absolute)
      raw = exists ? Digest::SHA256.file(absolute).hexdigest : nil
      lf = exists ? Digest::SHA256.hexdigest(File.binread(absolute).gsub("\r\n", "\n")) : nil
      stale = exists && digest && digest != raw && digest != lf
      {
        "path" => path,
        "exists" => exists,
        "sha256" => raw,
        "sha256_lf" => lf,
        "pin" => digest,
        "stale" => stale
      }
    end

    # ------------------------------------------------------- bounded dual paths

    # Runs the same reduced business spec through every declared runtime path,
    # checks the expected outcome, and (when configured) asks Lean to prove the
    # corresponding expressions. The report distinguishes a runtime-match from
    # a kernel-checked claim.
    def dual_path(spec, root: Dir.pwd, runner: nil, lean_runner: nil, spec_path: nil,
                  attestation_key: nil, run_id: nil, clock: nil)
      validate_spec!(spec)
      paths = spec.fetch("paths")
      vectors = spec.fetch("vectors")
      runner ||= method(:default_runner)
      clock ||= -> { Time.now.utc.iso8601(6) }
      run_id ||= SecureRandom.uuid
      spec_digest = StableDigest.sha256(spec)
      spec_file_digest = if spec_path
        absolute = File.expand_path(spec_path, root)
        File.file?(absolute) ? StableDigest.file_sha256(absolute, normalize_newlines: true) : nil
      end
      property_rows = Array(spec.dig("reduced_spec", "properties"))
      property_ids = property_rows.map { |row| row.fetch("id") }
      property_theorems = property_rows.map { |row| row.fetch("theorem") }
      lean = check_lean(spec, root: root, lean_runner: lean_runner)
      lean_digest = StableDigest.sha256(lean)
      results = paths.to_h do |id, config|
        selected = vectors.select do |vector|
          precondition = vector["precondition"]
          precondition.nil? || precondition.fetch("path") == id
        end
        started_at = clock.call
        result = run_path(id, config, selected, root: root, runner: runner)
        finished_at = clock.call
        attestation = build_execution_attestation(
          id, config, selected, result,
          spec: spec, spec_path: spec_path, spec_digest: spec_digest,
          spec_file_digest: spec_file_digest, property_ids: property_ids,
          property_theorems: property_theorems, vectors: vectors,
          lean: lean, lean_digest: lean_digest,
          root: root, run_id: run_id, started_at: started_at,
          finished_at: finished_at, attestation_key: attestation_key
        )
        [id, result.merge("execution" => attestation)]
      end
      runtime = compare_paths(paths, vectors, results)
      scope = guarantee_scope(spec["guarantee_scope"])
      comparison = comparison_report(spec["comparison"])
      status = overall_dual_status(runtime, lean, results)
      {
        "schema_version" => 1,
        "kind" => "rails_formal_dual_path_evaluation",
        "spec_id" => spec.fetch("spec_id"),
        "spec" => {
          "path" => spec_path,
          "sha256" => spec_digest,
          "file_sha256" => spec_file_digest,
          "spec_id" => spec.fetch("spec_id"),
          "property_ids" => property_ids,
          "property_theorems" => property_theorems,
          "input_domain_sha256" => StableDigest.sha256(vectors)
        },
        "run_id" => run_id,
        "claim" => spec.fetch("claim"),
        "paths" => results,
        "runtime" => runtime,
        "lean" => lean,
        "guarantee_scope" => scope,
        "comparison" => comparison,
        "status" => status,
        "dependencies" => dependency_versions(root),
        "repository" => repository_state(root),
        "limitations" => [
          "Equivalence is claimed only over the recorded vectors and the reduced spec, not over arbitrary Ruby or arbitrary inputs.",
          "A runtime match is differential evidence; only the Lean result is kernel-checked, and only within the imported/generated subset.",
          "Generated code depends on the printer/runtime guards; those remain tested or contract boundaries and are listed in guarantee_scope.",
          "Unsupported Ruby, Gem, DB, and OS behavior is not silently promoted to proved."
        ]
      }
    end

    # Execution attestation for one runtime path. It binds the exact spec
    # content, target properties, input domain, implementation/generated
    # artifact, harness, dependency versions, repository commit, command,
    # measured results, and output hashes. A status string alone is never an
    # attestation.
    def build_execution_attestation(id, config, selected, result, spec:, spec_path:,
                                    spec_digest:, spec_file_digest:, property_ids:,
                                    property_theorems:, vectors:, lean:, lean_digest:,
                                    root:, run_id:, started_at:, finished_at:,
                                    attestation_key: nil)
      payload = {
        "kind" => "rails_formal_path_execution_attestation",
        "run_id" => "#{run_id}/#{id}",
        "path_id" => id,
        "spec" => {
          "path" => spec_path,
          "spec_id" => spec.fetch("spec_id"),
          "sha256" => spec_digest,
          "file_sha256" => spec_file_digest,
          "property_ids" => property_ids,
          "property_theorems" => property_theorems
        },
        "input_domain" => {
          "full_vectors_sha256" => StableDigest.sha256(vectors),
          "vectors_sha256" => StableDigest.sha256(selected),
          "vector_ids" => selected.map { |vector| vector.fetch("id") },
          "precondition_ids" => selected.select { |vector| vector["precondition"] }
                                        .map { |vector| vector.fetch("id") }
        },
        "implementation" => artifact_binding(config.fetch("artifact"), config["sha256"], root),
        "harness" => artifact_binding(config.fetch("harness"), config["harness_sha256"], root),
        "dependencies" => dependency_versions(root),
        "repository" => repository_state(root),
        "command" => result["command"],
        "started_at" => started_at,
        "finished_at" => finished_at,
        "exit_status" => result["exit_status"],
        "path_status" => result["status"],
        "lean_check" => {
          "status" => lean["status"],
          "sha256" => lean_digest,
          "vectors_proved" => lean["vectors_proved"]
        },
        "results_sha256" => StableDigest.sha256(Array(result["results"])),
        "stdout_sha256" => result["stdout_sha256"],
        "stderr_sha256" => result["stderr_sha256"],
        "output_sha256" => StableDigest.sha256(
          "status" => result["status"],
          "results" => Array(result["results"]),
          "stdout_sha256" => result["stdout_sha256"],
          "stderr_sha256" => result["stderr_sha256"]
        )
      }
      payload["signature"] = StableDigest.signature(payload, attestation_key) unless
        attestation_key.to_s.empty?
      payload
    end

    def artifact_binding(path, declared_sha256, root)
      absolute = File.expand_path(path, root)
      exists = File.file?(absolute)
      digest = exists ? StableDigest.file_sha256(absolute, normalize_newlines: true) : nil
      {
        "path" => path,
        "declared_sha256" => declared_sha256,
        "sha256" => digest,
        "exists" => exists
      }
    end

    def dependency_versions(root)
      toolchain = File.join(root, "lean-toolchain")
      runtime = File.join(root, "rails_example/app/verified/lean_runtime.rb")
      runtime_version = if File.file?(runtime)
        File.read(runtime, encoding: "utf-8")[/RUNTIME_VERSION\s*=\s*(\d+)/, 1]
      end
      {
        "ruby" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "lean_toolchain" => File.file?(toolchain) ? File.read(toolchain, encoding: "utf-8").strip : nil,
        "generated_runtime_version" => runtime_version
      }
    end

    def repository_state(root)
      commit, _stderr, status = Open3.capture3("git", "rev-parse", "HEAD", chdir: root)
      dirty, _dirty_stderr, dirty_status = Open3.capture3("git", "status", "--porcelain", chdir: root)
      return { "commit" => nil, "dirty" => nil } unless status.success? && dirty_status.success?

      { "commit" => commit.strip, "dirty" => !dirty.strip.empty? }
    rescue Errno::ENOENT
      { "commit" => nil, "dirty" => nil }
    end

    def validate_spec!(spec)
      raise InvalidBoundaries, "spec must be an object" unless spec.is_a?(Hash)

      %w[schema_version spec_id claim paths vectors].each do |key|
        raise InvalidBoundaries, "spec is missing #{key}" unless spec.key?(key)
      end
      claim = spec.fetch("claim")
      raise InvalidBoundaries, "claim must be an object" unless claim.is_a?(Hash)
      %w[id property scope].each do |key|
        raise InvalidBoundaries, "claim is missing #{key}" if claim[key].to_s.strip.empty?
      end
      paths = spec.fetch("paths")
      raise InvalidBoundaries, "paths must be a nonempty object" unless paths.is_a?(Hash) && !paths.empty?
      paths.each do |id, config|
        %w[artifact sha256 harness harness_sha256].each do |key|
          raise InvalidBoundaries, "path #{id} is missing #{key}" if config[key].to_s.strip.empty?
        end
      end
      vectors = spec.fetch("vectors")
      raise InvalidBoundaries, "vectors must be a nonempty array" unless vectors.is_a?(Array) && !vectors.empty?
      ids = vectors.map { |vector| vector.fetch("id", nil) }
      raise InvalidBoundaries, "every vector needs an id" if ids.any? { |id| id.to_s.strip.empty? }
      raise InvalidBoundaries, "vector ids must be unique" unless ids.uniq.length == ids.length
    end

    def run_path(id, config, vectors, root:, runner:)
      artifact = artifact_status({ "path" => config.fetch("artifact"), "sha256" => config.fetch("sha256") }, root: root)
      harness = artifact_status({ "path" => config.fetch("harness"), "sha256" => config.fetch("harness_sha256") }, root: root)
      if !artifact.fetch("exists") || artifact.fetch("stale") || !harness.fetch("exists") || harness.fetch("stale")
        return {
          "id" => id,
          "role" => config["role"],
          "status" => "broken",
          "artifact" => artifact,
          "harness" => harness,
          "results" => [],
          "exit_status" => nil,
          "error" => "artifact or harness is missing or stale"
        }
      end
      theorem_links = theorem_links(config, root: root)
      outcome = runner.call(id, config, vectors, root)
      {
        "id" => id,
        "role" => config["role"],
        "boundary" => config["boundary"],
        "artifact" => artifact,
        "harness" => harness,
        "theorem_links" => theorem_links,
        "status" => theorem_links.fetch("header_linked") ? outcome.fetch("status", "ok") : "broken",
        "results" => outcome.fetch("results", []),
        "command" => sanitize_command(outcome["command"], root: root),
        "exit_status" => outcome["exit_status"],
        "stdout_sha256" => outcome["stdout_sha256"],
        "stderr_sha256" => outcome["stderr_sha256"],
        "error" => outcome["error"]
      }
    end

    def theorem_links(config, root:)
      theorems = Array(config["proved_theorems"])
      return { "required" => theorems, "missing" => [], "header_linked" => true } if theorems.empty?

      source = config["lean_source"].to_s
      source_path = File.join(root, source)
      raise InvalidBoundaries, "lean_source is missing: #{source}" unless File.file?(source_path)

      source_text = File.read(source_path, encoding: "utf-8")
      generated_text = File.read(File.join(root, config.fetch("artifact")), encoding: "utf-8")
      missing = theorems.reject { |theorem| declared?(source_text, theorem) }
      header = generated_text.lines.take_while { |line| line.start_with?("#") }
      lists = header.filter_map { |line| line[/\A# Verified & erased theorems: (.+)$/, 1] }
      listed = lists.one? ? lists.first.split(",").map(&:strip) : []
      unlisted = theorems - listed
      {
        "required" => theorems,
        "missing" => missing,
        "unlisted_in_generated_header" => unlisted,
        "lean_source" => source,
        "header_linked" => missing.empty? && unlisted.empty?
      }
    end

    def compare_paths(paths, vectors, results)
      path_ids = paths.keys
      mismatches = []
      checked = 0
      precondition_checked = 0
      precondition_failures = []
      vectors.each do |vector|
        id = vector.fetch("id")
        if vector["precondition"]
          path_id = vector.dig("precondition", "path")
          expected_error = vector.dig("precondition", "error").to_s
          result = find_result(results.fetch(path_id), id)
          precondition_checked += 1
          actual_error = (result && result["error"]).to_s
          if actual_error.empty?
            precondition_failures << { "vector" => id, "path" => path_id, "reason" => "precondition violation was not detected" }
          elsif !expected_error.empty? && !actual_error.include?(expected_error)
            precondition_failures << { "vector" => id, "path" => path_id, "reason" => "raised #{actual_error}, expected #{expected_error}" }
          end
          next
        end
        values = {}
        path_ids.each do |path_id|
          result = find_result(results.fetch(path_id), id)
          if result.nil?
            mismatches << { "vector" => id, "path" => path_id, "reason" => "no result" }
          elsif result["error"]
            mismatches << { "vector" => id, "path" => path_id, "reason" => "unexpected #{result['error']}: #{result['message']}" }
          elsif result["value"] != vector["expected"]
            mismatches << { "vector" => id, "path" => path_id, "reason" => "expected #{vector['expected'].inspect}, got #{result['value'].inspect}" }
          else
            values[path_id] = result["value"]
          end
        end
        checked += 1
        if values.values.uniq.length > 1
          mismatches << { "vector" => id, "path" => "cross-path", "reason" => "paths disagree: #{values.inspect}" }
        end
      end
      status = if results.values.any? { |result| result.fetch("status") == "broken" }
        "broken"
      elsif results.values.any? { |result| result.fetch("status") != "ok" }
        "incomplete"
      elsif !mismatches.empty? || !precondition_failures.empty?
        "mismatch"
      else
        "equivalent"
      end
      {
        "status" => status,
        "vectors_checked" => checked,
        "preconditions_checked" => precondition_checked,
        "mismatches" => mismatches,
        "precondition_failures" => precondition_failures,
        "path_count" => path_ids.length
      }
    end

    def find_result(path_result, id)
      Array(path_result.fetch("results")).find { |result| result["id"] == id }
    end

    def sanitize_command(command, root:)
      return nil if command.nil?

      absolute_root = File.expand_path(root)
      Array(command).map do |part|
        text = part.to_s
        if text == RbConfig.ruby || text.match?(%r{[\\/]bin[\\/]ruby(\.exe)?\z})
          File.basename(text)
        elsif text.start_with?("#{absolute_root}/", "#{absolute_root}\\")
          text.delete_prefix(absolute_root).delete_prefix("/").delete_prefix("\\")
        elsif text.include?("rails-formal-path-") || text.include?(Dir.tmpdir)
          "<tmp>/#{File.basename(text)}"
        else
          text
        end
      end
    end

    def check_lean(spec, root:, lean_runner:)
      config = spec["lean"]
      return { "status" => "not_run", "checks" => [], "vectors_proved" => 0, "files_checked" => 0 } if config.nil?

      runner = lean_runner || method(:default_lean_runner)
      checks = Array(config["files"]).map do |file|
        absolute = File.join(root, file)
        raise InvalidBoundaries, "Lean proof file is missing: #{file}" unless File.file?(absolute)

        runner.call(absolute, root: root).merge("file" => file, "sha256" => Digest::SHA256.file(absolute).hexdigest)
      end
      vector_check = lean_vector_check(spec, config, root: root, runner: runner)
      checks << vector_check if vector_check
      status = if checks.empty?
        "not_run"
      elsif checks.any? { |check| check.fetch("status") == "failed" }
        "failed"
      elsif checks.any? { |check| check.fetch("status") == "unavailable" }
        "unavailable"
      elsif checks.all? { |check| check.fetch("status") == "passed" }
        "passed"
      else
        "not_run"
      end
      {
        "status" => status,
        "checks" => checks,
        "vectors_proved" => vector_check ? vector_check.fetch("proved") : 0,
        "files_checked" => Array(config["files"]).length
      }
    end

    def lean_vector_check(spec, config, root:, runner:)
      entries = spec.fetch("vectors").select { |vector| vector["lean_expr"] && vector["expected_lean"] }
      return nil if entries.empty?

      imports = Array(config["imports"])
      opens = Array(config["opens"])
      raise InvalidBoundaries, "Lean vector checks need at least one import" if imports.empty?

      body = +""
      imports.each { |name| body << "import #{name}\n" }
      opens.each { |name| body << "open #{name}\n" }
      body << "\n"
      entries.each do |vector|
        body << "example : #{vector.fetch('lean_expr')} = #{vector.fetch('expected_lean')} := by decide\n"
      end
      Dir.mktmpdir("rails-formal-lean-vectors-") do |directory|
        path = File.join(directory, "vectors.lean")
        File.write(path, body)
        result = runner.call(path, root: root)
        result.merge(
          "kind" => "generated_vectors",
          "proved" => result.fetch("status") == "passed" ? entries.length : 0,
          "vector_ids" => entries.map { |vector| vector.fetch("id") }
        )
      end
    end

    def guarantee_scope(document)
      return { "transformations" => [], "runtime" => [], "dependency_contracts" => [], "unsupported" => [] } if document.nil?
      raise InvalidBoundaries, "guarantee_scope must be an object" unless document.is_a?(Hash)

      %w[transformations runtime dependency_contracts].each do |key|
        Array(document[key]).each do |entry|
          raise InvalidBoundaries, "guarantee_scope #{key} entry must be an object" unless entry.is_a?(Hash)

          status = entry.fetch("status", nil)
          unless %w[proved kernel_checked tested contract assumed unverifiable not_run].include?(status)
            raise InvalidBoundaries, "guarantee_scope #{key} has unknown status #{status.inspect}"
          end
          if status == "proved" && entry["theorem"].to_s.strip.empty?
            raise InvalidBoundaries, "guarantee_scope #{key} cannot claim proved without a theorem"
          end
        end
      end
      {
        "transformations" => Array(document["transformations"]),
        "runtime" => Array(document["runtime"]),
        "dependency_contracts" => Array(document["dependency_contracts"]),
        "unsupported" => Array(document["unsupported"]),
        "unproved_count" => Array(document["transformations"]).count { |entry| !%w[proved kernel_checked].include?(entry["status"]) } +
                            Array(document["runtime"]).count { |entry| !%w[proved kernel_checked].include?(entry["status"]) } +
                            Array(document["dependency_contracts"]).count { |entry| !%w[proved kernel_checked].include?(entry["status"]) }
      }
    end

    def comparison_report(document)
      return nil if document.nil?

      strength = Array(document["assurance_strength"]).map do |entry|
        level = entry.fetch("level")
        raise InvalidBoundaries, "unknown assurance level #{level.inspect}" unless STATUS_RANK.include?(level)

        entry
      end
      {
        "comprehension" => document["comprehension"] || { "status" => "not_measured" },
        "assurance_strength" => strength,
        "defect_detection" => document["defect_detection"] || {},
        "note" => "Comprehension and human review stay external unless a measured study is supplied; the report never infers them from code size."
      }
    end

    # #49 bounded end-to-end composition. It joins one declared composition
    # chain with the executed dual-path report for the same reduced spec, keeps
    # the compiler-free and compiler-backed paths separate, and never presents
    # the linked declarations as a new kernel theorem.
    def end_to_end(boundaries, dual_report, chain_id:, root: Dir.pwd)
      raise InvalidBoundaries, "boundaries must be an object" unless boundaries.is_a?(Hash)
      raise InvalidBoundaries, "dual_report must be an object" unless dual_report.is_a?(Hash)

      raw = boundaries.fetch("composition_chains", {})[chain_id]
      raise InvalidBoundaries, "unknown composition chain #{chain_id.inspect}" if raw.nil?

      sources = lean_sources(root)
      text = sources.select { |path| File.file?(path) }.map { |path| File.read(path, encoding: "utf-8") }.join("\n")
      chain = compose_chain(chain_id, raw, root: root, text: text)
      paths = dual_report.fetch("paths", {})
      path_rows = paths.to_h do |id, path|
        [id, {
          "role" => path["role"],
          "boundary" => path["boundary"],
          "status" => path["status"],
          "theorem_links" => path["theorem_links"],
          "artifact" => path.dig("artifact", "path"),
          "harness" => path.dig("harness", "path")
        }]
      end
      runtime = dual_report["runtime"] || {}
      lean = dual_report["lean"] || {}
      scope = dual_report["guarantee_scope"] || {}
      unsupported = Array(scope["unsupported"])
      unsupported << raw["scope"] if raw["scope"]
      problems = []
      problems << "composition chain is broken" if chain.fetch("status") == "broken"
      problems << "runtime paths are not equivalent" unless runtime.fetch("status", "unknown") == "equivalent"
      problems << "Lean check did not pass" unless %w[passed not_run].include?(lean.fetch("status", "unknown"))
      if paths.keys.sort != %w[compiler_backed compiler_free]
        problems << "both compiler-free and compiler-backed paths must be recorded"
      end
      status = if chain.fetch("status") == "broken" || path_rows.values.any? { |path| path.fetch("status") == "broken" }
        "broken"
      elsif runtime.fetch("status") == "mismatch" || lean.fetch("status") == "failed"
        "failed"
      elsif problems.empty? && chain.fetch("unproved_assumptions").empty? && lean.fetch("status") == "passed"
        "verified_bounded"
      elsif problems.empty?
        "bounded_with_contracts"
      else
        "incomplete"
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_bounded_end_to_end",
        "chain_id" => chain_id,
        "claim" => chain.fetch("claim"),
        "status" => status,
        "runtime" => runtime,
        "lean" => lean,
        "paths" => path_rows,
        "compiler_free" => path_rows["compiler_free"],
        "compiler_backed" => path_rows["compiler_backed"],
        "assurance" => {
          "compiler_free" => "differential execution of the original source on the recorded vectors",
          "compiler_backed" => "kernel-checked reduced theorems plus tested printer/runtime",
          "comparison" => "same reduced spec and vectors; only the compiler-backed path adds kernel-checked claims"
        },
        "segments" => chain.fetch("segments"),
        "unproved_assumptions" => chain.fetch("unproved_assumptions"),
        "unsupported" => unsupported.uniq,
        "problems" => problems,
        "new_kernel_theorem" => false,
        "notes" => [
          "The chain composes existing theorem declarations and their assumptions; this report is not a new end-to-end theorem.",
          "A declared theorem name is linked, not re-proved here; test/verify_proofs.lean remains the axiom gate.",
          "The compiler-free path can refute recorded values but does not prove the safety property."
        ]
      }
    end


    # #48 Rails boundary execution. Runs the checked-in Action Pack request
    # test that loads the generated Ruby cores. A missing bundle, missing gem,
    # or non-zero request test is reported as unavailable/failed, never as a
    # passed boundary.
    EXPECTED_REQUESTS = [
      ["balance", 401], ["balance", 200], ["balance", 200],
      ["create", 403], ["create", 400], ["create", 422], ["create", 201],
      ["approve", 403], ["approve", 200], ["approve", 200]
    ].freeze

    def rails_boundary_status(root: Dir.pwd, runner: nil, rails_ruby: ENV.fetch("RAILS_RUBY_BIN", "ruby"))
      rails_root = File.join(root, "rails_example")
      test = File.join(rails_root, "test", "action_pack_test.rb")
      return { "status" => "unavailable", "reason" => "rails_example is missing" } unless File.directory?(rails_root)
      return { "status" => "unavailable", "reason" => "Action Pack boundary test is missing" } unless File.file?(test)

      gemfile = File.join(rails_root, "Gemfile")
      env = { "BUNDLE_GEMFILE" => gemfile }
      version_command = [rails_ruby, "-S", "bundle", "exec", "ruby", "-e",
                         "require 'action_controller'; print ActionPack::VERSION::STRING"]
      version_out, version_err, version_status = if runner
        runner.call(version_command, env, rails_root)
      else
        Open3.capture3(env, *version_command, chdir: rails_root)
      end
      unless version_status.success?
        return {
          "status" => "unavailable",
          "reason" => "Rails/Action Pack is not installed for the boundary runner",
          "version_error" => version_err.lines.first(4).join.strip,
          "command" => version_command.map { |part| part == rails_root ? "." : File.basename(part) }
        }
      end

      command = [rails_ruby, "-S", "bundle", "exec", "ruby", "-w", test]
      stdout, stderr, status = if runner
        runner.call(command, env, rails_root)
      else
        Open3.capture3(env, *command, chdir: rails_root)
      end
      lines = stdout.lines.map(&:strip).reject(&:empty?)
      evidence = begin
        JSON.parse(lines[-2].to_s)
      rescue JSON::ParserError
        nil
      end
      passed = status.success? && version_out.strip.match?(/\A\d+(?:\.\d+)+\z/) &&
               evidence.eql?({ "checked_requests" => EXPECTED_REQUESTS, "approval_events" => 1 }) &&
               lines.last == "ACTION PACK REQUEST TESTS PASSED (#{EXPECTED_REQUESTS.size} requests)."
      {
        "status" => passed ? "passed" : "failed",
        "request_evidence" => evidence,
        "rails_version" => version_out.strip,
        "command" => command.map { |part| part == test ? "rails_example/test/action_pack_test.rb" : part == rails_ruby ? File.basename(rails_ruby) : part },
        "exit_status" => status.exitstatus,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "stdout_tail" => stdout.lines.last(3).join.strip,
        "stderr_tail" => stderr.lines.last(3).join.strip.gsub(File.expand_path(root), "<root>")
                               .gsub(RbConfig::CONFIG.fetch("prefix"), "<ruby>"),
        "boundary" => "Action Pack request call into rails_example/app/verified/authorization.rb and paid_leave.rb",
        "covers" => ["controller request env", "generated authorization core", "generated paid-leave core", "LeanRuntime guards"]
      }
    rescue Errno::ENOENT => error
      { "status" => "unavailable", "reason" => error.message }
    end


    # #43 external-evidence gate for a comprehension study. `SpecViews::ComprehensionGate`
    # validates the study design and metrics; this wrapper refuses to turn a
    # design-only or synthetic file into a human result. Only a completed study
    # with recorded provenance and a pinned raw-response artifact may reach
    # `descriptive_ready`, and even then the claim stays descriptive.
    def comprehension_evidence(study, gate_report:, root: Dir.pwd)
      raise InvalidBoundaries, "study must be an object" unless study.is_a?(Hash)
      raise InvalidBoundaries, "gate_report must be an object" unless gate_report.is_a?(Hash)

      provenance = study["provenance"]
      problems = []
      kind = provenance.is_a?(Hash) ? provenance["kind"].to_s : ""
      problems << "study provenance is missing" if kind.empty?
      unless kind == "executed_human_study"
        problems << "study provenance is #{kind.empty? ? 'missing' : kind.inspect}, not a completed human study"
      end
      if kind == "executed_human_study"
        problems << "ethical approval is missing" if provenance["ethics_approval"].to_s.strip.empty?
        problems << "participant consent is not recorded" unless provenance["consent"] == true
        artifact = provenance["raw_responses"]
        status = artifact.is_a?(Hash) ? artifact_status(artifact, root: root) : nil
        if artifact.nil?
          problems << "raw response artifact is missing"
        elsif status.nil? || !status.fetch("exists")
          problems << "raw response artifact does not exist"
        elsif status.fetch("stale")
          problems << "raw response artifact is stale"
        end
      end
      gate_status = gate_report.fetch("status", "unknown")
      problems.concat(Array(gate_report["problems"]).map { |problem| "gate: #{problem}" }) unless gate_status == "ready_for_analysis"
      unless %w[ready_for_analysis insufficient_evidence].include?(gate_status)
        problems << "gate returned unknown status #{gate_status.inspect}"
      end
      status = if !problems.empty? && gate_status != "ready_for_analysis"
        kind == "protocol_only" ? "external_required" : "insufficient_evidence"
      elsif !problems.empty?
        "insufficient_evidence"
      else
        "descriptive_ready"
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_comprehension_external_evidence",
        "status" => status,
        "provenance_kind" => kind.empty? ? nil : kind,
        "gate_status" => gate_status,
        "problems" => problems,
        "metrics" => gate_report["metrics"],
        "comparison" => status == "descriptive_ready" ? gate_report["comparison"] : nil,
        "negative_effects" => Array(gate_report["negative_effects"]),
        "limitations" => Array(gate_report["limitations"]) + [
          "This gate records external evidence; it cannot manufacture participants, consent, or ethical approval.",
          "A design-only protocol stays external_required and a results-shaped file without provenance stays insufficient_evidence.",
          "Proof counts, theorem counts, and line counts are never comprehension metrics."
        ],
        "claims_allowed" => status == "descriptive_ready" ? ["descriptive comparison only", "no statistical significance claim"] : ["no comprehension claim"],
        "human_results_claimed" => status == "descriptive_ready",
        "external_evidence_required" => status != "descriptive_ready"
      }
    end

    def overall_dual_status(runtime, lean, results)
      return "broken" if results.values.any? { |result| result.fetch("status") == "broken" }
      return "mismatch" if runtime.fetch("status") == "mismatch"
      return "incomplete" if runtime.fetch("status") != "equivalent"
      return "failed" if lean.fetch("status") == "failed"
      return "verified_bounded" if lean.fetch("status") == "passed"

      "conditional"
    end

    def default_runner(id, config, vectors, root)
      Dir.mktmpdir("rails-formal-path-") do |directory|
        vectors_path = File.join(directory, "vectors.json")
        File.write(vectors_path, JSON.generate({ "path" => id, "vectors" => vectors }))
        command = [
          RbConfig.ruby, "-w",
          File.expand_path(config.fetch("harness"), root),
          File.expand_path(config.fetch("artifact"), root),
          vectors_path
        ]
        stdout, stderr, status = Open3.capture3(*command, chdir: root)
        unless status.success?
          return { "status" => "incomplete", "results" => [],
                   "exit_status" => status.exitstatus,
                   "error" => "harness failed (#{status.exitstatus}): #{stderr.empty? ? stdout : stderr}",
                   "command" => command }
        end
        parsed = JSON.parse(stdout)
        {
          "status" => "ok",
          "results" => parsed.fetch("results"),
          "command" => command,
          "exit_status" => status.exitstatus,
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
          "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
        }
      rescue JSON::ParserError => error
        { "status" => "incomplete", "results" => [], "exit_status" => nil,
          "error" => "invalid harness JSON: #{error.message}", "command" => command }
      end
    end

    def default_lean_runner(path, root:)
      command = ["lake", "env", "lean", path]
      stdout, stderr, status = Timeout.timeout(300) { Open3.capture3(*command, chdir: root) }
      {
        "status" => status.success? ? "passed" : "failed",
        "exit_status" => status.exitstatus,
        "command" => command.map { |part| part == path ? File.basename(path) : part },
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "first_error" => status.success? ? nil : (stderr.lines + stdout.lines).find { |line| line.include?("error") }&.strip
      }
    rescue Errno::ENOENT
      { "status" => "unavailable", "error" => "lake is not on PATH" }
    rescue Timeout::Error
      { "status" => "unavailable", "error" => "Lean check exceeded 300s" }
    end

    def declared?(text, theorem)
      last = theorem.split(".").last
      text.match?(/\b(?:theorem|lemma)\s+(?:[A-Za-z0-9_?.]+\.)*#{Regexp.escape(last)}\b/)
    end

    def chain(rows)
      rows.each_with_index.map do |row, index|
        {
          "from" => row.fetch("level"),
          "to" => rows[index + 1]&.fetch("level"),
          "status" => index == rows.length - 1 ? "terminal" : "composed_with_boundary",
          "boundary" => row.fetch("unproved_boundaries")
        }
      end
    end
  end
end
