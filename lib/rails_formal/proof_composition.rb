# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "pathname"
require "time"
require "tmpdir"
require_relative "architecture"
require_relative "stable_digest"

module RailsFormal
  # #49 bounded end-to-end proof composition.
  #
  # This validator is deliberately stricter than a theorem-name link check. It
  # binds each layer (evidence, common IR, formal spec, verification, compiler,
  # implementation replay, comprehension) to existing artifacts, collects the
  # actual Lean theorem names used by the composition, re-checks their type,
  # axiom closure, and nonempty input domain in a fresh Lean environment, and
  # keeps caller obligations, tested edges, contracts, unresolved dependencies,
  # and unverifiable boundaries explicit. A missing theorem, a stale artifact,
  # a discharged contract, a missing binding, or an unmeasured comprehension
  # claim is an error, never a silent success.
  module ProofComposition
    class InvalidComposition < ArgumentError; end

    SCHEMA_VERSION = 1
    KIND = "rails_formal_proof_composition_manifest"
    ATTESTATION_KIND = "rails_formal_path_execution_attestation"

    LAYER_ORDER = %w[
      evidence
      common_ir
      formal_spec
      verification
      compiler
      implementation_replay
      comprehension
    ].freeze
    LAYER_TRUST = %w[untrusted tested proved contract unverifiable].freeze
    LAYER_STATUSES = %w[
      kernel_checked tested_differential model_checked
      contract unverifiable fail_closed not_measured external
    ].freeze
    LINK_STATUSES = %w[
      proved_in_kernel tested_differential model_checked
      contract unverifiable fail_closed
    ].freeze
    PROPERTY_STATUSES = %w[proved_in_kernel bounded_conditional not_run].freeze
    ASSUMPTION_KINDS = %w[proved precondition tested contract unverifiable fail_closed].freeze
    ASSUMPTION_STATUSES = %w[
      discharged caller_obligation proved_in_kernel
      tested contract unverifiable fail_closed
    ].freeze
    BOUNDARY_KINDS = %w[tested contract unverifiable fail_closed precondition].freeze
    COMPREHENSION_STATUSES = %w[not_measured external_required measured].freeze
    MANIFEST_STATUSES = %w[verified_bounded bounded_with_contracts broken incomplete].freeze
    PATH_IDS = %w[compiler_free compiler_backed].freeze
    PATH_STATUSES = %w[tested_differential tested_differential_plus_kernel proved_in_kernel not_run].freeze
    DEPENDENCY_IDS = %w[7 19 21 44 53].freeze
    DEPENDENCY_STATUSES = %w[resolved open unknown not_applicable].freeze
    DECLARATION_KINDS = %w[theorem lemma].freeze
    CORRESPONDENCE_KINDS = %w[
      proved translation_validation tested_replay contract unverifiable
    ].freeze
    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    TEXT_EXTENSIONS = %w[.rb .json .md .lean .yml .yaml .lock .txt .py .qnt .toml .rbs .sh].freeze

    module_function

    def load(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def digest_file(path)
      StableDigest.file_sha256(path, normalize_newlines: TEXT_EXTENSIONS.include?(File.extname(path).downcase))
    end

    def canonical_digest(value)
      StableDigest.sha256(value)
    end

    # Validate and normalize a composition manifest. `binding_checker` is
    # injectable for negative tests; production callers get the real
    # `lake build` + `lake env lean` check of theorem types, axioms, and
    # nonempty input-domain witnesses. `lean_checker` is kept as a compatibility
    # alias, but it must return the same structured checks.
    def validate!(document, root: Dir.pwd, lean_checker: nil, binding_checker: nil)
      raise InvalidComposition, "manifest must be an object" unless document.is_a?(Hash)

      raise InvalidComposition, "unsupported schema_version" unless document["schema_version"] == SCHEMA_VERSION
      raise InvalidComposition, "unknown manifest kind #{document['kind'].inspect}" unless document["kind"] == KIND

      claim = normalize_claim(document["claim"], root: root)
      layer_order = document["layer_order"]
      unless layer_order == LAYER_ORDER
        raise InvalidComposition, "layer_order must be #{LAYER_ORDER.inspect}"
      end

      boundaries = normalize_boundaries(document["boundaries"], root: root)
      boundary_index = boundaries.to_h { |row| [row.fetch("id"), row] }
      unsupported = normalize_unsupported(document["unsupported"])
      dependencies = normalize_dependencies(document["dependencies"], root: root)
      assurance = normalize_assurance(document["assurance"], claim: claim)

      layers = normalize_layers(document["layers"], root)
      links = normalize_links(document["link_segments"], root, boundary_index: boundary_index)
      properties = normalize_properties(document["properties"], root, boundary_index: boundary_index)
      paths = normalize_verification_paths(document["verification_paths"], root)
      same_spec = normalize_same_specification(document["same_specification"], paths, root)
      comprehension = normalize_comprehension(document["comprehension"], root)

      theorem_entries = collect_theorems(links: links, properties: properties, paths: paths, claim: claim)
      raise InvalidComposition, "composition declares no Lean theorem" if theorem_entries.empty?

      bindings = normalize_theorem_bindings(document["theorem_bindings"], theorem_entries, root)
      semantic_requirements = collect_semantic_requirements(links: links, properties: properties)
      checker = binding_checker || lean_checker
      lean = check_theorem_bindings(
        theorem_entries, bindings,
        semantic_requirements: semantic_requirements,
        root: root, checker: checker
      )

      assumption_summary = summarize_assumptions(links: links, properties: properties,
                                                  boundary_index: boundary_index)
      validate_assumption_closure!(assumption_summary, boundaries)

      unverified = boundaries.reject { |row| row.fetch("kind") == "tested" } +
                   links.reject { |row| row.fetch("status") == "proved_in_kernel" } +
                   properties.reject { |row| row.fetch("status") == "proved_in_kernel" } +
                   assumption_summary.fetch("open") +
                   dependencies.fetch("issues").reject { |row| row.fetch("status") == "resolved" }.map do |row|
                     { "kind" => "dependency", "status" => row.fetch("status"),
                       "owner" => "issue ##{row.fetch('id')}", "text" => row.fetch("effect") }
                   end +
                   (comprehension.fetch("status") == "measured" ? [] : [{ "kind" => "comprehension",
                                                                          "status" => comprehension.fetch("status"),
                                                                          "text" => comprehension.fetch("reason") }])

      declared_status = document["status"].to_s
      unless MANIFEST_STATUSES.include?(declared_status)
        raise InvalidComposition, "unknown manifest status #{declared_status.inspect}"
      end
      computed_status = compute_status(links, properties, boundaries, assumption_summary,
                                       comprehension, dependencies)
      unless declared_status == computed_status
        raise InvalidComposition,
              "declared status #{declared_status.inspect} does not match computed #{computed_status.inspect}"
      end

      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_proof_composition_report",
        "claim" => claim,
        "status" => computed_status,
        "layers" => layers,
        "links" => links,
        "properties" => properties,
        "theorem_entries" => theorem_entries,
        "theorem_bindings" => bindings,
        "lean_check" => lean,
        "assumptions" => assumption_summary,
        "assumption_closure" => {
          "status" => assumption_summary.fetch("orphan_ids").empty? ? "closed_over_declared_boundaries" : "broken",
          "orphan_ids" => assumption_summary.fetch("orphan_ids"),
          "open_count" => assumption_summary.fetch("open_count"),
          "discharged_count" => assumption_summary.fetch("discharged").length,
          "boundary_count" => boundaries.length
        },
        "dependencies" => dependencies,
        "assurance" => assurance,
        "verification_paths" => paths,
        "same_specification" => same_spec,
        "boundaries" => boundaries,
        "unsupported" => unsupported,
        "boundary_output" => {
          "status" => "explicit",
          "contract_count" => boundaries.count { |row| row.fetch("kind") == "contract" },
          "unverifiable_count" => boundaries.count { |row| row.fetch("kind") == "unverifiable" },
          "fail_closed_count" => boundaries.count { |row| row.fetch("kind") == "fail_closed" },
          "precondition_count" => boundaries.count { |row| row.fetch("kind") == "precondition" },
          "tested_count" => boundaries.count { |row| row.fetch("kind") == "tested" },
          "unsupported_count" => unsupported.length,
          "comprehension_status" => comprehension.fetch("status"),
          "dependency_gate" => dependencies.fetch("gate"),
          "theorem_binding_count" => bindings.length,
          "input_domain_witness_count" => lean.fetch("witness_count"),
          "proof_origin" => claim.fetch("proof_origin"),
          "real_ruby_correspondence" => claim.dig("real_ruby_correspondence", "kind"),
          "compiler_free_status" => assurance.dig("compiler_free", "status"),
          "compiler_free_is_proof" => assurance.dig("compiler_free", "is_proof"),
          "whole_program_equivalence" => false
        },
        "comprehension" => comprehension,
        "unverified_segments" => unverified,
        "limitations" => [
          "The kernel theorem covers the admitted finite Effect.Program/ConcreteState subset, not arbitrary Ruby, MRI, Rails, ActiveRecord, SQL, or Gem behavior.",
          "The compiler-free differential path can refute recorded values; only the compiler-backed path carries kernel-checked universal claims.",
          "The proof origin is the executable LeanRuby.Effect.Program. Its correspondence to real Ruby/controller execution is tested replay plus explicit contract, not a kernel theorem.",
          "Theorems are bound by their actual #check type, #print axioms closure, source declaration kind, and a nonempty input-domain witness; a name or header alone is not accepted.",
          "Comprehension is external and remains not measured unless a separate completed study is supplied.",
          "Issue dependencies #7/#19/#21/#44/#53 are judged individually and fail closed; unresolved dependencies cannot be promoted to a verified-unbounded claim.",
          "No whole-program Ruby/Lean/Rails equivalence is claimed."
        ]
      }
      report
    end

    def report(path, root: Dir.pwd, lean_checker: nil, binding_checker: nil)
      validate!(load(path), root: root, lean_checker: lean_checker, binding_checker: binding_checker)
    end

    def normalize_claim(raw, root:)
      raise InvalidComposition, "claim must be an object" unless raw.is_a?(Hash)

      %w[id property scope proof_origin].each do |key|
        raise InvalidComposition, "claim is missing #{key}" if raw[key].to_s.strip.empty?
      end
      if raw["new_whole_program_equivalence"] == true || raw["whole_program_equivalence_claimed"] == true
        raise InvalidComposition, "limited composition may not claim whole-program equivalence"
      end
      raise InvalidComposition, "compiler-free path cannot be declared a proof" if raw["compiler_free_is_proof"] == true

      correspondence = raw["real_ruby_correspondence"]
      raise InvalidComposition, "claim needs real_ruby_correspondence" unless correspondence.is_a?(Hash)

      kind = correspondence["kind"].to_s
      unless CORRESPONDENCE_KINDS.include?(kind)
        raise InvalidComposition, "unknown real_ruby_correspondence kind #{kind.inspect}"
      end
      if kind == "proved"
        raise InvalidComposition, "a proved real-Ruby correspondence needs a theorem" if
          correspondence["theorem"].to_s.strip.empty?
        raise InvalidComposition, "a proved real-Ruby correspondence needs a Lean source" unless
          lean_source?(correspondence["source"], root)
      end
      {
        "id" => raw["id"],
        "property" => raw["property"],
        "scope" => raw["scope"],
        "proof_origin" => raw["proof_origin"],
        "real_ruby_correspondence" => {
          "kind" => kind,
          "theorem" => correspondence["theorem"],
          "source" => correspondence["source"],
          "boundary" => correspondence["boundary"],
          "evidence" => correspondence["evidence"]
        },
        "new_whole_program_equivalence" => false,
        "compiler_free_is_proof" => false,
        "whole_program_equivalence_claimed" => false
      }
    end

    def normalize_layers(raw, root)
      raise InvalidComposition, "layers must be an array" unless raw.is_a?(Array)
      raise InvalidComposition, "layers must contain exactly #{LAYER_ORDER.length} entries" unless raw.length == LAYER_ORDER.length

      rows = raw.map do |layer|
        raise InvalidComposition, "layer must be an object" unless layer.is_a?(Hash)

        id = layer["id"].to_s
        raise InvalidComposition, "unknown layer #{id.inspect}" unless LAYER_ORDER.include?(id)
        trust = layer["trust"].to_s
        raise InvalidComposition, "layer #{id} has unknown trust #{trust.inspect}" unless LAYER_TRUST.include?(trust)
        status = layer["status"].to_s
        raise InvalidComposition, "layer #{id} has unknown status #{status.inspect}" unless LAYER_STATUSES.include?(status)
        raise InvalidComposition, "layer #{id} needs a role" if layer["role"].to_s.strip.empty?
        raise InvalidComposition, "layer #{id} needs a boundary" if layer["boundary"].to_s.strip.empty?

        artifacts = Array(layer["artifacts"]).map do |artifact|
          artifact_status(artifact, root: root, owner: "layer #{id}", require_pin: true)
        end
        raise InvalidComposition, "layer #{id} needs at least one artifact" if artifacts.empty?
        broken = artifacts.reject { |artifact| artifact.fetch("exists") && !artifact.fetch("stale") }
        raise InvalidComposition, "layer #{id} has missing or stale artifacts: #{broken.map { |a| a['path'] }.join(', ')}" unless broken.empty?

        {
          "id" => id,
          "role" => layer["role"],
          "trust" => trust,
          "status" => status,
          "boundary" => layer["boundary"],
          "artifacts" => artifacts
        }
      end
      raise InvalidComposition, "duplicate layer ids" unless rows.map { |row| row.fetch("id") }.uniq.length == rows.length
      raise InvalidComposition, "layer order mismatch" unless rows.map { |row| row.fetch("id") } == LAYER_ORDER

      rows
    end

    def normalize_links(raw, root, boundary_index:)
      raise InvalidComposition, "link_segments must be a nonempty array" unless raw.is_a?(Array) && !raw.empty?

      rows = raw.map do |link|
        raise InvalidComposition, "link segment must be an object" unless link.is_a?(Hash)

        id = link["id"].to_s
        raise InvalidComposition, "link segment needs an id" if id.empty?
        from = link["from"].to_s
        to = link["to"].to_s
        raise InvalidComposition, "link #{id} has unknown from layer #{from.inspect}" unless LAYER_ORDER.include?(from)
        raise InvalidComposition, "link #{id} has unknown to layer #{to.inspect}" unless LAYER_ORDER.include?(to)
        status = link["status"].to_s
        raise InvalidComposition, "link #{id} has unknown status #{status.inspect}" unless LINK_STATUSES.include?(status)
        theorem = link["theorem"]
        source = link["source"]
        if theorem
          raise InvalidComposition, "link #{id} theorem must be a fully qualified name" unless
            theorem.is_a?(String) && theorem.include?(".") && !theorem.match?(/\s/)
          raise InvalidComposition, "link #{id} needs a Lean source for #{theorem}" unless lean_source?(source, root)
        elsif status == "proved_in_kernel"
          raise InvalidComposition, "proved link #{id} needs a theorem"
        end
        preserves = Array(link["preserves"]).map(&:to_s).reject(&:empty?)
        if status == "proved_in_kernel"
          raise InvalidComposition, "proved link #{id} must state the semantic property it preserves" if preserves.empty?
        end
        input_domain = normalize_input_domain(link["input_domain"], owner: "link #{id}", required: status == "proved_in_kernel")
        assumptions = normalize_assumptions(link["assumptions"], owner: "link #{id}", root: root,
                                            boundary_index: boundary_index)
        if %w[contract unverifiable fail_closed].include?(status) && assumptions.empty?
          raise InvalidComposition, "boundary link #{id} must state its assumptions or unsupported reason"
        end

        {
          "id" => id,
          "from" => from,
          "to" => to,
          "status" => status,
          "theorem" => theorem,
          "source" => source,
          "preserves" => preserves,
          "description" => link["description"],
          "input_domain" => input_domain,
          "assumptions" => assumptions,
          "artifacts" => Array(link["artifacts"]).map do |artifact|
            artifact_status(artifact, root: root, owner: "link #{id}", require_pin: true)
          end
        }
      end
      raise InvalidComposition, "duplicate link ids" unless rows.map { |row| row.fetch("id") }.uniq.length == rows.length

      rows
    end

    def normalize_properties(raw, root, boundary_index:)
      raise InvalidComposition, "properties must be a nonempty array" unless raw.is_a?(Array) && !raw.empty?

      rows = raw.map do |property|
        raise InvalidComposition, "property must be an object" unless property.is_a?(Hash)

        id = property["id"].to_s
        raise InvalidComposition, "property needs an id" if id.empty?
        status = property["status"].to_s
        raise InvalidComposition, "property #{id} has unknown status #{status.inspect}" unless PROPERTY_STATUSES.include?(status)
        theorem = property["theorem"]
        source = property["source"]
        if status == "proved_in_kernel"
          raise InvalidComposition, "property #{id} must name a theorem" unless
            theorem.is_a?(String) && theorem.include?(".") && !theorem.match?(/\s/)
          raise InvalidComposition, "property #{id} needs a Lean source" unless lean_source?(source, root)
        end
        raise InvalidComposition, "property #{id} needs a scope" if property["scope"].to_s.strip.empty?
        raise InvalidComposition, "property #{id} needs a boundary" if property["boundary"].to_s.strip.empty?
        preserves = Array(property["preserves"]).map(&:to_s).reject(&:empty?)
        if status == "proved_in_kernel" && preserves.empty?
          raise InvalidComposition, "proved property #{id} must state the semantic property it preserves"
        end

        {
          "id" => id,
          "theorem" => theorem,
          "source" => source,
          "status" => status,
          "scope" => property["scope"],
          "boundary" => property["boundary"],
          "preserves" => preserves,
          "input_domain" => normalize_input_domain(property["input_domain"], owner: "property #{id}",
                                                    required: status == "proved_in_kernel"),
          "assumptions" => normalize_assumptions(property["assumptions"], owner: "property #{id}", root: root,
                                                  boundary_index: boundary_index)
        }
      end
      raise InvalidComposition, "duplicate property ids" unless rows.map { |row| row.fetch("id") }.uniq.length == rows.length

      rows
    end

    def normalize_input_domain(raw, owner:, required:)
      if raw.nil?
        raise InvalidComposition, "#{owner} needs a nonempty input_domain" if required
        return nil
      end
      raise InvalidComposition, "#{owner} input_domain must be an object" unless raw.is_a?(Hash)
      raise InvalidComposition, "#{owner} input_domain needs a description" if raw["description"].to_s.strip.empty?

      witnesses = raw["witnesses"]
      unless witnesses.is_a?(Array) && !witnesses.empty?
        raise InvalidComposition, "#{owner} input_domain must contain at least one witness"
      end
      normalized = witnesses.map do |witness|
        raise InvalidComposition, "#{owner} input_domain witness must be an object" unless witness.is_a?(Hash)
        raise InvalidComposition, "#{owner} input_domain witness needs an expr" if witness["expr"].to_s.strip.empty?
        raise InvalidComposition, "#{owner} input_domain witness needs a proof" if witness["proof"].to_s.strip.empty?

        {
          "expr" => witness["expr"],
          "expected" => witness["expected"],
          "proof" => witness["proof"]
        }
      end
      {
        "description" => raw["description"],
        "witnesses" => normalized,
        "nonempty" => true
      }
    end

    def normalize_assumptions(raw, owner:, root:, boundary_index:)
      raise InvalidComposition, "#{owner} must declare assumptions explicitly" if raw.nil?
      raise InvalidComposition, "#{owner} assumptions must be an array" unless raw.is_a?(Array)

      raw.map do |assumption|
        raise InvalidComposition, "#{owner} assumption must be an object" unless assumption.is_a?(Hash)

        kind = assumption["kind"].to_s
        status = assumption["status"].to_s
        raises = []
        raises << "unknown kind #{kind.inspect}" unless ASSUMPTION_KINDS.include?(kind)
        raises << "unknown status #{status.inspect}" unless ASSUMPTION_STATUSES.include?(status)
        raise InvalidComposition, "#{owner} assumption: #{raises.join(', ')}" unless raises.empty?
        raise InvalidComposition, "#{owner} assumption needs text" if assumption["text"].to_s.strip.empty?

        if kind == "proved" && status != "discharged"
          raise InvalidComposition, "#{owner} proved assumption must be discharged"
        end
        if status == "discharged" && kind != "proved"
          raise InvalidComposition, "#{owner} #{kind} assumption cannot be discharged without a theorem"
        end
        if assumption["unconditional"] == true && kind != "proved"
          raise InvalidComposition, "#{owner} #{kind} assumption cannot be unconditional"
        end
        if kind == "proved"
          theorem = assumption["theorem"]
          raise InvalidComposition, "#{owner} proved assumption needs a theorem" unless
            theorem.is_a?(String) && theorem.include?(".") && !theorem.match?(/\s/)
          raise InvalidComposition, "#{owner} proved assumption needs a Lean source" unless
            lean_source?(assumption["source"], root)
        end

        boundary_id = assumption["boundary"].to_s
        if kind == "proved"
          raise InvalidComposition, "#{owner} proved assumption cannot also be a boundary" unless boundary_id.empty?
        else
          raise InvalidComposition, "#{owner} #{kind} assumption must name its boundary" if boundary_id.empty?

          boundary = boundary_index[boundary_id]
          raise InvalidComposition, "#{owner} assumption references unknown boundary #{boundary_id.inspect}" if boundary.nil?
          expected_kind = kind
          unless boundary.fetch("kind") == expected_kind
            raise InvalidComposition,
                  "#{owner} assumption kind #{kind} does not match boundary #{boundary_id} kind #{boundary.fetch('kind')}"
          end
        end

        evidence = evidence_status(assumption["evidence"], root: root, owner: "#{owner} assumption")
        if kind == "tested"
          raise InvalidComposition, "#{owner} tested assumption needs an existing evidence artifact" unless
            evidence && evidence.fetch("exists", false)
        end

        {
          "id" => assumption["id"],
          "kind" => kind,
          "status" => status,
          "text" => assumption["text"],
          "evidence" => assumption["evidence"],
          "evidence_status" => evidence,
          "theorem" => assumption["theorem"],
          "source" => assumption["source"],
          "boundary" => boundary_id.empty? ? nil : boundary_id,
          "boundary_kind" => boundary_id.empty? ? nil : boundary_index.fetch(boundary_id).fetch("kind"),
          "discharged" => status == "discharged"
        }
      end
    end

    def normalize_verification_paths(raw, root)
      raise InvalidComposition, "verification_paths must be an object" unless raw.is_a?(Hash)
      missing = PATH_IDS - raw.keys
      extra = raw.keys - PATH_IDS
      raise InvalidComposition, "verification_paths is missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidComposition, "verification_paths has unknown paths #{extra.join(', ')}" unless extra.empty?

      PATH_IDS.to_h do |id|
        path = raw.fetch(id)
        raise InvalidComposition, "verification path #{id} must be an object" unless path.is_a?(Hash)

        %w[spec path_id role artifact harness status assurance].each do |key|
          raise InvalidComposition, "verification path #{id} is missing #{key}" if path[key].to_s.strip.empty?
        end
        raise InvalidComposition, "verification path #{id} has path_id #{path['path_id'].inspect}" unless path["path_id"] == id
        raise InvalidComposition, "verification path #{id} has unknown status #{path['status'].inspect}" unless
          PATH_STATUSES.include?(path["status"])
        artifact = artifact_status(path.fetch("artifact"), root: root, owner: "verification path #{id}", require_pin: true)
        harness = artifact_status(path.fetch("harness"), root: root, owner: "verification path #{id}", require_pin: true)
        raise InvalidComposition, "verification path #{id} artifact is missing or stale" unless
          artifact.fetch("exists") && !artifact.fetch("stale")
        raise InvalidComposition, "verification path #{id} harness is missing or stale" unless
          harness.fetch("exists") && !harness.fetch("stale")
        proved_theorems = Array(path["proved_theorems"])
        unless proved_theorems.empty?
          raise InvalidComposition, "verification path #{id} needs lean_source for its proved theorems" if
            path["lean_source"].to_s.strip.empty?
          raise InvalidComposition, "verification path #{id} lean_source is missing" unless
            File.file?(File.join(root, path["lean_source"]))
        end

        [id, {
          "path_id" => id,
          "spec" => path.fetch("spec"),
          "role" => path.fetch("role"),
          "artifact" => artifact,
          "harness" => harness,
          "status" => path.fetch("status"),
          "assurance" => path.fetch("assurance"),
          "proved_theorems" => proved_theorems,
          "lean_source" => path["lean_source"]
        }]
      end
    end

    def normalize_same_specification(raw, paths, root)
      raise InvalidComposition, "same_specification must be an object" unless raw.is_a?(Hash)

      spec_path = raw["spec_path"].to_s
      raise InvalidComposition, "same_specification needs spec_path" if spec_path.empty?
      absolute = resolve_inside(root, spec_path)
      raise InvalidComposition, "same specification file is missing: #{spec_path}" unless File.file?(absolute)

      spec = load(absolute)
      if raw["spec_id"] && raw["spec_id"] != spec["spec_id"]
        raise InvalidComposition, "same_specification.spec_id #{raw['spec_id'].inspect} does not match #{spec['spec_id'].inspect}"
      end
      spec_paths = spec["paths"]
      raise InvalidComposition, "same specification has no paths" unless spec_paths.is_a?(Hash)
      unless spec_paths.keys.sort == PATH_IDS.sort
        raise InvalidComposition, "same specification paths are #{spec_paths.keys.inspect}, expected #{PATH_IDS.inspect}"
      end
      declared_paths = Array(raw["paths"])
      raise InvalidComposition, "same_specification.paths must be #{PATH_IDS.inspect}" unless declared_paths.sort == PATH_IDS.sort
      status = raw["status"].to_s
      unless %w[requires_execution tested_differential same_spec_verified].include?(status)
        raise InvalidComposition, "unknown same_specification status #{status.inspect}"
      end
      raise InvalidComposition, "manifest must not predeclare same_spec_verified" if status == "same_spec_verified"

      paths.each_value do |path|
        raise InvalidComposition, "verification path #{path['path_id']} does not use #{spec_path}" unless path["spec"] == spec_path
        config = spec_paths.fetch(path.fetch("path_id"))
        raise InvalidComposition, "spec artifact mismatch for #{path['path_id']}" unless config["artifact"] == path.dig("artifact", "path")
        raise InvalidComposition, "spec harness mismatch for #{path['path_id']}" unless config["harness"] == path.dig("harness", "path")
        raise InvalidComposition, "spec artifact pin mismatch for #{path['path_id']}" unless config["sha256"] == path.dig("artifact", "sha256")
        raise InvalidComposition, "spec harness pin mismatch for #{path['path_id']}" unless
          config["harness_sha256"] == path.dig("harness", "sha256")
      end

      properties = Array(spec.dig("reduced_spec", "properties"))
      raise InvalidComposition, "same specification has no target properties" if properties.empty?

      property_ids = properties.map { |row| row.fetch("id") }
      property_theorems = properties.map { |row| row.fetch("theorem") }
      expected_property_ids = Array(raw["property_ids"])
      unless expected_property_ids.empty? || expected_property_ids.sort == property_ids.sort
        raise InvalidComposition, "same_specification.property_ids do not match the spec"
      end
      expected_theorems = Array(raw["property_theorems"])
      unless expected_theorems.empty? || expected_theorems.sort == property_theorems.sort
        raise InvalidComposition, "same_specification.property_theorems do not match the spec"
      end
      compiler_backed = spec.dig("paths", "compiler_backed", "proved_theorems")
      missing = property_theorems - Array(compiler_backed)
      unless missing.empty?
        raise InvalidComposition, "compiler_backed path does not prove the target properties: #{missing.join(', ')}"
      end

      {
        "spec_path" => spec_path,
        "spec_id" => spec["spec_id"],
        "spec_sha256" => digest_file(absolute),
        "spec_document_sha256" => canonical_digest(spec),
        "property_ids" => property_ids,
        "property_theorems" => property_theorems,
        "input_domain_sha256" => canonical_digest(spec.fetch("vectors")),
        "claim" => raw["claim"],
        "paths" => declared_paths,
        "status" => status
      }
    end

    def normalize_boundaries(raw, root:)
      raise InvalidComposition, "boundaries must be a nonempty array" unless raw.is_a?(Array) && !raw.empty?

      rows = raw.map do |boundary|
        raise InvalidComposition, "boundary must be an object" unless boundary.is_a?(Hash)

        kind = boundary["kind"].to_s
        raise InvalidComposition, "unknown boundary kind #{kind.inspect}" unless BOUNDARY_KINDS.include?(kind)
        raise InvalidComposition, "boundary needs an id" if boundary["id"].to_s.strip.empty?
        raise InvalidComposition, "boundary #{boundary['id']} needs text" if boundary["text"].to_s.strip.empty?

        {
          "id" => boundary["id"],
          "kind" => kind,
          "status" => kind,
          "text" => boundary["text"],
          "evidence" => boundary["evidence"],
          "evidence_status" => evidence_status(boundary["evidence"], root: root, owner: "boundary #{boundary['id']}"),
          "artifact" => boundary["artifact"] && artifact_status(boundary["artifact"], root: root,
                                                                 owner: "boundary #{boundary['id']}", require_pin: true)
        }
      end
      raise InvalidComposition, "duplicate boundary ids" unless rows.map { |row| row.fetch("id") }.uniq.length == rows.length

      rows
    end

    def normalize_unsupported(raw)
      raise InvalidComposition, "unsupported must be a nonempty array" unless raw.is_a?(Array) && !raw.empty?

      raw.map do |entry|
        raise InvalidComposition, "unsupported entry must be an object" unless entry.is_a?(Hash)

        %w[id construct reason status].each do |key|
          raise InvalidComposition, "unsupported entry is missing #{key}" if entry[key].to_s.strip.empty?
        end
        raise InvalidComposition, "unsupported entry #{entry['id']} has unknown status #{entry['status'].inspect}" unless
          BOUNDARY_KINDS.include?(entry["status"])

        {
          "id" => entry["id"],
          "construct" => entry["construct"],
          "reason" => entry["reason"],
          "status" => entry["status"],
          "evidence" => entry["evidence"]
        }
      end
    end

    def normalize_dependencies(raw, root:)
      raise InvalidComposition, "dependencies must be an object" unless raw.is_a?(Hash)

      missing = DEPENDENCY_IDS - raw.keys
      extra = raw.keys - DEPENDENCY_IDS
      raise InvalidComposition, "dependencies is missing #{missing.join(', ')}" unless missing.empty?
      raise InvalidComposition, "dependencies has unknown issues #{extra.join(', ')}" unless extra.empty?

      rows = DEPENDENCY_IDS.map do |id|
        row = raw.fetch(id)
        raise InvalidComposition, "dependency ##{id} must be an object" unless row.is_a?(Hash)

        status = row["status"].to_s
        raise InvalidComposition, "dependency ##{id} has unknown status #{status.inspect}" unless
          DEPENDENCY_STATUSES.include?(status)
        raise InvalidComposition, "dependency ##{id} needs a judgement" if row["judgement"].to_s.strip.empty?
        raise InvalidComposition, "dependency ##{id} needs an effect" if row["effect"].to_s.strip.empty?

        evidence = evidence_status(row["evidence"], root: root, owner: "dependency ##{id}")
        if status == "resolved"
          raise InvalidComposition, "resolved dependency ##{id} needs a pinned evidence artifact" unless
            evidence && evidence.fetch("exists", false) && evidence["sha256"]
          raise InvalidComposition, "resolved dependency ##{id} still says fail_closed" if row["fail_closed"] == true
        else
          unless row["fail_closed"] == true
            raise InvalidComposition, "unresolved dependency ##{id} must fail closed"
          end
          raise InvalidComposition, "unresolved dependency ##{id} cannot claim resolution" if
            row["resolution_claimed"] == true
        end

        {
          "id" => id,
          "status" => status,
          "fail_closed" => row["fail_closed"] == true,
          "judgement" => row["judgement"],
          "effect" => row["effect"],
          "evidence" => row["evidence"],
          "evidence_status" => evidence,
          "resolution_claimed" => status == "resolved"
        }
      end
      closed = rows.all? { |row| row.fetch("status") == "resolved" }
      {
        "issues" => rows,
        "gate" => closed ? "closed" : "fail_closed",
        "open_ids" => rows.reject { |row| row.fetch("status") == "resolved" }.map { |row| row.fetch("id") },
        "note" => "Each issue is judged separately. An open/unknown dependency stays fail-closed and cannot be used to widen the guarantee."
      }
    end

    def normalize_assurance(raw, claim:)
      raise InvalidComposition, "assurance must be an object" unless raw.is_a?(Hash)

      compiler_free = raw["compiler_free"]
      compiler_backed = raw["compiler_backed"]
      correspondence = raw["correspondence"]
      raise InvalidComposition, "assurance.compiler_free must be an object" unless compiler_free.is_a?(Hash)
      raise InvalidComposition, "assurance.compiler_backed must be an object" unless compiler_backed.is_a?(Hash)
      raise InvalidComposition, "assurance.correspondence must be an object" unless correspondence.is_a?(Hash)

      free_status = compiler_free["status"].to_s
      unless %w[tested_differential model_checked contract unverifiable not_run].include?(free_status)
        raise InvalidComposition, "compiler-free path cannot be reported as #{free_status.inspect}"
      end
      raise InvalidComposition, "compiler-free path must not claim is_proof=true" if compiler_free["is_proof"] == true
      raise InvalidComposition, "compiler-free path needs a boundary" if compiler_free["boundary"].to_s.strip.empty?

      backed_status = compiler_backed["status"].to_s
      unless %w[proved_in_kernel bounded_conditional].include?(backed_status)
        raise InvalidComposition, "compiler-backed path has unknown status #{backed_status.inspect}"
      end
      if backed_status == "proved_in_kernel" && compiler_backed["theorem"].to_s.strip.empty?
        raise InvalidComposition, "compiler-backed proved status needs a theorem"
      end
      raise InvalidComposition, "compiler-backed status needs a boundary" if compiler_backed["boundary"].to_s.strip.empty?

      kind = correspondence["kind"].to_s
      unless CORRESPONDENCE_KINDS.include?(kind)
        raise InvalidComposition, "unknown assurance correspondence kind #{kind.inspect}"
      end
      if kind == "proved" && correspondence["theorem"].to_s.strip.empty?
        raise InvalidComposition, "proved correspondence needs a theorem"
      end
      if claim.dig("real_ruby_correspondence", "kind") != kind
        raise InvalidComposition, "assurance correspondence does not match claim.real_ruby_correspondence"
      end

      {
        "compiler_free" => {
          "status" => free_status,
          "is_proof" => false,
          "boundary" => compiler_free["boundary"],
          "note" => compiler_free["note"]
        },
        "compiler_backed" => {
          "status" => backed_status,
          "is_proof" => backed_status == "proved_in_kernel",
          "theorem" => compiler_backed["theorem"],
          "boundary" => compiler_backed["boundary"],
          "note" => compiler_backed["note"]
        },
        "correspondence" => {
          "kind" => kind,
          "theorem" => correspondence["theorem"],
          "boundary" => correspondence["boundary"],
          "note" => correspondence["note"]
        }
      }
    end

    def normalize_comprehension(raw, root)
      raise InvalidComposition, "comprehension must be an object" unless raw.is_a?(Hash)

      status = raw["status"].to_s
      raise InvalidComposition, "unknown comprehension status #{status.inspect}" unless
        COMPREHENSION_STATUSES.include?(status)
      if status == "measured"
        evidence = raw["evidence"]
        raise InvalidComposition, "measured comprehension needs an evidence artifact" unless evidence.is_a?(Hash)
        artifact = artifact_status(evidence, root: root, owner: "comprehension evidence", require_pin: true)
        raise InvalidComposition, "comprehension evidence is missing or stale" unless
          artifact.fetch("exists") && !artifact.fetch("stale")
        return { "status" => status, "evidence" => artifact, "reason" => raw["reason"] }
      end
      raise InvalidComposition, "unmeasured comprehension needs a reason" if raw["reason"].to_s.strip.empty?

      {
        "status" => status,
        "external_evidence_required" => raw.fetch("external_evidence_required", status != "measured"),
        "reason" => raw["reason"],
        "evidence" => raw["evidence"]
      }
    end

    def collect_theorems(links:, properties:, paths:, claim:)
      entries = []
      correspondence = claim.fetch("real_ruby_correspondence")
      if correspondence["theorem"]
        entries << { "theorem" => correspondence["theorem"], "source" => correspondence["source"],
                     "owner" => "claim real_ruby_correspondence", "preserves" => [] }
      end
      links.each do |link|
        entries << { "theorem" => link["theorem"], "source" => link["source"], "owner" => "link #{link['id']}",
                     "preserves" => link["preserves"] } if link["theorem"]
        link.fetch("assumptions").each do |assumption|
          entries << { "theorem" => assumption["theorem"], "source" => assumption["source"],
                       "owner" => "link #{link['id']} assumption #{assumption['id']}", "preserves" => [] } if assumption["theorem"]
        end
      end
      properties.each do |property|
        entries << { "theorem" => property["theorem"], "source" => property["source"],
                     "owner" => "property #{property['id']}", "preserves" => property["preserves"] } if property["theorem"]
        property.fetch("assumptions").each do |assumption|
          entries << { "theorem" => assumption["theorem"], "source" => assumption["source"],
                       "owner" => "property #{property['id']} assumption #{assumption['id']}", "preserves" => [] } if assumption["theorem"]
        end
      end
      paths.each_value do |path|
        source = path["lean_source"]
        Array(path["proved_theorems"]).each do |theorem|
          entries << { "theorem" => theorem, "source" => source,
                       "owner" => "verification path #{path['path_id']}", "preserves" => [] } if source
        end
      end
      entries.uniq { |entry| [entry["theorem"], entry["source"]] }
    end

    def collect_semantic_requirements(links:, properties:)
      (links + properties).each_with_object({}) do |item, map|
        theorem = item["theorem"]
        next unless theorem && item.fetch("preserves", []).any?

        map[theorem] ||= []
        map[theorem] |= item.fetch("preserves")
      end
    end

    def normalize_theorem_bindings(raw, entries, root)
      raise InvalidComposition, "theorem_bindings must be an object" unless raw.is_a?(Hash)

      sources = entries.each_with_object({}) do |entry, map|
        theorem = entry.fetch("theorem")
        map[theorem] ||= []
        map[theorem] |= [entry["source"]]
      end
      missing = sources.keys - raw.keys
      extra = raw.keys - sources.keys
      raise InvalidComposition, "theorem_bindings is missing #{missing.sort.join(', ')}" unless missing.empty?
      raise InvalidComposition, "theorem_bindings has unrequested entries #{extra.sort.join(', ')}" unless extra.empty?

      sources.to_h do |theorem, theorem_sources|
        if theorem_sources.compact.uniq.length != 1
          raise InvalidComposition, "theorem #{theorem} is declared from multiple sources: #{theorem_sources.compact.uniq.inspect}"
        end
        source = theorem_sources.compact.first
        binding = raw.fetch(theorem)
        raise InvalidComposition, "theorem binding #{theorem} must be an object" unless binding.is_a?(Hash)
        unless binding["source"] == source
          raise InvalidComposition, "theorem binding #{theorem} source #{binding['source'].inspect} does not match #{source.inspect}"
        end
        expected_module = module_name(source)
        theorem_namespace = theorem.split(".")[0..-2].join(".")
        unless theorem_namespace == expected_module ||
               expected_module.start_with?("#{theorem_namespace}.") ||
               theorem_namespace.start_with?("#{expected_module}.")
          raise InvalidComposition,
                "theorem #{theorem} is not declared as theorem/lemma in its bound source #{source}"
        end
        declaration_kind = binding["declaration_kind"].to_s
        unless DECLARATION_KINDS.include?(declaration_kind)
          raise InvalidComposition, "theorem binding #{theorem} has unknown declaration_kind #{declaration_kind.inspect}"
        end
        statement = normalize_statement(binding["statement"])
        raise InvalidComposition, "theorem binding #{theorem} needs a statement" if statement.empty?
        statement_sha256 = binding["statement_sha256"].to_s
        unless statement_sha256.match?(HASH_PATTERN) && statement_sha256 == Digest::SHA256.hexdigest(statement)
          raise InvalidComposition, "theorem binding #{theorem} has a stale statement_sha256"
        end
        axioms = Array(binding["axioms"]).map(&:to_s).sort
        unless axioms.all? { |axiom| ALLOWED_AXIOMS.include?(axiom) }
          raise InvalidComposition, "theorem binding #{theorem} names disallowed axioms: #{axioms.inspect}"
        end
        markers = Array(binding["conclusion_markers"]).map(&:to_s).reject(&:empty?)
        raise InvalidComposition, "theorem binding #{theorem} needs conclusion_markers" if markers.empty?
        assumption_markers = Array(binding["assumption_markers"]).map(&:to_s).reject(&:empty?)

        input_domain = normalize_input_domain(binding["input_domain"], owner: "theorem binding #{theorem}",
                                              required: false)
        [theorem, {
          "theorem" => theorem,
          "source" => source,
          "declaration_kind" => declaration_kind,
          "statement" => statement,
          "statement_sha256" => statement_sha256,
          "axioms" => axioms,
          "conclusion_markers" => markers,
          "assumption_markers" => assumption_markers,
          "input_domain" => input_domain
        }]
      end
    end

    def normalize_statement(text)
      text.to_s.gsub(/\s+/, " ").strip
    end

    def summarize_assumptions(links:, properties:, boundary_index:)
      rows = (links + properties).flat_map do |item|
        item.fetch("assumptions").map do |assumption|
          assumption.merge("owner" => item["id"])
        end
      end
      open = rows.reject { |row| row.fetch("discharged") }
      orphan_ids = open.reject { |row| row["boundary"] && boundary_index.key?(row["boundary"]) }
                        .map { |row| row["id"].to_s }
      {
        "rows" => rows,
        "discharged" => rows.select { |row| row.fetch("discharged") }.map { |row| row["text"] },
        "open" => open.map do |row|
          { "kind" => row.fetch("kind"), "status" => row.fetch("status"),
            "owner" => row["owner"], "text" => row.fetch("text"),
            "boundary" => row["boundary"] }
        end,
        "open_count" => open.length,
        "orphan_ids" => orphan_ids,
        "kinds" => rows.group_by { |row| row.fetch("kind") }.transform_values(&:length)
      }
    end

    def validate_assumption_closure!(summary, boundaries)
      orphan_ids = summary.fetch("orphan_ids")
      raise InvalidComposition, "assumptions without a declared boundary: #{orphan_ids.join(', ')}" unless orphan_ids.empty?

      boundary_ids = boundaries.map { |row| row.fetch("id") }
      summary.fetch("rows").each do |row|
        next if row.fetch("discharged")

        raise InvalidComposition, "assumption #{row['id']} references an unknown boundary" unless
          boundary_ids.include?(row["boundary"])
      end
    end

    def compute_status(links, properties, boundaries, assumption_summary, comprehension, dependencies)
      open_boundaries = boundaries.reject { |row| row.fetch("kind") == "tested" }
      property_pending = properties.any? { |row| row.fetch("status") != "proved_in_kernel" }
      comprehension_pending = comprehension.fetch("status") != "measured"
      dependency_open = dependencies.fetch("gate") != "closed"
      if property_pending
        "incomplete"
      elsif !open_boundaries.empty? || assumption_summary.fetch("open_count").positive? ||
            comprehension_pending || dependency_open
        "bounded_with_contracts"
      elsif links.all? { |row| row.fetch("status") == "proved_in_kernel" }
        "verified_bounded"
      else
        "incomplete"
      end
    end

    def check_theorem_bindings(entries, bindings, semantic_requirements:, root:, checker: nil)
      imports = entries.map { |entry| module_name(entry.fetch("source")) }.uniq.sort
      body = +""
      body << imports.map { |name| "import #{name}\n" }.join
      body << "\n"
      entries.each do |entry|
        theorem = entry.fetch("theorem")
        body << "#check #{theorem}\n"
        body << "#print axioms #{theorem}\n"
      end
      witness_count = 0
      bindings.each do |theorem, binding|
        next unless binding["input_domain"]

        binding["input_domain"].fetch("witnesses").each do |witness|
          witness_count += 1
          body << "-- input-domain witness for #{theorem}\n"
          if witness["expected"]
            body << "example : (#{witness['expr']}) = #{witness['expected']} := #{witness['proof']}\n"
          else
            body << "example : (#{witness['expr']}) := #{witness['proof']}\n"
          end
        end
      end
      selected_checker = checker || method(:default_binding_checker)
      result = selected_checker.call(body, root: root)
      result = result.transform_keys(&:to_s) if result.is_a?(Hash)
      status = result.fetch("status", "failed").to_s
      unless status == "passed"
        raise InvalidComposition, "Lean theorem binding check failed: #{result['error'] || result['output_tail']}"
      end
      checks = result.fetch("checks")
      raise InvalidComposition, "binding checker returned no theorem checks" unless checks.is_a?(Hash)

      checked = {}
      bindings.each do |theorem, binding|
        actual = checks[theorem]
        raise InvalidComposition, "Lean binding check did not report #{theorem}" if actual.nil?

        statement = normalize_statement(actual["statement"])
        unless statement == binding["statement"]
          raise InvalidComposition, "theorem #{theorem} statement does not match its manifest binding"
        end
        unless Digest::SHA256.hexdigest(statement) == binding["statement_sha256"]
          raise InvalidComposition, "theorem #{theorem} statement hash does not match its binding"
        end
        binding.fetch("conclusion_markers").each do |marker|
          unless statement.include?(marker)
            raise InvalidComposition, "theorem #{theorem} statement does not contain #{marker.inspect}"
          end
        end
        Array(binding["assumption_markers"]).each do |marker|
          unless statement.include?(marker)
            raise InvalidComposition, "theorem #{theorem} statement does not contain its assumption #{marker.inspect}"
          end
        end
        Array(semantic_requirements[theorem]).each do |marker|
          unless statement.include?(marker)
            raise InvalidComposition, "theorem #{theorem} does not preserve the link marker #{marker.inspect}"
          end
        end
        axioms = Array(actual["axioms"]).map(&:to_s).sort
        unless axioms == binding["axioms"]
          raise InvalidComposition, "theorem #{theorem} axioms #{axioms.inspect} do not match binding #{binding['axioms'].inspect}"
        end
        disallowed = axioms - ALLOWED_AXIOMS
        raise InvalidComposition, "theorem #{theorem} depends on disallowed axioms: #{disallowed.join(', ')}" unless disallowed.empty?
        raise InvalidComposition, "theorem #{theorem} depends on sorryAx" if axioms.include?("sorryAx")

        verify_declaration_kind!(theorem, binding, root)
        checked[theorem] = {
          "statement_sha256" => binding["statement_sha256"],
          "axioms" => axioms,
          "markers" => binding["conclusion_markers"],
          "assumption_markers" => binding["assumption_markers"],
          "input_domain_witnesses" => binding["input_domain"] ? binding["input_domain"].fetch("witnesses").length : 0
        }
      end
      reported_witnesses = result.dig("witnesses", "count") || result["witness_count"] || 0
      unless reported_witnesses.to_i == witness_count
        raise InvalidComposition, "Lean did not check every input-domain witness (#{reported_witnesses}/#{witness_count})"
      end
      {
        "status" => "passed",
        "imports" => imports,
        "theorems" => checked.keys.sort,
        "bindings" => checked,
        "theorem_count" => checked.length,
        "witness_count" => witness_count,
        "command" => result["command"],
        "exit_status" => result["exit_status"],
        "output_sha256" => result["output_sha256"],
        "output_tail" => result["output_tail"],
        "error" => nil
      }
    end

    def verify_declaration_kind!(theorem, binding, root)
      source = binding.fetch("source")
      text = File.read(File.join(root, source), encoding: "utf-8")
      last = theorem.split(".").last
      pattern = /^\s*(theorem|lemma)\s+(?:[A-Za-z0-9_?.]+\.)*#{Regexp.escape(last)}\b/
      match = text.match(pattern)
      raise InvalidComposition, "theorem #{theorem} is not declared as theorem/lemma in #{source}" if match.nil?
      unless match[1] == binding.fetch("declaration_kind")
        raise InvalidComposition, "theorem #{theorem} declaration kind #{match[1]} does not match binding"
      end
      forbidden = /^\s*(axiom|constant|opaque)\s+(?:[A-Za-z0-9_?.]+\.)*#{Regexp.escape(last)}\b/
      if text.match?(forbidden)
        raise InvalidComposition, "theorem #{theorem} is an axiom/constant/opaque declaration, not a proved theorem"
      end
    end

    def default_binding_checker(body, root:)
      Dir.mktmpdir("rails-formal-composition-") do |directory|
        path = File.join(directory, "composition_check.lean")
        File.write(path, body)
        imports = body.lines.grep(/\Aimport /).map { |line| line.sub(/\Aimport /, "").strip }
        build_stdout, build_stderr, build_status = Open3.capture3("lake", "build", *imports, chdir: root)
        unless build_status.success?
          return {
            "status" => "failed",
            "command" => ["lake", "build", *imports],
            "exit_status" => build_status.exitstatus,
            "output_sha256" => Digest::SHA256.hexdigest("#{build_stdout}\n#{build_stderr}"),
            "output_tail" => "#{build_stdout}\n#{build_stderr}".lines.last(30).join,
            "error" => "lake build failed for composition imports"
          }
        end
        stdout, stderr, status = Open3.capture3("lake", "env", "lean", path, chdir: root)
        output = "#{stdout}\n#{stderr}"
        theorems = body.lines.grep(/\A#check /).map { |line| line.sub(/\A#check /, "").strip }
        untrusted = output.match?(/sorryAx|declaration uses 'sorry'|Lean\.ofReduceBool|Lean\.trustCompiler/)
        checks = if status.success? && !untrusted
          parse_binding_output(output, theorems)
        end
        witness_count = body.lines.count { |line| line.start_with?("example : ") }
        {
          "status" => status.success? && !untrusted ? "passed" : "failed",
          "command" => ["lake", "env", "lean", "composition_check.lean"],
          "exit_status" => status.exitstatus,
          "output_sha256" => Digest::SHA256.hexdigest(output),
          "output_tail" => output.lines.last(30).join,
          "checks" => checks || {},
          "witnesses" => { "count" => status.success? ? witness_count : 0 },
          "error" => if status.success? && !untrusted
            nil
          elsif untrusted
            "composition check used sorry/native_decide/trustCompiler"
          else
            "Lean theorem binding check failed"
          end
        }
      end
    rescue Errno::ENOENT => error
      {
        "status" => "unavailable",
        "error" => "lake is not on PATH: #{error.message}",
        "output_tail" => "",
        "checks" => {},
        "witnesses" => { "count" => 0 }
      }
    end

    def parse_binding_output(output, theorems)
      checks = {}
      buffer = []
      expected = theorems.dup
      lines = output.lines
      index = 0
      while index < lines.length
        line = lines[index]
        if (match = line.match(/\A'(?<name>[^']+)'\s+does not depend on any axioms\s*\z/))
          record_binding_check!(checks, expected, match[:name], buffer, [])
          buffer = []
        elsif (match = line.match(/\A'(?<name>[^']+)'\s+depends on axioms:\s*\[(?<rest>.*)\s*\z/))
          axioms_text = +match[:rest]
          until axioms_text.include?("]")
            index += 1
            raise InvalidComposition, "unterminated axiom list for #{match[:name]}" if index >= lines.length

            axioms_text << " " << lines[index].strip
          end
          axioms = axioms_text.split("]", 2).first.to_s.split(/[,\s]+/).reject(&:empty?).sort
          record_binding_check!(checks, expected, match[:name], buffer, axioms)
          buffer = []
        else
          buffer << line
        end
        index += 1
      end
      raise InvalidComposition, "Lean did not report axioms for #{expected.join(', ')}" unless expected.empty?

      checks
    end

    def record_binding_check!(checks, expected, name, buffer, axioms)
      unless expected.first == name
        raise InvalidComposition, "unexpected Lean axiom output for #{name.inspect}; expected #{expected.first.inspect}"
      end
      statement = normalize_statement(buffer.join(" "))
      raise InvalidComposition, "Lean produced an empty statement for #{name}" if statement.empty?

      checks[name] = { "statement" => statement, "axioms" => axioms }
      expected.shift
    end

    def default_lean_checker(body, root:)
      default_binding_checker(body, root: root)
    end

    def artifact_status(artifact, root:, owner: "artifact", require_pin: false)
      path, pin = case artifact
                  when String then [artifact, nil]
                  when Hash then [artifact["path"], artifact["sha256"]]
                  else
                    raise InvalidComposition, "#{owner} must be a path or an object"
                  end
      raise InvalidComposition, "#{owner} path is missing" if path.to_s.strip.empty?
      raise InvalidComposition, "#{owner} path must be repository-relative: #{path}" if Pathname.new(path.to_s).absolute?
      if require_pin
        unless pin.is_a?(String) && pin.match?(HASH_PATTERN)
          raise InvalidComposition, "#{owner} must pin a sha256 digest"
        end
      elsif pin && !pin.match?(HASH_PATTERN)
        raise InvalidComposition, "#{owner} sha256 is malformed"
      end

      absolute = resolve_inside(root, path)
      exists = File.file?(absolute)
      digest = exists ? digest_file(absolute) : nil
      stale = exists && pin && pin != digest
      {
        "path" => path,
        "exists" => exists,
        "sha256" => digest,
        "pin" => pin,
        "stale" => stale
      }
    end

    def evidence_status(evidence, root:, owner:)
      return nil if evidence.nil?
      return evidence if evidence.is_a?(Hash) && evidence["exists"]

      path = evidence.is_a?(Hash) ? evidence["path"] : evidence
      return { "text" => evidence.to_s, "exists" => nil } if path.to_s.strip.empty?
      unless path.is_a?(String) && (path.include?("/") || path.match?(/\.(?:rb|json|lean|md|sh|py|rbs)\z/))
        return { "text" => path, "exists" => nil }
      end

      absolute = resolve_inside(root, path)
      exists = File.file?(absolute)
      pinned = evidence.is_a?(Hash) ? evidence["sha256"] : nil
      digest = exists ? digest_file(absolute) : nil
      {
        "path" => path,
        "exists" => exists,
        "sha256" => digest,
        "pin" => pinned,
        "stale" => exists && pinned && pinned != digest
      }
    end

    def lean_source?(source, root)
      return false unless source.is_a?(String) && source.end_with?(".lean")

      absolute = resolve_inside(root, source)
      File.file?(absolute)
    rescue InvalidComposition
      false
    end

    def module_name(source)
      source.sub(/\.lean\z/, "").tr("/", ".").sub(/\A\./, "")
    end

    def resolve_inside(root, path)
      absolute = File.expand_path(path.to_s, root)
      base = File.expand_path(root)
      unless absolute == base || absolute.start_with?("#{base}/") || absolute.start_with?("#{base}\\")
        raise InvalidComposition, "path escapes the repository: #{path}"
      end

      absolute
    end

    # ------------------------------------------------------- same specification

    # Verify that a dual-path execution report exercises the same specification
    # through both declared paths. The report is either re-executed by a
    # trusted executor (default) or verified as an HMAC-signed execution
    # attestation. A status string and matching paths alone are never enough.
    def verify_same_specification!(manifest, dual_report, root: Dir.pwd,
                                   trusted_executor: nil, reexecute: true,
                                   attestation_key: nil)
      raise InvalidComposition, "manifest must be an object" unless manifest.is_a?(Hash)

      same_spec = manifest.fetch("same_specification")
      spec_path = same_spec.fetch("spec_path")
      verify_specification!(
        spec_path: spec_path,
        dual_report: dual_report,
        root: root,
        manifest: manifest,
        expected_spec_sha256: same_spec["spec_sha256"],
        expected_spec_document_sha256: same_spec["spec_document_sha256"],
        expected_property_ids: same_spec["property_ids"],
        expected_property_theorems: same_spec["property_theorems"],
        trusted_executor: trusted_executor,
        reexecute: reexecute,
        attestation_key: attestation_key
      ).merge(
        "status" => "same_spec_verified",
        "claim" => same_spec["claim"],
        "manifest_claim" => manifest["claim"]
      )
    end

    def verify_specification!(spec_path:, dual_report:, root: Dir.pwd, manifest: nil,
                              expected_spec_sha256: nil, expected_spec_document_sha256: nil,
                              expected_property_ids: nil, expected_property_theorems: nil,
                              trusted_executor: nil, reexecute: true,
                              attestation_key: nil)
      metadata = specification_metadata(spec_path, root: root)
      if expected_spec_sha256 && expected_spec_sha256 != metadata.fetch("file_sha256")
        raise InvalidComposition, "same specification file hash changed"
      end
      if expected_spec_document_sha256 && expected_spec_document_sha256 != metadata.fetch("document_sha256")
        raise InvalidComposition, "same specification content hash changed"
      end
      if expected_property_ids && Array(expected_property_ids).sort != metadata.fetch("property_ids").sort
        raise InvalidComposition, "same specification target properties changed"
      end
      if expected_property_theorems && Array(expected_property_theorems).sort != metadata.fetch("property_theorems").sort
        raise InvalidComposition, "same specification theorem targets changed"
      end

      path_entries = manifest ? manifest.fetch("verification_paths") : metadata.fetch("path_entries")
      unless reexecute
        if attestation_key.to_s.strip.empty?
          raise InvalidComposition,
                "same_spec_verified requires a trusted re-execution or a nonempty attestation key"
        end
      end
      report = validate_dual_report!(
        metadata, dual_report,
        path_entries: path_entries,
        root: root,
        require_signature: !reexecute,
        attestation_key: attestation_key
      )

      mode = if reexecute
        executor = trusted_executor || lambda do |spec, root:, spec_path:, attestation_key:|
          Architecture.dual_path(spec, root: root, spec_path: spec_path,
                                 attestation_key: attestation_key)
        end
        fresh = executor.call(metadata.fetch("spec"), root: root, spec_path: spec_path,
                              attestation_key: attestation_key)
        fresh_checked = validate_dual_report!(
          metadata, fresh,
          path_entries: path_entries,
          root: root,
          require_signature: !attestation_key.to_s.empty?,
          attestation_key: attestation_key
        )
        compare_reexecution!(report, fresh_checked)
        "trusted_reexecution"
      else
        unless attestation_key.to_s.strip.empty?
          "signed_attestation"
        else
          raise InvalidComposition,
                "same_spec_verified requires a trusted re-execution or a nonempty attestation key"
        end
      end

      {
        "status" => "same_spec_verified",
        "spec_path" => spec_path,
        "spec_id" => metadata.fetch("spec_id"),
        "spec_sha256" => metadata.fetch("file_sha256"),
        "spec_document_sha256" => metadata.fetch("document_sha256"),
        "property_ids" => metadata.fetch("property_ids"),
        "property_theorems" => metadata.fetch("property_theorems"),
        "input_domain_sha256" => metadata.fetch("input_domain_sha256"),
        "paths" => PATH_IDS,
        "mode" => mode,
        "runtime" => report.fetch("runtime"),
        "lean" => report.fetch("lean"),
        "dependencies" => report.fetch("dependencies"),
        "repository" => report.fetch("repository"),
        "attestations" => PATH_IDS.to_h do |id|
          [id, {
            "run_id" => report.dig("paths", id, "execution", "run_id"),
            "results_sha256" => report.dig("paths", id, "execution", "results_sha256"),
            "output_sha256" => report.dig("paths", id, "execution", "output_sha256"),
            "command" => report.dig("paths", id, "execution", "command"),
            "implementation_sha256" => report.dig("paths", id, "execution", "implementation", "sha256"),
            "harness_sha256" => report.dig("paths", id, "execution", "harness", "sha256"),
            "signature" => if !report.dig("paths", id, "execution", "signature")
              "not_present"
            elsif attestation_key.to_s.strip.empty?
              "not_checked"
            else
              "verified"
            end
          }]
        end,
        "compiler_free" => report.dig("paths", "compiler_free"),
        "compiler_backed" => report.dig("paths", "compiler_backed")
      }
    end

    def specification_metadata(spec_path, root:)
      absolute = resolve_inside(root, spec_path)
      raise InvalidComposition, "same specification file is missing: #{spec_path}" unless File.file?(absolute)

      spec = load(absolute)
      validate_specification_document!(spec, spec_path)
      properties = spec.dig("reduced_spec", "properties")
      property_ids = properties.map { |row| row.fetch("id") }
      property_theorems = properties.map { |row| row.fetch("theorem") }
      compiler_backed_theorems = Array(spec.dig("paths", "compiler_backed", "proved_theorems"))
      missing = property_theorems - compiler_backed_theorems
      unless missing.empty?
        raise InvalidComposition, "compiler_backed path does not prove target properties: #{missing.join(', ')}"
      end

      {
        "path" => spec_path,
        "spec" => spec,
        "spec_id" => spec.fetch("spec_id"),
        "file_sha256" => StableDigest.file_sha256(absolute, normalize_newlines: true),
        "document_sha256" => StableDigest.sha256(spec),
        "property_ids" => property_ids,
        "property_theorems" => property_theorems,
        "input_domain_sha256" => StableDigest.sha256(spec.fetch("vectors")),
        "path_entries" => spec.fetch("paths").transform_values do |config|
          {
            "artifact" => { "path" => config.fetch("artifact"), "sha256" => config.fetch("sha256") },
            "harness" => { "path" => config.fetch("harness"), "sha256" => config.fetch("harness_sha256") }
          }
        end
      }
    end

    def validate_specification_document!(spec, spec_path)
      raise InvalidComposition, "#{spec_path} must be an object" unless spec.is_a?(Hash)
      %w[schema_version spec_id claim paths vectors].each do |key|
        raise InvalidComposition, "#{spec_path} is missing #{key}" unless spec.key?(key)
      end
      claim = spec.fetch("claim")
      %w[id property scope].each do |key|
        raise InvalidComposition, "#{spec_path} claim is missing #{key}" if claim[key].to_s.strip.empty?
      end
      paths = spec.fetch("paths")
      raise InvalidComposition, "#{spec_path} paths must be #{PATH_IDS.inspect}" unless paths.keys.sort == PATH_IDS.sort
      paths.each do |id, config|
        %w[artifact sha256 harness harness_sha256].each do |key|
          raise InvalidComposition, "#{spec_path} path #{id} is missing #{key}" if config[key].to_s.strip.empty?
        end
      end
      vectors = spec.fetch("vectors")
      raise InvalidComposition, "#{spec_path} vectors must be a nonempty array" unless
        vectors.is_a?(Array) && !vectors.empty?
      ids = vectors.map { |vector| vector.fetch("id", nil) }
      raise InvalidComposition, "#{spec_path} every vector needs an id" if ids.any? { |id| id.to_s.strip.empty? }
      raise InvalidComposition, "#{spec_path} vector ids must be unique" unless ids.uniq.length == ids.length
      properties = Array(spec.dig("reduced_spec", "properties"))
      raise InvalidComposition, "#{spec_path} has no reduced-spec properties" if properties.empty?

      property_ids = properties.map { |row| row.fetch("id") }
      raise InvalidComposition, "#{spec_path} property ids must be unique" unless property_ids.uniq.length == property_ids.length
      properties.each do |row|
        raise InvalidComposition, "#{spec_path} property needs a theorem" if row["theorem"].to_s.strip.empty?
      end
    end

    def validate_dual_report!(metadata, report, path_entries:, root:, require_signature:, attestation_key:)
      raise InvalidComposition, "dual report must be an object" unless report.is_a?(Hash)

      spec = metadata.fetch("spec")
      if report["spec_id"] != metadata.fetch("spec_id")
        raise InvalidComposition, "dual report spec_id #{report['spec_id'].inspect} is not #{metadata['spec_id'].inspect}"
      end
      validate_report_spec_binding!(metadata, report, root)
      unless report["claim"].eql?(spec.fetch("claim")) &&
             report["guarantee_scope"].eql?(Architecture.guarantee_scope(spec["guarantee_scope"]))
        raise InvalidComposition, "dual report claim or guarantee scope differs from the specification"
      end
      unless report["paths"].is_a?(Hash) && report["paths"].keys.sort == PATH_IDS.sort
        raise InvalidComposition, "dual report must contain exactly #{PATH_IDS.inspect}"
      end
      unless report.dig("runtime", "status") == "equivalent"
        raise InvalidComposition, "dual-path runtime status is #{report.dig('runtime', 'status').inspect}, not equivalent"
      end
      unless report.dig("lean", "status") == "passed"
        raise InvalidComposition, "dual-path Lean status is #{report.dig('lean', 'status').inspect}, not passed"
      end

      all_dependencies = PATH_IDS.map { |id| report.dig("paths", id, "execution", "dependencies") }
      if all_dependencies.any? { |deps| !deps.is_a?(Hash) || deps.empty? }
        raise InvalidComposition, "both paths need dependency version bindings"
      end
      unless all_dependencies.uniq.length == 1
        raise InvalidComposition, "the two paths recorded different dependency versions"
      end
      unless all_dependencies.first == report["dependencies"]
        raise InvalidComposition, "path dependency bindings do not match the report dependencies"
      end
      expected_dependencies = Architecture.dependency_versions(root)
      unless all_dependencies.first == expected_dependencies
        raise InvalidComposition, "attested dependency versions are stale"
      end

      run_ids = []
      results_by_path = {}
      PATH_IDS.each do |id|
        entry = path_entries.fetch(id)
        result = report.fetch("paths").fetch(id)
        raise InvalidComposition, "dual-path #{id} must be an object" unless result.is_a?(Hash)
        unless result["status"] == "ok"
          raise InvalidComposition, "dual-path #{id} status is #{result['status'].inspect}, not ok"
        end
        expected_artifact = entry.fetch("artifact")
        expected_harness = entry.fetch("harness")
        unless result.dig("artifact", "path") == expected_artifact["path"]
          raise InvalidComposition, "dual-path #{id} artifact does not match the manifest"
        end
        unless result.dig("harness", "path") == expected_harness["path"]
          raise InvalidComposition, "dual-path #{id} harness does not match the manifest"
        end
        unless [result.dig("artifact", "sha256"), result.dig("artifact", "sha256_lf")].compact
                                                                                       .include?(metadata_artifact_digest(expected_artifact, root))
          raise InvalidComposition, "dual-path #{id} artifact digest is stale"
        end
        unless [result.dig("harness", "sha256"), result.dig("harness", "sha256_lf")].compact
                                                                                     .include?(metadata_artifact_digest(expected_harness, root))
          raise InvalidComposition, "dual-path #{id} harness digest is stale"
        end

        execution = result["execution"]
        raise InvalidComposition, "dual-path #{id} has no execution attestation" unless execution.is_a?(Hash)
        unless execution["kind"] == ATTESTATION_KIND && execution["path_id"] == id
          raise InvalidComposition, "dual-path #{id} execution attestation has the wrong identity"
        end
        unless execution["path_status"] == "ok" && execution["exit_status"].eql?(0) && result["exit_status"].eql?(0)
          raise InvalidComposition, "dual-path #{id} was not executed successfully"
        end
        config = spec.fetch("paths").fetch(id)
        links = Architecture.theorem_links(config, root: root)
        unless links["header_linked"] && result["theorem_links"].eql?(links)
          raise InvalidComposition, "dual-path #{id} theorem links disagree with source or generated header"
        end
        run_id = execution["run_id"].to_s
        raise InvalidComposition, "dual-path #{id} has no run id" if run_id.empty?
        unless report["run_id"].is_a?(String) && !report["run_id"].strip.empty? && run_id == "#{report['run_id']}/#{id}"
          raise InvalidComposition, "dual-path #{id} execution belongs to a different run"
        end
        run_ids << run_id

        spec_binding = execution["spec"]
        unless spec_binding.is_a?(Hash) &&
               spec_binding["sha256"] == metadata.fetch("document_sha256") &&
               spec_binding["file_sha256"] == metadata.fetch("file_sha256") &&
               spec_binding["spec_id"] == metadata.fetch("spec_id") &&
               Array(spec_binding["property_ids"]).sort == metadata.fetch("property_ids").sort &&
               Array(spec_binding["property_theorems"]).sort == metadata.fetch("property_theorems").sort
          raise InvalidComposition, "dual-path #{id} is bound to different spec content or target properties"
        end

        selected = selected_vectors(spec, id)
        domain = execution["input_domain"]
        unless domain.is_a?(Hash) &&
               domain["full_vectors_sha256"] == metadata.fetch("input_domain_sha256") &&
               domain["vectors_sha256"] == StableDigest.sha256(selected) &&
               Array(domain["vector_ids"]).sort == selected.map { |vector| vector.fetch("id") }.sort
          raise InvalidComposition, "dual-path #{id} is bound to a different input domain"
        end

        implementation = execution["implementation"]
        harness = execution["harness"]
        unless implementation.is_a?(Hash) &&
               implementation["path"] == expected_artifact["path"] &&
               implementation["sha256"] == metadata_artifact_digest(expected_artifact, root) &&
               implementation["declared_sha256"] == expected_artifact["sha256"]
          raise InvalidComposition, "dual-path #{id} implementation/generated artifact binding is stale"
        end
        unless harness.is_a?(Hash) &&
               harness["path"] == expected_harness["path"] &&
               harness["sha256"] == metadata_artifact_digest(expected_harness, root) &&
               harness["declared_sha256"] == expected_harness["sha256"]
          raise InvalidComposition, "dual-path #{id} harness binding is stale"
        end

        repository = execution["repository"]
        unless repository.is_a?(Hash) && repository == report["repository"] &&
               repository["commit"].to_s.match?(/\A[0-9a-f]{40}\z/) && repository["commit"] == repository_commit(root)
          raise InvalidComposition, "dual-path #{id} was executed on a different commit"
        end
        command = execution["command"]
        unless command.is_a?(Array) && !command.empty? && command.all? { |s| s.is_a?(String) && !s.empty? } &&
               command == result["command"]
          raise InvalidComposition, "dual-path #{id} has a missing or inconsistent execution command"
        end
        %w[stdout_sha256 stderr_sha256].each do |field|
          unless execution[field].is_a?(String) && execution[field].match?(/\A[0-9a-f]{64}\z/) &&
                 execution[field] == result[field]
            raise InvalidComposition, "dual-path #{id} has a missing or inconsistent #{field}"
          end
        end
        validate_timestamps!(execution, id)
        validate_execution_results!(spec, id, result, selected)
        unless execution["results_sha256"] == StableDigest.sha256(Array(result["results"]))
          raise InvalidComposition, "dual-path #{id} results were modified after execution"
        end
        expected_output = StableDigest.sha256(
          "status" => result["status"],
          "results" => Array(result["results"]),
          "stdout_sha256" => result["stdout_sha256"],
          "stderr_sha256" => result["stderr_sha256"]
        )
        unless execution["output_sha256"] == expected_output
          raise InvalidComposition, "dual-path #{id} output hash does not match the measured output"
        end
        unless execution.dig("lean_check", "status") == "passed" &&
               execution.dig("lean_check", "sha256") == StableDigest.sha256(report.fetch("lean"))
          raise InvalidComposition, "dual-path #{id} Lean result binding is stale"
        end

        if require_signature || (execution.key?("signature") && !attestation_key.to_s.strip.empty?)
          signature = execution["signature"]
          unless signature.is_a?(Hash)
            raise InvalidComposition, "dual-path #{id} execution attestation is unsigned"
          end
          payload = execution.reject { |key, _| key == "signature" }
          unless StableDigest.valid_signature?(payload, signature, attestation_key)
            raise InvalidComposition, "dual-path #{id} execution attestation signature is invalid"
          end
        end
        results_by_path[id] = result.fetch("results")
      end
      raise InvalidComposition, "the two paths reused one run id" unless run_ids.uniq.length == run_ids.length

      cross_check_results!(spec, results_by_path)
      runtime = Architecture.compare_paths(spec.fetch("paths"), spec.fetch("vectors"), report.fetch("paths"))
      unless runtime.eql?(report["runtime"]) && report["status"] == "verified_bounded"
        raise InvalidComposition, "dual report does not match the observed runtime comparison"
      end
      {
        "paths" => report.fetch("paths"),
        "runtime" => report.fetch("runtime"),
        "lean" => report.fetch("lean"),
        "dependencies" => report.fetch("dependencies"),
        "repository" => report.fetch("repository"),
        "run_ids" => run_ids
      }
    end

    def validate_report_spec_binding!(metadata, report, root)
      binding = report["spec"]
      raise InvalidComposition, "dual report has no spec binding" unless binding.is_a?(Hash)
      unless binding["sha256"] == metadata.fetch("document_sha256")
        raise InvalidComposition, "dual report spec content hash does not match the specification"
      end
      unless binding["file_sha256"] == metadata.fetch("file_sha256")
        raise InvalidComposition, "dual report spec file hash is stale"
      end
      if binding["path"]
        expected_path = File.expand_path(metadata.fetch("path"), root)
        actual_path = File.expand_path(binding["path"], root)
        unless actual_path == expected_path
          raise InvalidComposition, "dual report spec path does not match the manifest"
        end
      end
      unless binding["spec_id"] == metadata.fetch("spec_id")
        raise InvalidComposition, "dual report spec binding uses a different spec id"
      end
      unless Array(binding["property_ids"]).sort == metadata.fetch("property_ids").sort
        raise InvalidComposition, "dual report spec binding uses different target properties"
      end
      unless binding["property_theorems"].eql?(metadata.fetch("property_theorems"))
        raise InvalidComposition, "dual report spec binding uses different theorem targets"
      end
      unless binding["input_domain_sha256"] == metadata.fetch("input_domain_sha256")
        raise InvalidComposition, "dual report spec binding uses a different input domain"
      end
    end

    def validate_timestamps!(execution, id)
      started = Time.iso8601(execution["started_at"].to_s)
      finished = Time.iso8601(execution["finished_at"].to_s)
      raise InvalidComposition, "dual-path #{id} finished before it started" if finished < started
    rescue ArgumentError
      raise InvalidComposition, "dual-path #{id} has invalid execution timestamps"
    end

    def validate_execution_results!(spec, path_id, result, selected)
      results = result["results"]
      selected_ids = selected.map { |vector| vector.fetch("id") }
      unless results.is_a?(Array) && !selected_ids.empty? && selected_ids.uniq == selected_ids &&
             results.all? { |row| row.is_a?(Hash) } && results.map { |row| row["id"] } == selected_ids
        raise InvalidComposition, "dual-path #{path_id} did not report exactly its selected vectors"
      end
      selected.each do |vector|
        row = results.find { |candidate| candidate["id"] == vector["id"] }
        if vector["precondition"]
          expected = vector.dig("precondition", "error").to_s
          actual = row["error"].to_s
          unless !actual.empty? && (expected.empty? || actual == expected) && !row.key?("value")
            raise InvalidComposition, "dual-path #{path_id} did not observe the declared precondition failure for #{vector['id']}"
          end
        else
          raise InvalidComposition, "dual-path #{path_id} failed vector #{vector['id']}: #{row['error']}" if row["error"]
          unless row.key?("value") && vector.key?("expected") && row["value"].eql?(vector["expected"])
            raise InvalidComposition,
                  "dual-path #{path_id} vector #{vector['id']} expected #{vector['expected'].inspect}, got #{row['value'].inspect}"
          end
        end
      end
    end

    def cross_check_results!(spec, results_by_path)
      spec.fetch("vectors").each do |vector|
        next if vector["precondition"]

        values = PATH_IDS.map do |id|
          row = results_by_path.fetch(id).find { |candidate| candidate["id"] == vector["id"] }
          row && row["value"]
        end
        unless values.uniq.length == 1
          raise InvalidComposition, "the two paths disagree on vector #{vector['id']}"
        end
      end
    end

    def selected_vectors(spec, path_id)
      spec.fetch("vectors").select do |vector|
        precondition = vector["precondition"]
        precondition.nil? || precondition.fetch("path") == path_id
      end
    end

    def metadata_artifact_digest(entry, root)
      absolute = resolve_inside(root, entry.fetch("path"))
      digest_file(absolute)
    end

    def repository_commit(root)
      commit, _stderr, status = Open3.capture3("git", "rev-parse", "HEAD", chdir: root)
      status.success? ? commit.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def compare_reexecution!(reported, fresh)
      unless reported.fetch("repository") == fresh.fetch("repository")
        raise InvalidComposition, "trusted re-execution used a different commit"
      end
      unless reported.fetch("dependencies") == fresh.fetch("dependencies")
        raise InvalidComposition, "trusted re-execution used different dependency versions"
      end
      PATH_IDS.each do |id|
        reported_path = reported.fetch("paths").fetch(id)
        fresh_path = fresh.fetch("paths").fetch(id)
        reported_execution = reported_path.fetch("execution")
        fresh_execution = fresh_path.fetch("execution")
        if reported_execution["run_id"] == fresh_execution["run_id"]
          raise InvalidComposition, "trusted re-execution reused the reported run id for #{id}"
        end
        unless reported_execution.fetch("command") == fresh_execution.fetch("command")
          raise InvalidComposition, "trusted re-execution command differs for #{id}"
        end
        unless reported_path.fetch("results") == fresh_path.fetch("results")
          raise InvalidComposition, "trusted re-execution produced different results for #{id}"
        end
        %w[sha256 file_sha256].each do |key|
          unless reported_execution.dig("spec", key) == fresh_execution.dig("spec", key)
            raise InvalidComposition, "trusted re-execution was bound to a different spec for #{id}"
          end
        end
        unless reported_execution.dig("implementation", "sha256") == fresh_execution.dig("implementation", "sha256") &&
               reported_execution.dig("harness", "sha256") == fresh_execution.dig("harness", "sha256")
          raise InvalidComposition, "trusted re-execution saw a different artifact or harness for #{id}"
        end
        unless reported_execution["results_sha256"] == fresh_execution["results_sha256"] &&
               reported_execution["output_sha256"] == fresh_execution["output_sha256"]
          raise InvalidComposition, "trusted re-execution output hash differs for #{id}"
        end
        unless reported_execution.dig("lean_check", "sha256") == fresh_execution.dig("lean_check", "sha256")
          raise InvalidComposition, "trusted re-execution Lean result differs for #{id}"
        end
      end
    end

    def render_markdown(report)
      lines = [
        "# Proof Composition Manifest: #{report.dig('claim', 'id')}",
        "",
        "- **Status**: `#{report.fetch('status')}`",
        "- **Claim**: #{report.dig('claim', 'property')}",
        "- **Scope**: #{report.dig('claim', 'scope')}",
        "- **Proof origin**: `#{report.dig('claim', 'proof_origin')}`",
        "- **Real Ruby correspondence**: `#{report.dig('claim', 'real_ruby_correspondence', 'kind')}`",
        "- **Whole-program equivalence claimed**: #{report.dig('claim', 'new_whole_program_equivalence') == true}",
        "- **Dependency gate**: `#{report.dig('dependencies', 'gate')}`",
        "",
        "## Layers",
        "",
        "| Layer | Trust | Status | Artifacts |",
        "|---|---|---|---|"
      ]
      report.fetch("layers").each do |layer|
        lines << "| #{layer.fetch('id')} | `#{layer.fetch('trust')}` | `#{layer.fetch('status')}` | #{layer.fetch('artifacts').length} |"
      end
      lines.concat(["", "## Kernel link segments", "", "| Link | Theorem | Status | Preserves |", "|---|---|---|---|"])
      report.fetch("links").each do |link|
        lines << "| #{link.fetch('id')} | `#{link['theorem'] || 'boundary'}` | `#{link.fetch('status')}` | #{Array(link['preserves']).join(', ')} |"
      end
      lines.concat(["", "## Theorem bindings", "", "| Theorem | Axioms | Witnesses |", "|---|---|---|"])
      report.fetch("theorem_bindings").each_value do |binding|
        lines << "| `#{binding.fetch('theorem')}` | #{binding.fetch('axioms').join(', ')} | #{binding['input_domain'] ? binding['input_domain'].fetch('witnesses').length : 0} |"
      end
      lines.concat(["", "## Dependencies", ""])
      report.fetch("dependencies").fetch("issues").each do |row|
        lines << "- ##{row.fetch('id')}: `#{row.fetch('status')}` fail_closed=`#{row.fetch('fail_closed')}` — #{row.fetch('effect')}"
      end
      lines.concat(["", "## Unsupported / unverifiable boundaries", ""])
      report.fetch("unsupported").each do |entry|
        lines << "- `#{entry.fetch('status')}` #{entry.fetch('construct')}: #{entry.fetch('reason')}"
      end
      report.fetch("boundaries").reject { |row| row.fetch("kind") == "tested" }.each do |entry|
        lines << "- `#{entry.fetch('kind')}` #{entry.fetch('id')}: #{entry.fetch('text')}"
      end
      lines.concat(["", "## Comprehension", "", "- Status: `#{report.dig('comprehension', 'status')}`",
                    "- #{report.dig('comprehension', 'reason')}", ""])
      lines.join("\n")
    end
  end
end
