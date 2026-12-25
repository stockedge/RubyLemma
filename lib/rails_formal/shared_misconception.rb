# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"
require_relative "verification_portfolio"
require_relative "policy_certificate"

module RailsFormal
  # AXON-03: detect misconceptions shared by specification, implementation,
  # proof, and observation configuration using independently fixed expectations
  # and the #38 mutation generation / execution / classification machinery.
  #
  # The verifier never trusts a self-declared status. It checks provenance
  # independence, runs the real baseline methods, applies each mutation through
  # `VerificationPortfolio::MutationRunner`, validates equivalence evidence
  # against the Lean kernel, and keeps detected / undetected / equivalent /
  # undecided / not_run separate.
  module SharedMisconception
    VP = VerificationPortfolio
    PC = PolicyCertificate

    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    SCHEMA_VERSION = 1
    PLAN_KIND = "axon03_shared_misconception_plan"
    REPORT_KIND = "rails_formal_axon_03_g1_evidence"
    EXPECTATION_KIND = "axon03_independent_expectations"
    STATUSES = %w[detected undetected equivalent undecided not_run].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    EQUIVALENCE_BASES = %w[lean_proof exhaustive_check reviewed_argument].freeze
    ALLOWED_EQUIVALENCE_THEOREMS = %w[
      Rails.SharedMisconception.evalPredicate_and_comm
      Rails.SharedMisconception.evalPredicate_or_comm
      Rails.SharedMisconception.same_predicate_same_eval
    ].freeze
    LEAN_TIMEOUT_SECONDS = Integer(ENV.fetch("LEAN_TIMEOUT_SECONDS", "180"))
    REQUIRED_REPORT_FIELDS = %w[
      issue_id criterion_id task_id feature_id language profile commit
      commands tool_versions input_artifact_hashes output_artifact_hashes
      proof_name_and_type axioms assumptions TCB test_counts
      native_observations counterexamples status reason
    ].freeze

    LEAN_THEOREMS = {
      "Rails.SharedMisconception.same_tenant_admin_allowed" =>
        "Rails.SharedMisconception.normativeAllowed ⟨.admin, \"tenant-a\"⟩ ⟨\"tenant-a\"⟩ = true",
      "Rails.SharedMisconception.different_tenant_admin_denied" =>
        "Rails.SharedMisconception.normativeAllowed ⟨.admin, \"tenant-a\"⟩ ⟨\"tenant-b\"⟩ = false",
      "Rails.SharedMisconception.regular_user_same_tenant_denied" =>
        "Rails.SharedMisconception.normativeAllowed ⟨.member, \"tenant-a\"⟩ ⟨\"tenant-a\"⟩ = false",
      "Rails.SharedMisconception.shared_tenant_removal_misconception" =>
        "tenantBlindAllowed agrees with itself everywhere, differs from normativeAllowed for a different-tenant admin, and at that input is true while normativeAllowed is false",
      "Rails.SharedMisconception.decision_only_hides_denial_write" =>
        "at the denied different-tenant admin input, decisionOnly (denialWriteBug ...) = decisionOnly (normativeService ...) and their writes differ",
      "Rails.SharedMisconception.contradictory_precondition_vacuous" =>
        "(goal : Bool) : implicationObligation false goal = true ∧ preconditionSatisfiable false = false",
      "Rails.SharedMisconception.observation_target_deletion_detected" =>
        "decisionOnlyObservations ≠ requiredObservations",
      "Rails.SharedMisconception.same_predicate_same_eval" =>
        "(left right : Predicate) (h : left = right) (env : String → Bool) : evalPredicate env left = evalPredicate env right",
      "Rails.SharedMisconception.evalPredicate_and_comm" =>
        "(env : String → Bool) (left right : Predicate) : evalPredicate env (.and left right) = evalPredicate env (.and right left)"
    }.freeze

    class Error < StandardError; end

    module_function

    def canonical_value(value)
      case value
      when Hash then value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_value(value[key])] }
      when Array then value.map { |item| canonical_value(item) }
      else value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def digest_json(value)
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def file_sha256(path)
      Digest::SHA256.file(path).hexdigest
    end

    def relative_repository_path(root, absolute)
      File.expand_path(absolute).sub("#{root}/", "").tr("\\", "/")
    end

    def repository_file!(root, relative, label)
      raise Error, "#{label} must be a relative repository path" unless relative.is_a?(String) && !relative.empty?
      raise Error, "#{label} is absolute: #{relative}" if PathnameLike.absolute?(relative)

      absolute = File.expand_path(relative, root)
      raise Error, "#{label} is outside the repository: #{relative}" unless absolute.start_with?("#{root}/") || absolute == root
      raise Error, "#{label} does not exist: #{relative}" unless File.file?(absolute)

      absolute
    end

    module PathnameLike
      module_function

      def absolute?(path)
        path.start_with?("/") || path.match?(/\A[A-Za-z]:[\\\/]/)
      end
    end

    # ---- Plan / expectation validation ------------------------------------------------

    def load_json(path, label)
      raise Error, "#{label} file not found: #{path}" unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise Error, "invalid #{label} JSON: #{error.message}"
    end

    def validate_plan_shape!(plan)
      raise Error, "plan must be an object" unless plan.is_a?(Hash)
      raise Error, "plan kind must be #{PLAN_KIND}" unless plan["kind"] == PLAN_KIND
      raise Error, "plan schema_version must be 1" unless plan["schema_version"] == 1
      required = %w[
        issue_id task_id feature_id criteria seed language profile fixture_root
        expectation proof_config spec implementation required_observations
        dependencies methods mutants
      ]
      missing = required - plan.keys
      raise Error, "plan is missing #{missing.join(', ')}" unless missing.empty?
      raise Error, "issue_id must be 208" unless plan["issue_id"] == 208
      raise Error, "task_id must be AXON-03" unless plan["task_id"] == "AXON-03"
      raise Error, "feature_id must be AXON-03" unless plan["feature_id"] == "AXON-03"
      observations = plan["required_observations"]
      unless observations.is_a?(Array) && !observations.empty? &&
             observations.all? { |item| item.is_a?(String) && !item.empty? } &&
             observations.uniq.length == observations.length
        raise Error, "required_observations must be a nonempty unique string array"
      end
      raise Error, "methods must be a nonempty object" unless plan["methods"].is_a?(Hash) && !plan["methods"].empty?
      raise Error, "mutants must be a nonempty array" unless plan["mutants"].is_a?(Array) && !plan["mutants"].empty?
      ids = plan["mutants"].map { |mutant| mutant["id"] }
      unless ids.all? { |id| id.is_a?(String) && !id.strip.empty? } && ids.uniq == ids
        raise Error, "plan mutant ids must be unique nonempty strings"
      end
      true
    end

    def load_expectation(root, plan, input_hashes, blockers)
      entry = plan.fetch("expectation")
      rel = entry.fetch("path")
      input_hashes[rel] = record_hash!(root, rel, input_hashes, "expectation", blockers)
      abs = repository_file!(root, rel, "expectation")
      actual = file_sha256(abs)
      blockers << "expectation digest mismatch for #{rel}" if entry["sha256"] && entry["sha256"] != actual
      document = load_json(abs, "expectation")
      unless document["kind"] == EXPECTATION_KIND
        blockers << "expectation kind is not #{EXPECTATION_KIND}"
      end
      unless document["fixed_before_spec_generation"] == true
        blockers << "expectation was not recorded as fixed before spec generation"
      end
      origin = document["origin"]
      unless origin.is_a?(Hash) && origin["kind"].to_s != "" && origin["generator_id"].to_s != ""
        blockers << "expectation origin/generator is missing"
      end
      cases = document["cases"]
      unless cases.is_a?(Array) && !cases.empty?
        blockers << "expectation has no cases"
        cases = []
      end
      required_observations = plan.fetch("required_observations")
      by_id = {}
      cases.each do |row|
        id = row["id"]
        blockers << "expectation case id is missing or duplicate" if id.to_s.empty? || by_id.key?(id)
        by_id[id] = row
        expected = row["expected"]
        unless expected.is_a?(Hash) && (required_observations - expected.keys).empty?
          blockers << "expectation case #{id.inspect} does not record all required observations"
        end
        unless row["input"].is_a?(Hash)
          blockers << "expectation case #{id.inspect} has no input object"
        end
      end
      if Array(document["required_observations"]).sort != required_observations.sort
        blockers << "expectation required_observations differ from plan"
      end
      {
        "path" => rel, "abs" => abs, "sha256" => actual, "document" => document,
        "cases" => cases, "by_id" => by_id, "origin" => origin || {}
      }
    rescue Error => error
      blockers << error.message
      { "path" => entry.to_s, "abs" => nil, "sha256" => nil, "document" => {},
        "cases" => [], "by_id" => {}, "origin" => {} }
    end

    def record_hash!(root, relative, input_hashes, label, blockers)
      abs = repository_file!(root, relative, label)
      digest = file_sha256(abs)
      input_hashes[relative] ||= digest
      digest
    rescue Error => error
      blockers << error.message
      nil
    end

    # ---- C1 dependency graph and independence -----------------------------------------

    def dependency_graph(root, plan)
      nodes = plan.fetch("dependencies")
      raise Error, "dependencies must be a nonempty array" unless nodes.is_a?(Array) && !nodes.empty?

      by_id = {}
      normalized = nodes.map do |node|
        raise Error, "dependency node must be an object" unless node.is_a?(Hash)
        id = node["id"]
        raise Error, "dependency node id is missing" if id.to_s.empty?
        raise Error, "duplicate dependency node #{id.inspect}" if by_id.key?(id)
        %w[kind version origin generator_id].each do |key|
          raise Error, "dependency node #{id} is missing #{key}" if node[key].to_s.empty?
        end

        paths = if node["paths"].is_a?(Array)
          node["paths"]
        elsif node["path"]
          [node["path"]]
        else
          []
        end
        raise Error, "dependency node #{id} has no path" if paths.empty?

        hashes = paths.each_with_index.map do |path, index|
          abs = repository_file!(root, path, "dependency #{id}")
          actual = file_sha256(abs)
          declared = if index.zero?
            node["sha256"]
          elsif index == 1
            node["secondary_sha256"]
          end
          if declared && declared != actual
            raise Error, "dependency #{id} digest mismatch for #{path}"
          end
          { "path" => path, "sha256" => actual }
        end
        derived = Array(node["derived_from"])
        unless derived.all? { |dep| dep.is_a?(String) && !dep.empty? }
          raise Error, "dependency #{id} derived_from must contain strings"
        end
        by_id[id] = {
          "id" => id, "kind" => node["kind"], "version" => node["version"],
          "origin" => node["origin"], "generator_id" => node["generator_id"],
          "paths" => paths, "artifact_hashes" => hashes,
          "derived_from" => derived, "fixed_before_spec" => node["fixed_before_spec"] == true,
          "authoring_order" => node["authoring_order"]
        }
      end

      by_id.each do |id, node|
        node["derived_from"].each do |dep|
          raise Error, "dependency #{id} references unknown #{dep.inspect}" unless by_id.key?(dep)
        end
      end
      detect_cycles!(by_id)

      expectation_node = by_id.values.find { |node| node["kind"] == "expectation" }
      raise Error, "dependency graph has no expectation node" unless expectation_node

      forbidden_nodes = by_id.values.select do |node|
        %w[specification implementation proof].include?(node["kind"])
      end
      forbidden_ids = forbidden_nodes.map { |node| node["id"] }
      ancestors = transitive_ancestors(by_id, expectation_node["id"])
      ancestor_overlap = ancestors & forbidden_ids
      shared_generators = forbidden_nodes.select do |node|
        node["generator_id"] == expectation_node["generator_id"]
      end.map { |node| node["id"] }
      spec_node = by_id.values.find { |node| node["kind"] == "specification" }
      ordering_ok = expectation_node["fixed_before_spec"] &&
                    spec_node && spec_node["authoring_order"].is_a?(Integer) &&
                    expectation_node["authoring_order"].is_a?(Integer) &&
                    expectation_node["authoring_order"] < spec_node["authoring_order"]
      reasons = []
      reasons << "expectation is derived from forbidden artifacts: #{ancestor_overlap.sort.join(', ')}" unless ancestor_overlap.empty?
      reasons << "expectation shares a generator with: #{shared_generators.sort.join(', ')}" unless shared_generators.empty?
      reasons << "expectation is not ordered/fixed before specification" unless ordering_ok
      independent = reasons.empty?

      edges = by_id.values.flat_map do |node|
        node["derived_from"].map { |dep| { "from" => dep, "to" => node["id"], "relation" => "derived_from" } }
      end
      {
        "nodes" => normalized.map do |node|
          by_id.fetch(node["id"])
        end,
        "edges" => edges,
        "expectation_independence" => {
          "expectation_id" => expectation_node["id"],
          "independent" => independent,
          "derived_from" => expectation_node["derived_from"],
          "transitive_ancestors" => ancestors.sort,
          "forbidden_ancestors_found" => ancestor_overlap.sort,
          "shared_generators_with_spec_impl_proof" => shared_generators.sort,
          "fixed_before_spec" => expectation_node["fixed_before_spec"],
          "expectation_authoring_order" => expectation_node["authoring_order"],
          "spec_authoring_order" => spec_node && spec_node["authoring_order"],
          "reasons" => reasons,
          "reason" => independent ? "expectation derives only from the independently fixed normative requirement, uses a distinct generator, and precedes the specification" : reasons.join("; ")
        },
        "spec_implementation_proof_chain" => by_id.values.select do |node|
          %w[specification implementation proof].include?(node["kind"])
        end.map do |node|
          {
            "id" => node["id"], "kind" => node["kind"], "version" => node["version"],
            "derived_from" => node["derived_from"], "artifact_hashes" => node["artifact_hashes"]
          }
        end
      }
    end

    def transitive_ancestors(by_id, id)
      seen = {}
      stack = by_id.fetch(id).fetch("derived_from").dup
      until stack.empty?
        current = stack.pop
        next if seen[current]

        seen[current] = true
        stack.concat(by_id.fetch(current).fetch("derived_from"))
      end
      seen.keys
    end

    def detect_cycles!(by_id)
      state = {}
      visit = lambda do |id|
        return if state[id] == :done
        raise Error, "dependency cycle involving #{id}" if state[id] == :visiting

        state[id] = :visiting
        by_id.fetch(id).fetch("derived_from").each { |dep| visit.call(dep) }
        state[id] = :done
      end
      by_id.each_key { |id| visit.call(id) }
    end

    # ---- Boolean predicate parser / canonicalizer -------------------------------------

    def tokenize_predicate(text)
      tokens = []
      pos = 0
      while pos < text.length
        match = /\A\s*(==|!=|&&|\|\||[()!]|[A-Za-z_][A-Za-z0-9_]*|true|false)\s*/.match(text[pos..])
        raise Error, "unsupported predicate syntax near #{text[pos, 20].inspect}" unless match

        tokens << match[1]
        pos += match.end(0)
      end
      tokens
    end

    def parse_predicate(text)
      raise Error, "predicate must be a nonempty string" unless text.is_a?(String) && !text.strip.empty?

      tokens = tokenize_predicate(text)
      ast, pos = parse_predicate_or(tokens, 0)
      raise Error, "unexpected token #{tokens[pos].inspect} in predicate #{text.inspect}" unless pos == tokens.length

      ast
    end

    def keyword?(token, word)
      token == word || (word == "and" && token == "&&") || (word == "or" && token == "||") ||
        (word == "not" && token == "!")
    end

    def parse_predicate_or(tokens, pos)
      left, pos = parse_predicate_and(tokens, pos)
      while pos < tokens.length && keyword?(tokens[pos], "or")
        right, pos = parse_predicate_and(tokens, pos + 1)
        left = { "kind" => "or", "left" => left, "right" => right }
      end
      [left, pos]
    end

    def parse_predicate_and(tokens, pos)
      left, pos = parse_predicate_unary(tokens, pos)
      while pos < tokens.length && keyword?(tokens[pos], "and")
        right, pos = parse_predicate_unary(tokens, pos + 1)
        left = { "kind" => "and", "left" => left, "right" => right }
      end
      [left, pos]
    end

    def parse_predicate_unary(tokens, pos)
      if pos < tokens.length && keyword?(tokens[pos], "not")
        operand, pos = parse_predicate_unary(tokens, pos + 1)
        return [{ "kind" => "not", "operand" => operand }, pos]
      end
      parse_predicate_primary(tokens, pos)
    end

    def parse_predicate_primary(tokens, pos)
      token = tokens[pos]
      raise Error, "unexpected end of predicate" if token.nil?

      if token == "("
        ast, pos = parse_predicate_or(tokens, pos + 1)
        raise Error, "missing closing parenthesis in predicate" unless tokens[pos] == ")"

        return [ast, pos + 1]
      end
      return [{ "kind" => "const", "value" => true }, pos + 1] if token == "true"
      return [{ "kind" => "const", "value" => false }, pos + 1] if token == "false"
      unless token.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
        raise Error, "unexpected predicate token #{token.inspect}"
      end

      next_token = tokens[pos + 1]
      if next_token == "==" || next_token == "!="
        right = tokens[pos + 2]
        unless right&.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
          raise Error, "comparison right operand missing in predicate"
        end
        return [{ "kind" => "cmp", "op" => next_token, "left" => token, "right" => right }, pos + 3]
      end
      [{ "kind" => "atom", "name" => token }, pos + 1]
    end

    def atom_key(node)
      case node.fetch("kind")
      when "atom" then node.fetch("name")
      when "cmp" then "#{node.fetch('left')} #{node.fetch('op')} #{node.fetch('right')}"
      else raise Error, "not an atom: #{node['kind'].inspect}"
      end
    end

    def predicate_atom_keys(node)
      case node.fetch("kind")
      when "atom", "cmp" then [atom_key(node)]
      when "const" then []
      when "not" then predicate_atom_keys(node.fetch("operand"))
      when "and", "or"
        (predicate_atom_keys(node.fetch("left")) + predicate_atom_keys(node.fetch("right"))).uniq.sort
      else raise Error, "unknown predicate node #{node['kind'].inspect}"
      end
    end

    def eval_predicate(node, env)
      case node.fetch("kind")
      when "atom", "cmp" then env.fetch(atom_key(node)) { raise Error, "missing atom #{atom_key(node)}" }
      when "const" then node.fetch("value")
      when "not" then !eval_predicate(node.fetch("operand"), env)
      when "and" then eval_predicate(node.fetch("left"), env) && eval_predicate(node.fetch("right"), env)
      when "or" then eval_predicate(node.fetch("left"), env) || eval_predicate(node.fetch("right"), env)
      else raise Error, "unknown predicate node #{node['kind'].inspect}"
      end
    end

    def canonical_predicate(node)
      case node.fetch("kind")
      when "atom"
        { "kind" => "atom", "name" => node.fetch("name") }
      when "cmp"
        { "kind" => "cmp", "op" => node.fetch("op"),
          "left" => node.fetch("left"), "right" => node.fetch("right") }
      when "const"
        { "kind" => "const", "value" => node.fetch("value") }
      when "not"
        inner = canonical_predicate(node.fetch("operand"))
        if inner.fetch("kind") == "const"
          { "kind" => "const", "value" => !inner.fetch("value") }
        elsif inner.fetch("kind") == "not"
          inner.fetch("operand")
        else
          { "kind" => "not", "operand" => inner }
        end
      when "and", "or"
        kind = node.fetch("kind")
        operands = flatten_predicate(kind, canonical_predicate(node.fetch("left"))) +
                   flatten_predicate(kind, canonical_predicate(node.fetch("right")))
        if kind == "and"
          return { "kind" => "const", "value" => false } if operands.any? { |item| item["kind"] == "const" && item["value"] == false }
          operands = operands.reject { |item| item["kind"] == "const" && item["value"] == true }
        else
          return { "kind" => "const", "value" => true } if operands.any? { |item| item["kind"] == "const" && item["value"] == true }
          operands = operands.reject { |item| item["kind"] == "const" && item["value"] == false }
        end
        unique = operands.sort_by { |item| canonical_json(item) }.uniq { |item| canonical_json(item) }
        return { "kind" => "const", "value" => kind == "and" } if unique.empty?

        unique.reduce do |left, right|
          { "kind" => kind, "left" => left, "right" => right }
        end
      else
        raise Error, "unknown predicate node #{node['kind'].inspect}"
      end
    end

    def flatten_predicate(kind, node)
      if node.fetch("kind") == kind
        flatten_predicate(kind, node.fetch("left")) + flatten_predicate(kind, node.fetch("right"))
      else
        [node]
      end
    end

    def precondition_analysis(ast)
      keys = predicate_atom_keys(ast)
      raise Error, "precondition has too many atoms to enumerate" if keys.length > 16

      satisfying = []
      (0...(2**keys.length)).each do |bits|
        env = keys.each_with_index.to_h { |key, index| [key, ((bits >> index) & 1) == 1] }
        satisfying << env if eval_predicate(ast, env)
      end
      {
        "atoms" => keys,
        "assignments_checked" => 2**keys.length,
        "satisfying_assignments" => satisfying.length,
        "satisfiable" => !satisfying.empty?,
        "witness" => satisfying.first
      }
    end

    def differing_assignment(left, right)
      keys = (predicate_atom_keys(left) + predicate_atom_keys(right)).uniq.sort
      raise Error, "predicate has too many atoms to enumerate" if keys.length > 16

      (0...(2**keys.length)).each do |bits|
        env = keys.each_with_index.to_h { |key, index| [key, ((bits >> index) & 1) == 1] }
        lv = eval_predicate(left, env)
        rv = eval_predicate(right, env)
        return { "assignment" => env, "spec" => lv, "implementation" => rv } if lv != rv
      end
      nil
    end

    def extract_implementation_predicate(source)
      match = source.match(/def self\.eval_expression\([^)]*\)\s*\r?\n\s*(.+?)\s*\r?\n\s*end/m)
      raise Error, "implementation predicate method eval_expression was not found" unless match

      match[1].strip
    end

    # ---- Proof orchestration (used by tools/axon03_proof_oracle.rb) -------------------

    def proof_check(root, plan)
      proof_rel = plan.dig("proof_config", "path")
      proof_abs = repository_file!(root, proof_rel, "proof config")
      proof_config = load_json(proof_abs, "proof config")
      unless proof_config["kind"] == "axon03_spec_implementation_proof_config"
        raise Error, "proof config kind mismatch"
      end

      spec_rel = proof_config.fetch("spec_path")
      spec_abs = repository_file!(root, spec_rel, "specification")
      spec_document = load_json(spec_abs, "specification")
      spec_expression = spec_document.fetch("expression")

      impl_rel = proof_config.fetch("implementation_path")
      impl_abs = repository_file!(root, impl_rel, "implementation")
      impl_expression = extract_implementation_predicate(File.read(impl_abs, encoding: "utf-8"))

      spec_ast = canonical_predicate(parse_predicate(spec_expression))
      impl_ast = canonical_predicate(parse_predicate(impl_expression))
      precondition_text = proof_config.fetch("precondition")
      precondition_ast = parse_predicate(precondition_text)
      precondition = precondition_analysis(precondition_ast)

      required = Array(plan["required_observations"])
      configured = Array(proof_config["observations"])
      missing = required - configured
      failures = []
      checks = []

      checks << "precondition_satisfiable"
      unless precondition.fetch("satisfiable")
        failures << {
          "violation" => "unsatisfiable_precondition",
          "args" => {
            "precondition" => precondition_text,
            "atoms" => precondition.fetch("atoms"),
            "assignments_checked" => precondition.fetch("assignments_checked"),
            "satisfying_assignments" => precondition.fetch("satisfying_assignments")
          },
          "result" => precondition.fetch("satisfying_assignments"),
          "expected" => "at least one satisfying assignment",
          "reproduced" => true,
          "shrink" => {
            "minimality" => "exhaustive_boolean_atom_enumeration",
            "stop_reason" => "all_assignments_checked",
            "strictly_decreasing" => true
          }
        }
      end

      checks << "observations_complete"
      unless missing.empty?
        failures << {
          "violation" => "observation_target_dropped",
          "args" => {
            "required_observations" => required,
            "configured_observations" => configured,
            "missing_observations" => missing
          },
          "result" => configured,
          "expected" => required,
          "reproduced" => true,
          "shrink" => {
            "minimality" => "first_missing_required_observation",
            "stop_reason" => "required_set_mismatch",
            "strictly_decreasing" => true
          }
        }
      end

      checks << "spec_impl_equivalence"
      unless canonical_json(spec_ast) == canonical_json(impl_ast)
        witness = differing_assignment(spec_ast, impl_ast)
        failures << {
          "violation" => "spec_implementation_mismatch",
          "args" => {
            "spec_expression" => spec_expression,
            "implementation_expression" => impl_expression,
            "canonical_spec" => spec_ast,
            "canonical_implementation" => impl_ast,
            "witness_assignment" => witness && witness.fetch("assignment"),
            "witness_spec" => witness && witness.fetch("spec"),
            "witness_implementation" => witness && witness.fetch("implementation")
          },
          "result" => impl_ast,
          "expected" => spec_ast,
          "reproduced" => true,
          "shrink" => {
            "minimality" => "first_lexicographic_boolean_assignment",
            "stop_reason" => "differing_assignment_found",
            "strictly_decreasing" => true
          }
        }
      end

      document = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "axon03_proof_check",
        "status" => failures.empty? ? "passed" : "failed",
        "tested" => checks.length,
        "checks" => checks,
        "precondition" => {
          "expression" => precondition_text,
          "atoms" => precondition.fetch("atoms"),
          "assignments_checked" => precondition.fetch("assignments_checked"),
          "satisfying_assignments" => precondition.fetch("satisfying_assignments"),
          "satisfiable" => precondition.fetch("satisfiable")
        },
        "observations" => {
          "required" => required,
          "configured" => configured,
          "missing" => missing
        },
        "canonical_spec" => spec_ast,
        "canonical_implementation" => impl_ast,
        "spec_implementation_equal" => canonical_json(spec_ast) == canonical_json(impl_ast),
        "theorem_refs" => [
          "Rails.SharedMisconception.same_predicate_same_eval",
          "Rails.SharedMisconception.evalPredicate_and_comm",
          "Rails.SharedMisconception.evalPredicate_or_comm"
        ],
        "failures" => failures
      }
      document.merge("status" => failures.empty? ? "passed" : "failed")
    rescue Error => error
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "axon03_proof_check",
        "status" => "invalid",
        "tested" => 0,
        "reason" => error.message,
        "failures" => []
      }
    end

    # ---- Command execution / Lean kernel audit ----------------------------------------

    def run_command(root, argv, timeout_seconds)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = (+"")
      stderr = (+"")
      status = nil
      timed_out = false
      Open3.popen3(*argv, chdir: root) do |stdin, out, err, wait|
        stdin.close
        readers = [Thread.new { stdout << out.read }, Thread.new { stderr << err.read }]
        readers.each { |reader| reader.report_on_exception = false }
        begin
          Timeout.timeout(timeout_seconds) do
            status = wait.value.exitstatus
            readers.each(&:join)
          end
        rescue Timeout::Error
          timed_out = true
          begin
            if Gem.win_platform?
              system("taskkill", "/PID", wait.pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
            else
              Process.kill("KILL", wait.pid)
            end
          rescue StandardError
            nil
          end
          readers.each { |reader| reader.join(1); reader.kill if reader.alive?; reader.join }
        ensure
          [out, err].each { |stream| stream.close unless stream.closed? }
        end
      end
      duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
      stdout = stdout.dup.force_encoding(Encoding::UTF_8).scrub
      stderr = stderr.dup.force_encoding(Encoding::UTF_8).scrub
      {
        "command" => argv,
        "exit_status" => status,
        "timed_out" => timed_out,
        "duration_seconds" => duration.round(3),
        "stdout" => stdout,
        "stderr" => stderr,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "success" => !timed_out && status.to_i.zero?
      }
    rescue Errno::ENOENT, Errno::EACCES, SystemCallError => error
      {
        "command" => argv, "exit_status" => nil, "timed_out" => false,
        "duration_seconds" => 0.0, "stdout" => "", "stderr" => error.message,
        "stdout_sha256" => Digest::SHA256.hexdigest(""), "stderr_sha256" => Digest::SHA256.hexdigest(error.message),
        "success" => false, "spawn_error" => true
      }
    end

    def command_record(role, result, expected)
      {
        "role" => role,
        "command" => result.fetch("command"),
        "exit_code" => result["exit_status"],
        "timed_out" => result["timed_out"],
        "duration_seconds" => result["duration_seconds"],
        "stdout_sha256" => result["stdout_sha256"],
        "stderr_sha256" => result["stderr_sha256"],
        "expected" => expected,
        "observed" => result.fetch("success") ? "exit 0" : "exit #{result['exit_status'].inspect} timed_out=#{result['timed_out']}"
      }
    end

    def parse_minitest_summary(text)
      match = text.match(/(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?/)
      return nil unless match

      {
        "runs" => match[1].to_i, "assertions" => match[2].to_i,
        "failures" => match[3].to_i, "errors" => match[4].to_i, "skips" => match[5].to_i
      }
    end

    def parse_minitest_failures(text)
      failures = []
      text.scan(/(\d+)\) Failure:\n([^\n]+?) \[([^\]]+)\]:\n(.*?)(?=\n\n|\n\d+ runs)/m) do |_index, test, location, detail|
        expected = detail[/^\s*Expected:\s*(.*)$/, 1].to_s.strip
        actual = detail[/^\s*Actual:\s*(.*)$/, 1].to_s.strip
        # Minitest's diff reporter (notably for Hash assertions) may omit the
        # Expected/Actual labels and emit a unified diff instead. Preserve the
        # concrete values so downstream witness extraction does not fabricate
        # an empty observation.
        if expected.empty? && actual.empty?
          diff = detail.match(/^@@[^\n]*\n-(.*)\n\+(.*)$/m)
          if diff
            expected = diff[1].strip
            actual = diff[2].strip
          end
        end
        failures << {
          "test" => test.strip, "location" => location.strip,
          "expected_text" => expected, "actual_text" => actual,
          "detail" => detail.strip
        }
      end
      failures
    end

    def parse_observation_hash(text)
      match = text.match(/\A\{(.*)\}\z/)
      return nil unless match

      allowed = match[1][/"allowed"\s*=>\s*(true|false)/, 1]
      writes = match[1][/"db_writes"\s*=>\s*(\d+)/, 1]
      return nil unless allowed && writes

      { "allowed" => allowed == "true", "db_writes" => writes.to_i }
    end

    def lean_check_theorems(root, theorem_names)
      names = theorem_names.uniq
      source = +"import Rails.SharedMisconception\n"
      names.each do |name|
        source << "#check #{name}\n"
        source << "#print axioms #{name}\n"
      end
      Dir.mktmpdir("axon03-lean-") do |directory|
        path = File.join(directory, "Check.lean")
        File.write(path, source, encoding: "utf-8")
        result = run_command(root, ["lake", "env", "lean", path], LEAN_TIMEOUT_SECONDS)
        if result["spawn_error"]
          return { "status" => "lean_unavailable", "reason" => result["stderr"], "theorems" => names }
        end
        unless result.fetch("success") && !result.fetch("stdout").match?(/error:/i) && !result.fetch("stderr").match?(/error:/i)
          return {
            "status" => "lean_error", "theorems" => names,
            "output" => (result.fetch("stdout") + result.fetch("stderr")).lines.first(20).join
          }
        end
        output = result.fetch("stdout") + "\n" + result.fetch("stderr")
        axioms_by_theorem = {}
        names.each do |name|
          closure = PC.axiom_closure(output, name)
          unless closure
            return { "status" => "lean_error", "reason" => "could not parse axiom closure for #{name}",
                     "output" => output.lines.first(20).join, "theorems" => names }
          end
          axioms_by_theorem[name] = closure
        end
        all = axioms_by_theorem.values.flatten.uniq.sort
        disallowed = all - STANDARD_AXIOMS
        unless disallowed.empty?
          return { "status" => "unsafe_axioms", "axioms" => all, "axioms_by_theorem" => axioms_by_theorem,
                   "theorems" => names }
        end
        if output.match?(/sorry/i)
          return { "status" => "sorry_detected", "theorems" => names }
        end
        return {
          "status" => "checked", "result" => true, "theorems" => names,
          "axioms" => all, "axioms_by_theorem" => axioms_by_theorem,
          "source_sha256" => Digest::SHA256.hexdigest(source)
        }
      end
    end

    def equivalence_evidence_check(root, mutant, lean_cache)
      evidence = mutant["equivalence"]
      return { "valid" => false, "reason" => "no_equivalence_evidence" } unless evidence.is_a?(Hash)
      unless mutant["equivalent"] == true
        return { "valid" => false, "reason" => "equivalence_claim_flag_missing" }
      end

      basis = evidence["basis"]
      unless EQUIVALENCE_BASES.include?(basis)
        return { "valid" => false, "reason" => "unsupported_equivalence_basis:#{basis.inspect}" }
      end
      return { "valid" => false, "reason" => "equivalence_not_reverified" } unless evidence["reverified"] == true

      artifact = evidence["artifact"]
      unless artifact.is_a?(Hash) && artifact["path"].is_a?(String) && artifact["sha256"].to_s.match?(HASH_PATTERN)
        return { "valid" => false, "reason" => "equivalence_artifact_missing" }
      end
      begin
        artifact_abs = repository_file!(root, artifact["path"], "equivalence artifact")
      rescue Error => error
        return { "valid" => false, "reason" => error.message }
      end
      actual_sha = file_sha256(artifact_abs)
      if actual_sha != artifact["sha256"]
        return { "valid" => false, "reason" => "equivalence_artifact_digest_mismatch" }
      end

      case basis
      when "lean_proof"
        theorem = evidence["theorem"].to_s
        unless ALLOWED_EQUIVALENCE_THEOREMS.include?(theorem)
          return { "valid" => false, "reason" => "equivalence_theorem_not_allowed:#{theorem}" }
        end
        unless lean_cache.key?(theorem)
          lean_cache[theorem] = lean_check_theorems(root, [theorem])
        end
        lean = lean_cache.fetch(theorem)
        unless lean["status"] == "checked"
          return { "valid" => false, "reason" => "equivalence_lean_#{lean['status']}", "lean" => lean }
        end
        return { "valid" => true, "basis" => basis, "theorem" => theorem,
                 "axioms" => lean["axioms"], "lean" => lean, "artifact_sha256" => actual_sha }
      when "reviewed_argument"
        unless evidence["reviewer"].to_s.strip != "" && evidence["rationale"].to_s.strip != ""
          return { "valid" => false, "reason" => "reviewed_argument_incomplete" }
        end
        return { "valid" => true, "basis" => basis, "artifact_sha256" => actual_sha }
      else
        unless evidence["checks"].is_a?(Array) && !evidence["checks"].empty? && evidence["domain"].is_a?(Hash)
          return { "valid" => false, "reason" => "exhaustive_check_incomplete" }
        end
        return { "valid" => true, "basis" => basis, "artifact_sha256" => actual_sha }
      end
    end

    # ---- Mutation resolution ----------------------------------------------------------

    def resolve_mutant(root, plan, mutant)
      edits = []
      generation_meta = nil
      if mutant["generation"]
        generation = mutant.fetch("generation")
        unless generation["generator"] == "RailsFormal::VerificationPortfolio::MutationGenerator"
          raise Error, "mutant #{mutant['id']} names an unknown generator"
        end
        target = generation.fetch("target")
        report = VP::MutationGenerator.new(root).generate(
          "seed" => generation.fetch("seed", plan["seed"]),
          "cohort" => mutant.fetch("cohort", "known_defect"),
          "targets" => [target],
          "allowed_missing_kinds" => VP::REQUIRED_MUTATION_KINDS
        )
        unless report["status"] == "complete"
          raise Error, "generator did not complete for #{mutant['id']}: #{report['rejected'].inspect}"
        end
        candidates = report.fetch("mutants").select { |item| item["operator"] == generation.fetch("operator") }
        unless candidates.length == 1
          raise Error, "generator produced #{candidates.length} candidates for #{mutant['id']}"
        end
        generated = candidates.first
        edits << {
          "file" => generated.fetch("file"),
          "from" => generated.fetch("from"),
          "to" => generated.fetch("to"),
          "occurrences" => generated.fetch("occurrences", 1)
        }
        generation_meta = {
          "generator" => generation["generator"],
          "seed" => report.fetch("seed"),
          "operator" => generated.fetch("operator"),
          "defect_class" => generated["defect_class"],
          "generated_mutant_id" => generated.fetch("id"),
          "target_sha256" => generated.fetch("target_sha256"),
          "generated_mutant_sha256" => generated.fetch("mutant_sha256"),
          "semantic_change" => generated["semantic_change"]
        }
      end
      Array(mutant["edit"]).map { |edit| edit }.each { |edit| edits << normalize_edit(edit) }
      Array(mutant["additional_edits"]).each { |edit| edits << normalize_edit(edit) }
      edits.concat(Array(mutant["edits"]).map { |edit| normalize_edit(edit) })
      raise Error, "mutant #{mutant['id']} has no edits" if edits.empty?

      files = edits.map { |edit| edit.fetch("file") }.uniq
      files.each { |file| repository_file!(root, file, "mutant #{mutant['id']} target") }
      {
        "id" => mutant.fetch("id"),
        "kind" => mutant.fetch("kind", "authorization"),
        "cohort" => mutant.fetch("cohort", "known_defect"),
        "defect_class" => mutant["defect_class"] || (generation_meta && generation_meta["defect_class"]),
        "edits" => edits,
        "representative_file" => files.first,
        "generation" => generation_meta,
        "equivalent" => mutant["equivalent"] == true,
        "equivalence" => mutant["equivalence"],
        "expectation" => mutant["expectation"],
        "not_run" => mutant["not_run"] == true,
        "audit_reason" => mutant["audit_reason"] || mutant.dig("expectation", "audit_reason")
      }
    end

    def normalize_edit(edit)
      raise Error, "mutant edit must be an object" unless edit.is_a?(Hash)
      %w[file from to].each do |key|
        value = edit[key]
        raise Error, "mutant edit #{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
      end
      {
        "file" => edit.fetch("file"), "from" => edit.fetch("from"), "to" => edit.fetch("to"),
        "occurrences" => edit.fetch("occurrences", 1)
      }
    end

    # ---- Verification -----------------------------------------------------------------

    def verify(root: REPOSITORY_ROOT, plan_path: nil, plan: nil, timeout_seconds: nil, now: Time.now.utc)
      root = File.expand_path(root)
      plan_abs = File.expand_path(plan_path || "test/fixtures/axon03/neutral_rails_authorization/plan.json", root)
      document = plan || load_json(plan_abs, "AXON-03 plan")
      validate_plan_shape!(document)
      blockers = []
      gaps = []
      input_hashes = {}

      input_hashes["test/fixtures/axon03/neutral_rails_authorization/plan.json"] =
        file_sha256(plan_abs) if File.file?(plan_abs)
      input_hashes["lib/rails_formal/shared_misconception.rb"] =
        file_sha256(File.join(root, "lib/rails_formal/shared_misconception.rb"))
      input_hashes["tools/axon03_proof_oracle.rb"] =
        file_sha256(File.join(root, "tools/axon03_proof_oracle.rb"))
      input_hashes["Rails/SharedMisconception.lean"] =
        file_sha256(File.join(root, "Rails/SharedMisconception.lean"))

      fixture_root = File.join(root, document.fetch("fixture_root"))
      Dir.glob(File.join(fixture_root, "**", "*")).sort.each do |absolute|
        next unless File.file?(absolute)

        relative = relative_repository_path(root, absolute)
        input_hashes[relative] ||= file_sha256(absolute)
      end

      expectation = load_expectation(root, document, input_hashes, blockers)
      proof_rel = document.dig("proof_config", "path")
      record_hash!(root, proof_rel, input_hashes, "proof config", blockers)

      %w[spec implementation].each do |section|
        entry = document.fetch(section)
        Array(entry["paths"] || entry["path"]).each_with_index do |path, index|
          digest = record_hash!(root, path, input_hashes, section, blockers)
          declared = if index.zero? then entry["sha256"] elsif index == 1 then entry["secondary_sha256"] end
          blockers << "#{section} digest mismatch for #{path}" if declared && digest && declared != digest
        end
      end

      graph = begin
        dependency_graph(root, document)
      rescue Error => error
        blockers << "dependency_graph: #{error.message}"
        { "nodes" => [], "edges" => [], "expectation_independence" => { "independent" => false, "reason" => error.message } }
      end
      unless graph.dig("expectation_independence", "independent") == true
        blockers << "expectation_independence: #{graph.dig('expectation_independence', 'reason')}"
      end
      graph.fetch("nodes", []).each do |node|
        node.fetch("artifact_hashes").each do |entry|
          input_hashes[entry.fetch("path")] ||= entry.fetch("sha256")
        end
      end

      methods = validate_methods!(root, document, input_hashes, blockers)
      timeout = timeout_seconds || document.fetch("timeout_seconds", 60)
      commands = []
      native_observations = {}

      baseline = run_baselines(root, document, methods, expectation, timeout, commands, input_hashes, blockers)
      native_observations["baseline"] = baseline

      lean_theorems = LEAN_THEOREMS.keys
      lean_audit = lean_check_theorems(root, lean_theorems)
      commands << {
        "role" => "lean_kernel_audit",
        "command" => ["lake", "env", "lean", "<generated check: import Rails.SharedMisconception; #check/#print axioms all AXON-03 theorems>"],
        "exit_code" => lean_audit["status"] == "checked" ? 0 : 1,
        "expected" => "all AXON-03 Lean theorems kernel-check with only propext, Classical.choice, Quot.sound and no sorry",
        "observed" => "status=#{lean_audit['status']} axioms=#{Array(lean_audit['axioms']).join(',')}"
      }
      if lean_audit["status"] == "checked"
        native_observations["lean_kernel_audit"] = lean_audit
      else
        gaps << "lean_kernel_audit_#{lean_audit['status']}"
        native_observations["lean_kernel_audit"] = lean_audit
      end

      resolved = document.fetch("mutants").map do |mutant|
        resolve_mutant(root, document, mutant)
      rescue Error => error
        blockers << "mutant_resolution: #{error.message}"
        nil
      end.compact
      validate_catalog_resolved!(resolved, blockers)

      method_specs = methods.transform_values do |spec|
        { "command" => spec.fetch("resolved_command"), "adapter" => spec.fetch("adapter") }
      end
      lean_cache = {}
      mutant_rows = resolved.map do |mutant|
        execute_mutant(
          root: root, plan: document, mutant: mutant, methods: method_specs,
          method_adapters: methods.transform_values { |spec| spec.fetch("adapter") },
          expectation: expectation, timeout_seconds: timeout, lean_cache: lean_cache,
          commands: commands, gaps: gaps
        )
      end
      native_observations["mutants"] = mutant_rows
      native_observations["equivalence_lean"] = lean_cache

      counts = STATUSES.to_h do |status|
        [status, mutant_rows.count { |row| row.fetch("status") == status }]
      end
      mutant_rows.each do |row|
        if row.fetch("status") == "undetected"
          gaps << "undetected_mutant: #{row['id']}"
        elsif row.fetch("status") == "undecided"
          gaps << "undecided_mutant: #{row['id']} (#{row['audit_reason']})"
        elsif row.fetch("status") == "not_run"
          gaps << "not_run_mutant: #{row['id']}"
        end
        gaps << "expectation_mismatch: #{row['id']}" if row["expectation_matches"] == false
      end

      criteria = build_criteria(
        graph: graph, baseline: baseline, mutant_rows: mutant_rows,
        lean_audit: lean_audit, counts: counts
      )
      criteria.each do |id, entry|
        gaps << "criterion_not_met: #{id}" unless entry["passed"] == true
      end

      counterexamples = mutant_rows.flat_map do |row|
        row.fetch("witnesses", []).map { |witness| witness.merge("mutant_id" => row.fetch("id")) }
      end
      output_artifact_paths = [
        "Rails/SharedMisconception.lean",
        "Rails.lean",
        "lib/rails_formal/shared_misconception.rb",
        "tools/shared_misconception.rb",
        "tools/axon03_proof_oracle.rb",
        "test/shared_misconception_test.rb",
        ".github/workflows/lean_action_ci.yml",
        "scripts/verify_all.sh"
      ]
      output_hashes = {
        "dependency_graph_sha256" => digest_json(graph),
        "expectation_sha256" => expectation.fetch("sha256"),
        "classification_matrix_sha256" => digest_json(mutant_rows.map { |row| row.slice("id", "status", "method_status", "audit_reason") }),
        "counterexamples_sha256" => digest_json(counterexamples),
        "criteria_sha256" => digest_json(criteria)
      }
      output_artifact_paths.each do |relative|
        absolute = File.join(root, relative)
        output_hashes[relative] = file_sha256(absolute) if File.file?(absolute)
      end
      status = if blockers.any?
        "rejected"
      else
        "recorded_pending_clean_checkout_commit_and_independent_review"
      end
      reason = if status == "rejected"
        blockers.uniq.join("; ")
      else
        "C1-C4 executed against the uncommitted working tree with independent expectations, #38 mutation generation/classification, real Minitest and proof-oracle execution, and Lean kernel checks; clean-checkout reproduction after commit and independent review remain not_run."
      end

      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => document.fetch("issue_id"),
        "criterion_id" => "AXON-03.G1",
        "criteria" => document.fetch("criteria"),
        "task_id" => document.fetch("task_id"),
        "feature_id" => document.fetch("feature_id"),
        "seed" => document.fetch("seed"),
        "language" => document.fetch("language"),
        "profile" => document.fetch("profile"),
        "commit" => current_commit(root),
        "base_commit" => current_commit(root),
        "worktree" => {
          "clean" => false,
          "state" => "uncommitted_changes_per_instruction",
          "note" => "No commit, push, or Issue Close was requested. File SHA-256 values bind the evaluated working tree; HEAD is the base commit."
        },
        "generated_at" => parse_time(now).utc.iso8601,
        "tool_versions" => {
          "ruby" => RUBY_DESCRIPTION,
          "lean" => lean_audit["status"] == "checked" ? "Lean 4.36.0 (kernel checked)" : "unavailable_or_error",
          "lake" => run_tool_version(root, "lake", "--version")
        },
        "commands" => commands,
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => output_hashes,
        "proof_name_and_type" => LEAN_THEOREMS.map do |name, theorem_type|
          {
            "name" => name,
            "type" => theorem_type,
            "module" => "Rails/SharedMisconception.lean",
            "kernel_checked" => lean_audit["status"] == "checked",
            "axioms" => lean_audit.dig("axioms_by_theorem", name) || []
          }
        end,
        "axioms" => lean_audit["axioms"] || [],
        "assumptions" => [
          "Only the neutral, publicly shareable Rails-shaped tenant authorization fixture is executed.",
          "Expected results are fixed from a separate normative requirement and are never derived from the specification, implementation, proof, or test generator.",
          "The proof oracle's Boolean canonicalizer is Ruby code tested against the equational Lean theorems; the canonicalizer itself is not formally verified.",
          "MutationRunner applies edits sequentially and restores every mutated file in an ensure block.",
          "Inputs outside role in {admin, member} are outside the declared fixture domain and are not silently approximated."
        ],
        "TCB" => [
          "MRI Ruby #{RUBY_VERSION} runtime and Minitest.",
          "RailsFormal::VerificationPortfolio::MutationGenerator, MutationRunner, MutationCatalog.",
          "RailsFormal::SharedMisconception dependency checker, predicate parser/canonicalizer, and proof oracle.",
          "Lean 4.36.0 kernel and the standard axioms propext, Classical.choice, Quot.sound for Rails.SharedMisconception."
        ],
        "unmodeled" => [
          "Ruby parser canonicalization is tested but not formally verified.",
          "No production Rails application, database engine, or customer code is executed.",
          "Worker/mutant execution is sequential and process isolation is limited to the working directory.",
          "Clean checkout reproduction at the committed target and independent review are not performed in this session."
        ],
        "blockers" => blockers.uniq,
        "gaps" => gaps.uniq,
        "test_counts" => {
          "baseline_methods" => baseline.fetch("methods").length,
          "expectation_cases" => expectation.fetch("cases").length,
          "mutation_executions" => mutant_rows.count { |row| row["method_status"] != "not_run" },
          "classification_counts" => counts,
          "classification_denominator" => mutant_rows.length
        },
        "native_observations" => native_observations,
        "counterexamples" => counterexamples,
        "dependency_graph" => graph,
        "expectation" => {
          "path" => expectation.fetch("path"),
          "sha256" => expectation.fetch("sha256"),
          "id" => expectation.dig("document", "id"),
          "version" => expectation.dig("document", "version"),
          "origin" => expectation.fetch("origin"),
          "cases" => expectation.fetch("cases"),
          "independence" => graph.dig("expectation_independence")
        },
        "classification_taxonomy" => {
          "detected" => "a mutation was killed by a structured failure after passing baseline; a minimal witness is recorded",
          "undetected" => "all executed methods survived and no verified equivalence evidence exists; search range and audit reason are recorded",
          "equivalent" => "all executed methods survived and equivalence evidence was independently validated (Lean kernel for lean_proof)",
          "undecided" => "execution was incomplete or an equivalence claim lacked valid evidence; search range and audit reason are recorded",
          "not_run" => "the mutant was declared but no method was scheduled; it is never counted as detection"
        },
        "criteria_detail" => criteria,
        "connections" => {
          "issue_38" => {
            "issue" => 38,
            "reused" => %w[MutationGenerator MutationRunner MutationCatalog equivalence_evidence_execution],
            "note" => "Shared tenant deletion is generated by the #38 MutationGenerator and every executable mutant is run through #38 MutationRunner classification."
          },
          "issue_84" => {
            "issue" => 84,
            "close_eligibility" => "not_evaluated_by_this_task",
            "note" => "This artifact records G1 evidence only; #84 Close gate, sync ledger, and independent review remain external."
          },
          "issue_95" => {
            "issue" => 95,
            "protocol" => "Issue #95 common work protocol",
            "required_fields_present" => (REQUIRED_REPORT_FIELDS - %w[status reason]).empty?,
            "required_fields" => REQUIRED_REPORT_FIELDS,
            "native_execution" => true
          }
        },
        "status" => status,
        "reason" => reason
      }
      report["connections"]["issue_95"]["required_fields_present"] =
        (REQUIRED_REPORT_FIELDS - report.keys).empty?
      report
    rescue Error => error
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => 208,
        "criterion_id" => "AXON-03.G1",
        "task_id" => "AXON-03",
        "feature_id" => "AXON-03",
        "status" => "rejected",
        "reason" => error.message,
        "blockers" => [error.message],
        "gaps" => []
      }
    end

    def parse_time(value)
      value.is_a?(Time) ? value : Time.parse(value.to_s)
    end

    def current_commit(root)
      output, status = Open3.capture2e("git", "rev-parse", "HEAD", chdir: root)
      status.success? ? output.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    def run_tool_version(root, executable, argument)
      stdout, _stderr, status = Open3.capture3(executable, argument, chdir: root)
      status.success? ? stdout.strip.lines.first.to_s.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    def validate_methods!(root, plan, input_hashes, blockers)
      methods = plan.fetch("methods")
      applicable = methods.select { |_name, spec| spec["applicable"] == true }
      raise Error, "plan must declare at least one applicable method" if applicable.empty?

      oracle_ids = {}
      oracle_files = {}
      result = {}
      applicable.each do |name, spec|
        command = spec["command"]
        unless command.is_a?(Array) && !command.empty? && command.all? { |arg| arg.is_a?(String) && !arg.empty? }
          raise Error, "method #{name} command must be a nonempty argv array"
        end
        adapter = spec["adapter"]
        unless VP::MutationRunner::ADAPTERS.include?(adapter.to_s)
          raise Error, "method #{name} has unknown adapter #{adapter.inspect}"
        end
        implementation = spec["oracle_implementation"]
        unless implementation.is_a?(Hash) && implementation["id"].to_s != "" &&
               implementation["files"].is_a?(Array) && !implementation["files"].empty?
          raise Error, "method #{name} must declare oracle_implementation id and files"
        end
        if oracle_ids.key?(implementation["id"])
          blockers << "shared_oracle: methods #{oracle_ids[implementation['id']]} and #{name} share #{implementation['id']}"
        else
          oracle_ids[implementation["id"]] = name
        end
        implementation.fetch("files").each do |rel|
          record_hash!(root, rel, input_hashes, "method #{name} oracle file", blockers)
          if oracle_files.key?(rel) && oracle_files[rel] != name
            blockers << "shared_oracle_files: methods #{oracle_files[rel]} and #{name} both execute #{rel}"
          else
            oracle_files[rel] = name
          end
        end
        resolved = command.map do |arg|
          if arg == "ruby"
            RbConfig.ruby
          else
            arg
          end
        end
        result[name] = {
          "adapter" => adapter, "command" => command, "resolved_command" => resolved,
          "oracle_implementation" => implementation
        }
      end
      expectation_files = Array(plan.dig("expectation", "path"))
      expectation_files.each do |file|
        overlap = oracle_files.select { |oracle_file, name| oracle_file == file && name != "independent_test" }
        blockers << "expectation_file_shared_with_non_independent_oracle: #{file} (#{overlap.values.join(', ')})" unless overlap.empty?
      end
      result
    end

    def run_baselines(root, plan, methods, expectation, timeout, commands, input_hashes, blockers)
      baseline = { "methods" => {} }
      methods.each do |name, spec|
        result = run_command(root, spec.fetch("resolved_command"), timeout)
        record = command_record("baseline_#{name}", result, "baseline command must exit 0 with a passing structured result")
        record["stdout_sha256"] = result.fetch("stdout_sha256")
        record["stderr_sha256"] = result.fetch("stderr_sha256")
        commands << record
        case spec.fetch("adapter")
        when "minitest"
          summary = parse_minitest_summary(result.fetch("stdout"))
          if result.fetch("success") && summary && summary["runs"].positive? &&
             summary["failures"].zero? && summary["errors"].zero? && summary["skips"] < summary["runs"]
            baseline.fetch("methods")[name] = { "status" => "passed", "summary" => summary }
          else
            blockers << "baseline_failed: method #{name} exit=#{result['exit_status']} summary=#{summary.inspect}"
            baseline.fetch("methods")[name] = { "status" => "failed", "summary" => summary }
          end
        when "pbt_json"
          parsed = parse_json_document(result.fetch("stdout"))
          if result.fetch("success") && parsed.is_a?(Hash) && parsed["status"] == "passed" &&
             parsed["tested"].to_i.positive? && Array(parsed["failures"]).empty?
            baseline.fetch("methods")[name] = { "status" => "passed", "tested" => parsed["tested"],
                                                "checks" => parsed["checks"] }
          else
            blockers << "baseline_failed: method #{name} exit=#{result['exit_status']} parsed=#{parsed.is_a?(Hash) ? parsed['status'] : parsed.class}"
            baseline.fetch("methods")[name] = { "status" => "failed", "parsed_status" => parsed.is_a?(Hash) ? parsed["status"] : nil }
          end
        else
          if result.fetch("success")
            baseline.fetch("methods")[name] = { "status" => "passed" }
          else
            blockers << "baseline_failed: method #{name} exit=#{result['exit_status']}"
            baseline.fetch("methods")[name] = { "status" => "failed" }
          end
        end
      end

      probe_rel = File.join(plan.fetch("fixture_root"), "independent_probe.rb")
      if File.file?(File.join(root, probe_rel))
        probe_result = run_command(root, [RbConfig.ruby, probe_rel], timeout)
        commands << command_record("independent_probe", probe_result, "probe observations must match the fixed expectations")
        probe_doc = parse_json_document(probe_result.fetch("stdout"))
        mismatches = []
        if probe_doc.is_a?(Hash) && probe_doc["kind"] == "axon03_independent_probe"
          observed = Array(probe_doc["observations"]).to_h { |row| [row["id"], row["observed"]] }
          expectation.fetch("cases").each do |row|
            mismatches << row.fetch("id") unless observed[row.fetch("id")] == row.fetch("expected")
          end
        else
          blockers << "independent_probe did not emit a valid observation document"
        end
        blockers << "independent_expectation_baseline_mismatch: #{mismatches.join(', ')}" unless mismatches.empty?
        baseline["independent_probe"] = {
          "status" => probe_result.fetch("success") && mismatches.empty? ? "passed" : "failed",
          "observations" => probe_doc.is_a?(Hash) ? probe_doc["observations"] : nil,
          "mismatches" => mismatches
        }
      end
      baseline
    end

    def parse_json_document(text)
      index = text.index("{")
      return nil unless index

      JSON.parse(text[index..].to_s)
    rescue JSON::ParserError, TypeError
      nil
    end

    def validate_catalog_resolved!(resolved, blockers)
      return if resolved.empty?

      catalog = VP::MutationCatalog.expand(
        "mutants" => resolved.map do |mutant|
          {
            "id" => mutant.fetch("id"), "kind" => mutant.fetch("kind"),
            "edits" => mutant.fetch("edits"),
            "cohort" => mutant.fetch("cohort"),
            "equivalent" => mutant["equivalent"] == true,
            "equivalence" => mutant["equivalence"],
            "defect_class" => mutant["defect_class"]
          }
        end,
        "required_kinds" => ["authorization"],
        "allowed_missing_kinds" => []
      )
      blockers << "mutation_catalog_incomplete: #{catalog.dig('kind_coverage', 'unexpected_missing').inspect}" unless catalog["status"].start_with?("complete")
    rescue VP::MutationCatalog::CatalogError => error
      blockers << "mutation_catalog_invalid: #{error.message}"
    end

    def execute_mutant(root:, plan:, mutant:, methods:, method_adapters:, expectation:, timeout_seconds:, lean_cache:, commands:, gaps:)
      files = mutant.fetch("edits").map { |edit| edit.fetch("file") }.uniq
      base_row = {
        "id" => mutant.fetch("id"),
        "kind" => mutant.fetch("kind"),
        "cohort" => mutant.fetch("cohort"),
        "defect_class" => mutant["defect_class"],
        "edits" => mutant.fetch("edits"),
        "mutation_scope" => files,
        "generation" => mutant["generation"]
      }
      search_range = {
        "methods" => methods.keys,
        "expectation_cases" => expectation.fetch("cases").map { |row| row.fetch("id") },
        "case_count" => expectation.fetch("cases").length,
        "mutation_files" => files,
        "timeout_seconds" => timeout_seconds,
        "domain" => "role in {admin, member} x tenant relation in {same tenant, different tenant}; 4 fixed cases",
        "out_of_domain" => "role outside {admin, member} is not approximated by this fixture"
      }

      if mutant["not_run"] == true
        return base_row.merge(
          "status" => "not_run",
          "method_status" => "not_run",
          "method_classifications" => methods.keys.to_h { |name| [name, "not_run"] },
          "witnesses" => [],
          "search_range" => search_range,
          "audit_reason" => mutant["audit_reason"] || "declared but not executed",
          "equivalence" => { "claimed" => mutant["equivalent"] == true, "validation" => { "valid" => false, "reason" => "not_run" } },
          "expectation_matches" => true
        )
      end

      runner_mutant = {
        "id" => mutant.fetch("id"),
        "kind" => mutant.fetch("kind"),
        "edits" => mutant.fetch("edits"),
        "cohort" => mutant.fetch("cohort")
      }
      report = VP::MutationRunner.new(root).run(
        runner_mutant, methods: methods.transform_values { |spec| spec.merge("adapter" => spec.fetch("adapter")) },
        timeout_seconds: timeout_seconds
      )
      method_results = report.fetch("methods")
      method_classes = methods.keys.to_h do |name|
        entry = method_results[name]
        [name, entry ? entry.fetch("classification") : "unexecuted"]
      end
      proof_actual = status_from_mutation_class(method_classes["proof_check"])
      independent_actual = status_from_mutation_class(method_classes["independent_test"])

      equivalence_validation = if mutant["equivalent"] == true
        equivalence_evidence_check(root, mutant, lean_cache)
      else
        { "valid" => false, "reason" => "no_equivalence_claim" }
      end

      status, audit_reason = classify_mutant_status(
        method_classes: method_classes, mutant: mutant, equivalence_validation: equivalence_validation
      )

      witnesses = []
      witnesses.concat(extract_independent_witnesses(method_results["independent_test"], expectation))
      witnesses.concat(extract_proof_witnesses(method_results["proof_check"]))

      expectation_matches, mismatch_details = check_declared_expectation(
        mutant, status: status, proof_actual: proof_actual, independent_actual: independent_actual,
        witnesses: witnesses
      )

      row = base_row.merge(
        "status" => status,
        "method_status" => method_classes.values.all? { |value| %w[killed survived].include?(value) } ? "executed" : "incomplete",
        "method_classifications" => method_classes,
        "actual_outcome" => { "proof_check" => proof_actual, "independent_test" => independent_actual },
        "witnesses" => witnesses,
        "equivalence" => {
          "claimed" => mutant["equivalent"] == true,
          "validation" => equivalence_validation
        },
        "expectation" => mutant["expectation"],
        "expectation_matches" => expectation_matches,
        "expectation_mismatches" => mismatch_details,
        "search_range" => search_range,
        "audit_reason" => audit_reason
      )
      if status == "detected"
        row["minimal_witness"] = witnesses.first
      end
      commands << {
        "role" => "mutation_#{mutant.fetch('id')}",
        "command" => [method_classes.keys.join("+"), mutant.fetch("id")],
        "exit_code" => witnesses.empty? ? 0 : 1,
        "expected" => "structured method classifications after applying the mutation",
        "observed" => method_classes.transform_values(&:to_s).inspect,
        "classification" => status
      }
      row
    rescue VP::MutationError => error
      base_row.merge(
        "status" => "undecided",
        "method_status" => "error",
        "method_classifications" => methods.keys.to_h { |name| [name, "error"] },
        "witnesses" => [],
        "search_range" => {
          "methods" => methods.keys, "expectation_cases" => expectation.fetch("cases").map { |row| row.fetch("id") },
          "mutation_files" => files, "timeout_seconds" => timeout_seconds
        },
        "audit_reason" => "mutation execution error: #{error.message}",
        "equivalence" => { "claimed" => mutant["equivalent"] == true, "validation" => { "valid" => false, "reason" => "execution_error" } },
        "expectation_matches" => false,
        "expectation_mismatches" => ["mutation_execution_error"]
      )
    end

    def status_from_mutation_class(classification)
      case classification
      when "killed" then "failed"
      when "survived" then "passed"
      else classification.to_s
      end
    end

    def classify_mutant_status(method_classes:, mutant:, equivalence_validation:)
      values = method_classes.values
      if values.any? { |value| value == "killed" }
        return ["detected", "at least one method produced a structured failure after passing baseline"]
      end
      unless values.all? { |value| value == "survived" }
        reason = values.uniq.sort.join(", ")
        return ["undecided", "execution was incomplete or unknown: #{reason}"]
      end
      if mutant["equivalent"] == true
        if equivalence_validation["valid"] == true
          return ["equivalent", "survived all methods with validated equivalence evidence (#{equivalence_validation['basis']})"]
        end
        return ["undecided", "equivalent claim was not accepted: #{equivalence_validation['reason']}"]
      end
      ["undetected", mutant["audit_reason"] || "survived all executed methods and has no equivalence evidence"]
    end

    def extract_independent_witnesses(result, expectation)
      return [] unless result && result["classification"] == "killed"
      return [] unless result["adapter"] == "minitest"

      failures = parse_minitest_failures(result.fetch("stdout", "").to_s)
      order = expectation.fetch("cases").map { |row| row.fetch("id") }
      case_index = order.each_with_index.to_h
      failures.map do |failure|
        case_id = failure["test"][/#test_case_(\w+)/, 1]
        case_row = expectation.fetch("by_id")[case_id]
        observed = parse_observation_hash(failure["actual_text"])
        expected_observed = parse_observation_hash(failure["expected_text"])
        {
          "kind" => "failing_expectation_case",
          "method" => "independent_test",
          "case_id" => case_id,
          "input" => case_row && case_row["input"],
          "expected" => expected_observed || (case_row && case_row["expected"]),
          "observed" => observed || { "raw_actual" => failure["actual_text"] },
          "decision_matches_on_witness" => if observed && case_row
            observed.fetch("allowed", nil) == case_row.dig("expected", "allowed")
          end,
          "test" => failure["test"],
          "location" => failure["location"],
          "detail" => failure["detail"],
          "minimality" => "smallest_failing_fixed_expectation_case",
          "reproduced" => true,
          "complete" => !case_row.nil?
        }
      end.sort_by { |witness| [case_index.fetch(witness["case_id"], 999), witness["case_id"].to_s] }
    end

    def extract_proof_witnesses(result)
      return [] unless result && result["classification"] == "killed"
      return [] unless result["adapter"] == "pbt_json"

      document = parse_json_document(result.fetch("stdout", "").to_s)
      return [] unless document.is_a?(Hash)

      Array(document["failures"]).map do |failure|
        {
          "kind" => "proof_obligation_failure",
          "method" => "proof_check",
          "violation" => failure["violation"],
          "input" => failure["args"],
          "expected" => failure["expected"],
          "observed" => failure["result"],
          "shrink" => failure["shrink"],
          "minimality" => failure.dig("shrink", "minimality"),
          "reproduced" => failure["reproduced"] == true,
          "complete" => !failure["violation"].to_s.empty?
        }
      end
    end

    def check_declared_expectation(mutant, status:, proof_actual:, independent_actual:, witnesses:)
      expectation = mutant["expectation"]
      return [true, []] unless expectation.is_a?(Hash)

      mismatches = []
      if expectation["classification"] && status != expectation["classification"]
        mismatches << "classification expected #{expectation['classification']} actual #{status}"
      end
      if expectation["proof_expected"] && proof_actual != expectation["proof_expected"]
        mismatches << "proof_expected #{expectation['proof_expected']} actual #{proof_actual}"
      end
      if expectation["independent_test_expected"] && independent_actual != expectation["independent_test_expected"]
        mismatches << "independent_test_expected #{expectation['independent_test_expected']} actual #{independent_actual}"
      end
      if expectation["proof_violation"]
        violations = witnesses.select { |w| w["method"] == "proof_check" }.map { |w| w["violation"] }
        unless violations.include?(expectation["proof_violation"])
          mismatches << "proof_violation expected #{expectation['proof_violation']} actual #{violations.inspect}"
        end
      end
      if expectation["witness_case"]
        cases = witnesses.select { |w| w["method"] == "independent_test" }.map { |w| w["case_id"] }
        unless cases.include?(expectation["witness_case"])
          mismatches << "witness_case expected #{expectation['witness_case']} actual #{cases.inspect}"
        end
      end
      if expectation["decision_matches_on_witness"] == true
        independent = witnesses.select { |w| w["method"] == "independent_test" }
        unless independent.any? { |w| w["decision_matches_on_witness"] == true }
          mismatches << "decision_matches_on_witness was not observed"
        end
      end
      [mismatches.empty?, mismatches]
    end

    def build_criteria(graph:, baseline:, mutant_rows:, lean_audit:, counts:)
      by_id = mutant_rows.to_h { |row| [row.fetch("id"), row] }
      shared = by_id["shared_tenant_condition_removed"]
      impl_only = by_id["tenant_condition_removed_implementation_only"]
      contradiction = by_id["contradictory_precondition"]
      observation = by_id["observation_target_deleted"]
      denial_write = by_id["denial_db_write_only"]
      combined = by_id["observation_target_deleted_with_denial_db_write"]
      equivalent = by_id["equivalent_conjunction_reorder"]
      undecided = by_id["case_insensitive_admin_unproven_equivalence"]
      undetected = by_id["out_of_domain_role_behavior"]
      not_run = by_id["not_run_role_equality_variant"]

      expected_cases = graph.dig("expectation_independence", "independent") == true &&
                       baseline.dig("methods", "independent_test", "status") == "passed" &&
                       baseline.dig("independent_probe", "status") == "passed" &&
                       graph.fetch("nodes", []).all? { |node| node["version"] && node["origin"] && node["artifact_hashes"].all? { |h| h["sha256"]&.match?(HASH_PATTERN) } }
      c1 = {
        "id" => "AXON-03.C1",
        "status" => expected_cases ? "tested" : "failed",
        "passed" => expected_cases,
        "expected" => "independent expectations fixed before spec generation record origin/version; dependency graph separates expectation from spec/implementation/proof",
        "observed" => "dependency_graph records #{graph.fetch('nodes', []).length} nodes, #{graph.fetch('edges', []).length} edges, expectation independence=#{graph.dig('expectation_independence', 'independent')}",
        "evidence" => [
          "test/fixtures/axon03/neutral_rails_authorization/expectations.json",
          "test/fixtures/axon03/neutral_rails_authorization/REQUIREMENTS.md",
          "test/fixtures/axon03/neutral_rails_authorization/plan.json",
          "lib/rails_formal/shared_misconception.rb"
        ],
        "unproven_or_out_of_scope" => ["Dependency graph covers the neutral fixture and its declared provenance only."]
      }

      c2_ok = shared && shared["status"] == "detected" &&
              shared.dig("actual_outcome", "proof_check") == "passed" &&
              shared.dig("actual_outcome", "independent_test") == "failed" &&
              shared.fetch("witnesses", []).any? { |w| w["case_id"] == "different_tenant_admin_denied" } &&
              impl_only && impl_only["status"] == "detected"
      c2 = {
        "id" => "AXON-03.C2",
        "status" => c2_ok ? "tested" : "failed",
        "passed" => c2_ok,
        "expected" => "same-tenant admin allowed, different-tenant admin denied, regular user denied; deleting tenant condition from spec+implementation keeps proof passing but independent test fails",
        "observed" => {
          "baseline_cases" => baseline.dig("independent_probe", "observations"),
          "shared_tenant_removal" => shared && {
            "status" => shared["status"],
            "proof_check" => shared.dig("actual_outcome", "proof_check"),
            "independent_test" => shared.dig("actual_outcome", "independent_test"),
            "witness_cases" => shared.fetch("witnesses", []).map { |w| w["case_id"] }
          },
          "implementation_only_removal" => impl_only && impl_only["status"]
        },
        "evidence" => [
          "test/fixtures/axon03/neutral_rails_authorization/app/policies/tenant_authorization_policy.rb",
          "test/fixtures/axon03/neutral_rails_authorization/spec/authorization_spec.json",
          "test/fixtures/axon03/neutral_rails_authorization/independent_expectation_test.rb",
          "rails_formal/evidence/axon_03_g1.json"
        ],
        "unproven_or_out_of_scope" => [
          "Ruby proof oracle canonicalizer is tested, not formally verified.",
          "The shared-misconception witness is concrete on the neutral fixture and does not prove other policies."
        ]
      }

      c3_ok = contradiction && contradiction["status"] == "detected" &&
              contradiction.dig("actual_outcome", "proof_check") == "failed" &&
              contradiction.dig("actual_outcome", "independent_test") == "passed" &&
              contradiction.fetch("witnesses", []).any? { |w| w["violation"] == "unsatisfiable_precondition" } &&
              observation && observation["status"] == "detected" &&
              observation.dig("actual_outcome", "proof_check") == "failed" &&
              observation.dig("actual_outcome", "independent_test") == "passed" &&
              observation.fetch("witnesses", []).any? { |w| w["violation"] == "observation_target_dropped" } &&
              denial_write && denial_write["status"] == "detected" &&
              denial_write.fetch("witnesses", []).any? { |w| w["decision_matches_on_witness"] == true } &&
              combined && combined["status"] == "detected" &&
              combined.fetch("witnesses", []).any? { |w| w["decision_matches_on_witness"] == true }
      c3 = {
        "id" => "AXON-03.C3",
        "status" => c3_ok ? "tested" : "failed",
        "passed" => c3_ok,
        "expected" => "contradictory precondition and observation-target deletion are injected separately; denial DB write is detected even when the allow decision matches",
        "observed" => {
          "contradictory_precondition" => contradiction && {
            "status" => contradiction["status"],
            "proof_violations" => contradiction.fetch("witnesses", []).map { |w| w["violation"] },
            "independent_test" => contradiction.dig("actual_outcome", "independent_test")
          },
          "observation_target_deleted" => observation && {
            "status" => observation["status"],
            "proof_violations" => observation.fetch("witnesses", []).map { |w| w["violation"] }
          },
          "denial_db_write_only" => denial_write && {
            "status" => denial_write["status"],
            "witnesses" => denial_write.fetch("witnesses", []).map { |w| w.slice("case_id", "expected", "observed", "decision_matches_on_witness") }
          },
          "observation_deleted_with_denial_write" => combined && combined["status"]
        },
        "evidence" => [
          "test/fixtures/axon03/neutral_rails_authorization/formal/proof_config.json",
          "test/fixtures/axon03/neutral_rails_authorization/app/services/tenant_authorization_service.rb",
          "tools/axon03_proof_oracle.rb",
          "Rails/SharedMisconception.lean"
        ],
        "unproven_or_out_of_scope" => ["Lean proves the concrete denial-write/decision-only countermodel and vacuity law, not the Ruby oracle itself."]
      }

      statuses_present = STATUSES.all? { |status| counts.fetch(status, 0).positive? }
      residual_complete = [equivalent, undecided, undetected, not_run].all? do |row|
        row && row["search_range"].is_a?(Hash) && !row["audit_reason"].to_s.empty?
      end
      equivalent_ok = equivalent && equivalent["status"] == "equivalent" &&
                      equivalent.dig("equivalence", "validation", "valid") == true &&
                      equivalent.dig("equivalence", "validation", "lean", "status") == "checked"
      undecided_ok = undecided && undecided["status"] == "undecided"
      undetected_ok = undetected && undetected["status"] == "undetected"
      not_run_ok = not_run && not_run["status"] == "not_run"
      detected_ok = mutant_rows.any? { |row| row["status"] == "detected" && row["minimal_witness"].is_a?(Hash) }
      c4 = {
        "id" => "AXON-03.C4",
        "status" => (statuses_present && residual_complete && equivalent_ok && undecided_ok && undetected_ok && not_run_ok && detected_ok) ? "tested" : "failed",
        "passed" => statuses_present && residual_complete && equivalent_ok && undecided_ok && undetected_ok && not_run_ok && detected_ok,
        "expected" => "detected/undetected/equivalent/undecided/not_run are separated; survivors carry a minimal witness or search range and audit reason",
        "observed" => {
          "classification_counts" => counts,
          "equivalent" => equivalent && { "status" => equivalent["status"], "validation" => equivalent.dig("equivalence", "validation", "reason"), "theorem" => equivalent.dig("equivalence", "validation", "theorem") },
          "undecided" => undecided && { "status" => undecided["status"], "audit_reason" => undecided["audit_reason"], "search_range_present" => undecided["search_range"].is_a?(Hash) },
          "undetected" => undetected && { "status" => undetected["status"], "audit_reason" => undetected["audit_reason"], "search_range_present" => undetected["search_range"].is_a?(Hash) },
          "not_run" => not_run && { "status" => not_run["status"], "audit_reason" => not_run["audit_reason"], "search_range_present" => not_run["search_range"].is_a?(Hash) }
        },
        "evidence" => [
          "lib/rails_formal/shared_misconception.rb",
          "test/shared_misconception_test.rb",
          "rails_formal/evidence/axon_03_g1.json"
        ],
        "unproven_or_out_of_scope" => [
          "undetected and not_run entries are recorded detection gaps, not successes.",
          "Equivalence claims are excluded from surviving gaps only with validated evidence; self-declared equivalence stays undecided."
        ]
      }

      lean_ok = lean_audit["status"] == "checked" && lean_audit["axioms"].all? { |axiom| STANDARD_AXIOMS.include?(axiom) }
      g1 = {
        "id" => "AXON-03.G1",
        "status" => "recorded_pending_clean_checkout_commit_and_independent_review",
        "passed" => false,
        "expected" => "record per-condition commit, clean checkout reproduction commands, expected vs actual, evidence, unproven scope, and independent review; skip/unknown/not-run is not achieved",
        "observed" => {
          "evidence_recorded" => true,
          "lean_kernel_audit" => lean_audit["status"],
          "lean_kernel_axioms_safe" => lean_ok,
          "lean_theorems" => lean_audit["theorems"],
          "residual_gaps" => counts.select { |status, count| count.positive? && %w[undetected undecided not_run].include?(status) }
        },
        "clean_checkout_reproduction" => {
          "status" => "not_run",
          "reason" => "The requested work remains uncommitted (no commit/push requested). A clean checkout of HEAD would not contain these working-tree changes.",
          "commands_after_commit" => [
            "lake build --wfail Rails.SharedMisconception",
            "lake build --wfail Rails",
            "lake env lean test/verify_proofs.lean",
            "ruby -w test/shared_misconception_test.rb",
            "ruby -w test/rf38_mutation_w1_test.rb",
            "ruby -w test/policy_certificate_test.rb",
            "ruby -w test/policy_composition_test.rb",
            "ruby tools/shared_misconception.rb verify --plan test/fixtures/axon03/neutral_rails_authorization/plan.json",
            "bash -n scripts/verify_all.sh"
          ]
        },
        "independent_review" => {
          "status" => "not_run",
          "required" => true,
          "reason" => "Independent reviewer was not available in this session; Issue #84 Close gate is not claimed."
        },
        "evidence" => [
          "rails_formal/evidence/axon_03_g1.json",
          ".github/workflows/lean_action_ci.yml",
          "scripts/verify_all.sh"
        ],
        "unproven_or_out_of_scope" => [
          "Clean checkout reproduction at the committed target is pending a commit.",
          "Independent review is pending.",
          "undetected/undecided/not_run mutant statuses are recorded gaps, not successful detections.",
          "Full scripts/verify_all.sh and hosted CI were not executed in this session."
        ]
      }
      {
        "AXON-03.C1" => c1,
        "AXON-03.C2" => c2,
        "AXON-03.C3" => c3,
        "AXON-03.C4" => c4,
        "AXON-03.G1" => g1
      }
    end
  end
end
