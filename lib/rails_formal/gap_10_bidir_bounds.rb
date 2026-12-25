# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Issue #10 / GAP.10: bidirectional compiler whole-path assurance bounds.
  #
  # This module records an explicit, honest scope matrix for Ruby -> Lean,
  # Lean -> Ruby, and round-trip paths; models erased-constraint boundary
  # checks (Prop/Fin/Subtype/Nat); enforces fail-closed resource limits;
  # classifies exceptions separately from type errors, unsupported syntax,
  # out-of-domain input, and resource exhaustion; and checks proof-binding
  # metadata (one-way theorem reuse, skipped/failed proof_check, digest
  # mismatch).
  #
  # It does NOT claim a newly kernel-verified Lean theorem. Proven status in
  # the matrix vocabulary is reserved for artifacts with a passed kernel
  # proof_check; this artifact's real round-trip binding is honest not_run and
  # its runtime checks are tested_only.
  module Gap10BidirBounds
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gap_10_evidence"
    ISSUE_ID = 10
    WORK_IDS = %w[
      GAP.10.1 GAP.10.2
      10.R1 10.R2 10.R3 10.R4 10.R5
      10.G1 10.G2 10.G3 10.G4 10.S1
      USAP.10.U1 USAP.10.U2
    ].freeze

    STATUSES = %w[proven tested_only unsupported out_of_scope].freeze
    DIRECTIONS = %w[ruby_to_lean lean_to_ruby].freeze

    class InvalidInput < ArgumentError; end

    class ResourceExceeded < StandardError
      attr_reader :kind

      def initialize(kind, detail = nil)
        @kind = kind.to_s
        super(detail || @kind)
      end
    end

    class EvaluationException < StandardError
      attr_reader :kind, :detail

      def initialize(kind, detail = nil)
        @kind = kind.to_s
        @detail = detail
        super(detail || @kind)
      end
    end

    class EvaluationTypeError < EvaluationException; end
    class UnsupportedSyntaxError < EvaluationException; end
    class InputOutOfDomainError < EvaluationException; end

    DEFAULT_LIMITS = {
      "max_steps" => 1_000,
      "max_recursion_depth" => 32,
      "max_memory_bytes" => 65_536,
      "max_size_bytes" => 4_096,
      "timeout_seconds" => 2.0,
      "fixed_width_bits" => nil
    }.freeze

    SUPPORTED_KINDS = %w[
      lit var bin if call list some none option_unwrap_or effect
    ].freeze

    RESERVED_IDENTIFIERS = %w[
      class module def end self true false nil if else elsif unless while
      until for in do begin rescue ensure raise return yield super this that
      match with fun let theorem inductive structure where deriving
    ].freeze

    ALLOWED_BIN_OPS = %w[+ - * / % == != < <= > >=].freeze
    ARITHMETIC_OPS = %w[+ - * / %].freeze

    # Explicit guarantee-scope matrix. Every path is decomposed into edges and
    # each edge is classified as proven / tested_only / unsupported /
    # out_of_scope. No edge is labelled proven by this artifact.
    MATRIX = {
      "ruby_to_lean" => {
        "description" => "Ruby source -> Ruby AST -> Lean AST -> Lean source -> reparse",
        "edges" => [
          {
            "edge" => "ruby_source_parse",
            "status" => "tested_only",
            "basis" => "neutral fixture parse and differential observation",
            "assumption" => "only the declared common subset is accepted"
          },
          {
            "edge" => "ruby_ast_to_lean_ast",
            "status" => "tested_only",
            "basis" => "model transformation with order/operator/constraint checks",
            "assumption" => "real LeanRuby emitter invoked only by integration harness"
          },
          {
            "edge" => "lean_ast_to_source_emit_reparse",
            "status" => "tested_only",
            "basis" => "digest binding from start AST to intermediate AST to end AST",
            "assumption" => "parser accepts canonical emitted source"
          },
          {
            "edge" => "lean_kernel_typecheck",
            "status" => "out_of_scope",
            "basis" => "external Lean kernel proof_check is not run in this artifact",
            "assumption" => "kernel verification remains a separate required gate"
          },
          {
            "edge" => "unsupported_syntax_rejection",
            "status" => "tested_only",
            "basis" => "negative probes reject unsupported syntax explicitly",
            "assumption" => "unsupported syntax is never coerced to success"
          }
        ]
      },
      "lean_to_ruby" => {
        "description" => "Lean source -> Lean AST -> Ruby AST -> Ruby source -> reparse/CRuby observation",
        "edges" => [
          {
            "edge" => "lean_source_parse",
            "status" => "tested_only",
            "basis" => "neutral fixture parse and model AST validation",
            "assumption" => "only the declared common subset is accepted"
          },
          {
            "edge" => "lean_ast_to_ruby_ast",
            "status" => "tested_only",
            "basis" => "model transformation preserving arguments, operators and constraints",
            "assumption" => "real LeanRuby reverse emitter invoked only by integration harness"
          },
          {
            "edge" => "ruby_ast_emit_reparse",
            "status" => "tested_only",
            "basis" => "digest binding and reparse observation comparison",
            "assumption" => "generated Ruby re-parses without syntax drift for common subset"
          },
          {
            "edge" => "cruby_runtime_observation",
            "status" => "tested_only",
            "basis" => "bounded differential evaluator compares value/exception/effect order",
            "assumption" => "bounded evaluator is a model of CRuby, not CRuby itself"
          },
          {
            "edge" => "lcnf_refines_core",
            "status" => "out_of_scope",
            "basis" => "LCNFRefinesCore is an explicit assumption, not discharged here",
            "assumption" => "do not treat the assumption as runtime end-to-end proof"
          }
        ]
      },
      "round_trip" => {
        "description" => "Ruby->Lean->Ruby and Lean->Ruby->Lean observational equivalence",
        "edges" => [
          {
            "edge" => "ruby_lean_ruby_observational_equivalence",
            "status" => "tested_only",
            "basis" => "round-trip suite compares value, exception, ordered effects and resource status",
            "assumption" => "proposition is defined in Lean but kernel proof_check is not_run here"
          },
          {
            "edge" => "lean_ruby_lean_observational_equivalence",
            "status" => "tested_only",
            "basis" => "round-trip suite compares value, exception, ordered effects and resource status",
            "assumption" => "proposition is defined in Lean but kernel proof_check is not_run here"
          },
          {
            "edge" => "erased_constraint_boundary_preservation",
            "status" => "tested_only",
            "basis" => "Prop/Fin/Subtype/Nat registered boundary checks reject invalid values",
            "assumption" => "only registered constraints are accepted; unknown constraints rejected"
          },
          {
            "edge" => "resource_boundary_fail_closed",
            "status" => "tested_only",
            "basis" => "step/depth/memory/size/timeout limits return resource_exceeded, never ok",
            "assumption" => "clock injection models wall-clock timeout; real timeout needs harness"
          },
          {
            "edge" => "exception_boundary_equivalence",
            "status" => "tested_only",
            "basis" => "zero division/overflow/type error/unsupported/input-out-of-domain classified",
            "assumption" => "exact CRuby exception messages are outside the common subset"
          },
          {
            "edge" => "prop_formal_proof",
            "status" => "out_of_scope",
            "basis" => "Prop proof terms are erased; no Lean proof is generated or checked here",
            "assumption" => "approved contract wrapper is the boundary contract"
          },
          {
            "edge" => "closures_arrays_full_equivalence",
            "status" => "out_of_scope",
            "basis" => "full closure capture/aliasing and array mutation semantics are not claimed",
            "assumption" => "arrays/closures remain per-boundary tested or unsupported"
          },
          {
            "edge" => "macro_dynamic_ruby",
            "status" => "unsupported",
            "basis" => "dynamic dispatch, metaprogramming and macros are outside the common subset",
            "assumption" => "must be rejected, never treated as equivalent"
          },
          {
            "edge" => "lean_metaprogramming_dependent_types",
            "status" => "unsupported",
            "basis" => "dependent type metaprogramming is outside the common subset",
            "assumption" => "must be rejected, never treated as equivalent"
          }
        ]
      }
    }.freeze

    ERASURE_CONSTRAINTS = {
      "prop_predicate" => {
        "erased" => "Prop proof term / predicate witness",
        "type" => "Bool",
        "value_domain" => "true only with approved contract and verified predicate",
        "input_boundary" => "boolean predicate boundary",
        "approved_contract" => "contract_approved == true and predicate_verified == true",
        "wrapper" => "ApprovedPropWrapper"
      },
      "nat_nonnegative" => {
        "erased" => "Nat non-negativity proof",
        "type" => "Integer",
        "value_domain" => "value >= 0",
        "input_boundary" => "lower bound 0",
        "approved_contract" => "always-on integer boundary check",
        "wrapper" => "NatBoundaryWrapper"
      },
      "fin_bound" => {
        "erased" => "Fin n upper-bound proof",
        "type" => "Integer",
        "value_domain" => "0 <= value < bound (bound > 0)",
        "input_boundary" => "context bound n",
        "approved_contract" => "context must carry a positive integer bound",
        "wrapper" => "FinBoundaryWrapper"
      },
      "subtype_positive" => {
        "erased" => "Subtype predicate x > 0 proof",
        "type" => "Integer",
        "value_domain" => "value > 0",
        "input_boundary" => "lower bound 1",
        "approved_contract" => "always-on integer boundary check",
        "wrapper" => "PositiveSubtypeWrapper"
      }
    }.freeze

    BOUNDARIES = {
      "type_erasure" => {
        "accepted" => "registered constraint with passing boundary check",
        "rejected" => %w[
          unregistered_erasure_constraint erasure_boundary_violation
          erasure_type_violation erasure_bound_missing_or_invalid
          erased_constraint_requires_approved_contract
        ]
      },
      "name_collision" => {
        "accepted" => "unique non-reserved identifiers",
        "rejected" => %w[name_collision reserved_or_empty_identifier duplicate_parameter_name]
      },
      "recursion_depth" => {
        "accepted" => "depth <= max_recursion_depth",
        "rejected" => %w[resource_exceeded recursion_depth_exceeded]
      },
      "exception" => {
        "accepted" => "normal completion only",
        "rejected" => %w[exception zero_division overflow type_error unsupported input_out_of_domain]
      },
      "fixed_width_arithmetic" => {
        "accepted" => "result within fixed-width range",
        "rejected" => %w[overflow fixed_width_overflow]
      },
      "array_list" => {
        "accepted" => "immutable list/some/none common-subset model",
        "rejected" => %w[unsupported_syntax out_of_scope]
      },
      "closure" => {
        "accepted" => %w[],
        "rejected" => %w[unsupported_syntax out_of_scope]
      },
      "worker_arguments" => {
        "accepted" => "argument count and declared types match positionally",
        "rejected" => %w[argument_type_boundary_violation arity_mismatch]
      }
    }.freeze

    PATHWAY_THEOREMS = {
      "ruby_to_lean" => {
        "kind" => "one_way",
        "theorem" => "Gap10.RubyToLean.observation_preservation",
        "components" => ["ruby_to_lean"]
      },
      "lean_to_ruby" => {
        "kind" => "one_way",
        "theorem" => "Gap10.LeanToRuby.observation_preservation",
        "components" => ["lean_to_ruby"]
      },
      "round_trip" => {
        "kind" => "round_trip",
        "theorem" => "Gap10.RoundTrip.observational_equivalence",
        "components" => %w[ruby_to_lean lean_to_ruby]
      }
    }.freeze

    NEUTRAL_FIXTURE = {
      "id" => "gap10_neutral_arithmetic_branch_constraint",
      "syntax" => "supported",
      "params" => [
        {
          "name" => "x",
          "type" => "Int",
          "erasure" => { "constraint_id" => "subtype_positive" }
        },
        { "name" => "flag", "type" => "Bool" }
      ],
      "constraints" => [
        {
          "id" => "c_subtype_positive",
          "kind" => "subtype_positive",
          "source" => "x > 0",
          "boundary" => "check_erasure"
        },
        {
          "id" => "c_prop_branch",
          "kind" => "prop_predicate",
          "source" => "flag is boolean",
          "boundary" => "approved_contract_required"
        }
      ],
      "body" => {
        "kind" => "if",
        "cond" => { "kind" => "var", "name" => "flag" },
        "then" => {
          "kind" => "bin",
          "op" => "+",
          "left" => { "kind" => "var", "name" => "x" },
          "right" => { "kind" => "lit", "value" => 1 }
        },
        "else" => {
          "kind" => "bin",
          "op" => "*",
          "left" => { "kind" => "var", "name" => "x" },
          "right" => { "kind" => "lit", "value" => 2 }
        }
      }
    }.freeze

    LIST_OPTION_FIXTURE = {
      "id" => "gap10_neutral_list_option_constraint",
      "syntax" => "supported",
      "params" => [
        {
          "name" => "x",
          "type" => "Int",
          "erasure" => { "constraint_id" => "nat_nonnegative" }
        },
        { "name" => "flag", "type" => "Bool" }
      ],
      "constraints" => [
        {
          "id" => "c_nat_nonnegative",
          "kind" => "nat_nonnegative",
          "source" => "x >= 0",
          "boundary" => "check_erasure"
        }
      ],
      "body" => {
        "kind" => "list",
        "items" => [
          {
            "kind" => "option_unwrap_or",
            "option" => {
              "kind" => "if",
              "cond" => { "kind" => "var", "name" => "flag" },
              "then" => {
                "kind" => "some",
                "value" => {
                  "kind" => "bin",
                  "op" => "+",
                  "left" => { "kind" => "var", "name" => "x" },
                  "right" => { "kind" => "lit", "value" => 1 }
                }
              },
              "else" => { "kind" => "none" }
            },
            "default" => { "kind" => "lit", "value" => 0 }
          },
          {
            "kind" => "bin",
            "op" => "*",
            "left" => { "kind" => "var", "name" => "x" },
            "right" => { "kind" => "lit", "value" => 2 }
          }
        ]
      }
    }.freeze

    module_function

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    def deep_sort(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, val), acc| acc[key.to_s] = deep_sort(val) }
             .sort_by { |key, _val| key }
             .to_h
      when Array
        value.map { |item| deep_sort(item) }
      else
        value
      end
    end

    def digest_of(value)
      Digest::SHA256.hexdigest(JSON.generate(deep_sort(value)))
    end

    def lit_expr(value)
      { "kind" => "lit", "value" => value }
    end

    def var_expr(name)
      { "kind" => "var", "name" => name.to_s }
    end

    def bin_expr(op, left, right)
      { "kind" => "bin", "op" => op, "left" => left, "right" => right }
    end

    def guarantee_matrix
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "status_vocabulary" => STATUSES,
        "proof_status" => "not_run",
        "proven_entries" => [],
        "note" => "No kernel proof_check was executed in this artifact; no edge is promoted to proven.",
        "paths" => deep_copy(MATRIX)
      }
    end

    def check_erasure(constraint_id, value, context = {})
      spec = ERASURE_CONSTRAINTS[constraint_id.to_s]
      unless spec
        return erasure_result(false, constraint_id, "unregistered_erasure_constraint", "not_registered")
      end

      ctx = (context || {}).each_with_object({}) { |(key, val), acc| acc[key.to_s] = val }
      case constraint_id.to_s
      when "prop_predicate"
        unless ctx["contract_approved"] == true && ctx["predicate_verified"] == true
          return erasure_result(false, constraint_id, "erased_constraint_requires_approved_contract", "missing_approval")
        end
        unless value == true
          return erasure_result(false, constraint_id, "erasure_boundary_violation", "prop_not_true")
        end
      when "nat_nonnegative"
        unless value.is_a?(Integer)
          return erasure_result(false, constraint_id, "erasure_type_violation", "not_integer")
        end
        if value.negative?
          return erasure_result(false, constraint_id, "erasure_boundary_violation", "nat_negative")
        end
      when "fin_bound"
        bound = ctx["bound"]
        unless bound.is_a?(Integer) && bound.positive?
          return erasure_result(false, constraint_id, "erasure_bound_missing_or_invalid", "invalid_bound")
        end
        unless value.is_a?(Integer)
          return erasure_result(false, constraint_id, "erasure_type_violation", "not_integer")
        end
        if value.negative? || value >= bound
          detail = value >= bound ? "fin_upper_bound_exceeded" : "fin_negative"
          return erasure_result(false, constraint_id, "erasure_boundary_violation", detail)
        end
      when "subtype_positive"
        unless value.is_a?(Integer)
          return erasure_result(false, constraint_id, "erasure_type_violation", "not_integer")
        end
        if value <= 0
          return erasure_result(false, constraint_id, "erasure_boundary_violation", "subtype_not_positive")
        end
      else
        return erasure_result(false, constraint_id, "unregistered_erasure_constraint", "not_registered")
      end

      erasure_result(true, constraint_id, nil, nil)
    end

    def erasure_result(accepted, constraint_id, reason, detail)
      {
        "accepted" => accepted,
        "status" => accepted ? "accepted" : "rejected",
        "constraint_id" => constraint_id.to_s,
        "reason" => reason,
        "detail" => detail
      }
    end

    def erasure_contracts
      deep_copy(ERASURE_CONSTRAINTS)
    end

    def validate_worker_call(expected_types, actual_values)
      expected = Array(expected_types).map(&:to_s)
      actual = Array(actual_values)
      unless expected.length == actual.length
        return {
          "accepted" => false,
          "reason" => "arity_mismatch",
          "index" => nil,
          "expected" => expected,
          "actual" => actual
        }
      end
      expected.each_with_index do |type_name, index|
        val = actual[index]
        valid = case type_name
                when "Int" then val.is_a?(Integer)
                when "Bool" then val == true || val == false
                when "String" then val.is_a?(String)
                else false
                end
        next if valid

        return {
          "accepted" => false,
          "reason" => "argument_type_boundary_violation",
          "index" => index,
          "expected" => type_name,
          "actual" => val.class.name
        }
      end
      { "accepted" => true, "reason" => nil, "index" => nil, "expected" => expected, "actual" => actual }
    end

    def result_payload(status, error_kind, value, state)
      {
        "status" => status,
        "error_kind" => error_kind,
        "value" => value,
        "effects" => state ? state["effects"] : [],
        "steps" => state ? state["steps"] : 0,
        "memory_bytes" => state ? state["memory"] : 0
      }
    end

    def expression_size(node)
      JSON.generate(node).bytesize
    rescue StandardError
      Float::INFINITY
    end

    def tick!(state, depth, config)
      state["steps"] += 1
      if state["steps"] > config["max_steps"].to_i
        raise ResourceExceeded.new("step_limit_exceeded")
      end
      if depth > config["max_recursion_depth"].to_i
        raise ResourceExceeded.new("recursion_depth_exceeded")
      end
      clock = state["clock"]
      return unless clock

      elapsed = clock.call - state["started"]
      if elapsed > config["timeout_seconds"].to_f
        raise ResourceExceeded.new("timeout_exceeded")
      end
    end

    def charge!(state, bytes, config)
      state["memory"] += bytes
      if state["memory"] > config["max_memory_bytes"].to_i
        raise ResourceExceeded.new("memory_limit_exceeded")
      end
    end

    def evaluate_bounded(expr, env: {}, limits: DEFAULT_LIMITS, clock: nil, funcs: {})
      config = DEFAULT_LIMITS.merge((limits || {}).each_with_object({}) { |(key, val), acc| acc[key.to_s] = val })
      state = {
        "steps" => 0,
        "memory" => 0,
        "effects" => [],
        "started" => clock ? clock.call : nil,
        "clock" => clock
      }
      if expression_size(expr) > config["max_size_bytes"].to_i
        return result_payload("resource_exceeded", "size_limit_exceeded", nil, state)
      end

      value = eval_node(expr, (env || {}), state, 0, funcs || {}, config)
      result_payload("ok", nil, value, state)
    rescue ResourceExceeded => error
      result_payload("resource_exceeded", error.kind, nil, state)
    rescue EvaluationTypeError => error
      result_payload("type_error", error.kind, nil, state)
    rescue UnsupportedSyntaxError => error
      result_payload("unsupported", error.kind, nil, state)
    rescue InputOutOfDomainError => error
      result_payload("input_out_of_domain", error.kind, nil, state)
    rescue EvaluationException => error
      result_payload("exception", error.kind, nil, state)
    rescue ZeroDivisionError => error
      result_payload("exception", "zero_division", nil, state)
    end

    def eval_node(node, env, state, depth, funcs, config)
      tick!(state, depth, config)
      unless node.is_a?(Hash) && node["kind"].is_a?(String)
        raise UnsupportedSyntaxError.new("unsupported_syntax", "node_missing_kind")
      end

      kind = node["kind"]
      case kind
      when "lit"
        charge!(state, 32 + node["value"].to_s.bytesize, config)
        node["value"]
      when "var"
        charge!(state, 16, config)
        name = node["name"].to_s
        unless env.key?(name) || env.key?(name.to_sym)
          raise InputOutOfDomainError.new("unbound_variable", "missing_input:#{name}")
        end
        env.key?(name) ? env[name] : env[name.to_sym]
      when "bin"
        charge!(state, 24, config)
        left_val = eval_node(node["left"], env, state, depth + 1, funcs, config)
        right_val = eval_node(node["right"], env, state, depth + 1, funcs, config)
        apply_bin(node["op"].to_s, left_val, right_val, config)
      when "if"
        charge!(state, 32, config)
        cond_val = eval_node(node["cond"], env, state, depth + 1, funcs, config)
        unless cond_val == true || cond_val == false
          raise EvaluationTypeError.new("type_error", "condition_not_boolean")
        end
        branch = cond_val ? node["then"] : node["else"]
        eval_node(branch, env, state, depth + 1, funcs, config)
      when "call"
        charge!(state, 32, config)
        name = node["name"].to_s
        fn = funcs[name] || funcs[name.to_sym]
        unless fn.is_a?(Hash)
          raise UnsupportedSyntaxError.new("unsupported_syntax", "unknown_function:#{name}")
        end
        args = Array(node["args"]).map do |arg|
          eval_node(arg, env, state, depth + 1, funcs, config)
        end
        param_names = Array(fn["params"]).map(&:to_s)
        if param_names.length != args.length
          raise EvaluationTypeError.new("type_error", "arity_mismatch")
        end
        call_env = env.dup
        param_names.each_with_index { |param, index| call_env[param] = args[index] }
        eval_node(fn["body"], call_env, state, depth + 1, funcs, config)
      when "list"
        charge!(state, 24 + Array(node["items"]).length * 8, config)
        Array(node["items"]).map do |item|
          eval_node(item, env, state, depth + 1, funcs, config)
        end
      when "some"
        charge!(state, 16, config)
        { "tag" => "some", "value" => eval_node(node["value"], env, state, depth + 1, funcs, config) }
      when "none"
        charge!(state, 16, config)
        { "tag" => "none", "value" => nil }
      when "option_unwrap_or"
        charge!(state, 24, config)
        option_val = eval_node(node["option"], env, state, depth + 1, funcs, config)
        unless option_val.is_a?(Hash) && %w[some none].include?(option_val["tag"])
          raise EvaluationTypeError.new("type_error", "not_an_option")
        end
        if option_val["tag"] == "some"
          option_val["value"]
        else
          eval_node(node["default"], env, state, depth + 1, funcs, config)
        end
      when "effect"
        charge!(state, 16, config)
        value = eval_node(node["value"], env, state, depth + 1, funcs, config)
        state["effects"] << node["name"].to_s
        value
      else
        raise UnsupportedSyntaxError.new("unsupported_syntax", "unsupported_node_kind:#{kind}")
      end
    end

    def apply_bin(op, left_val, right_val, config)
      unless ALLOWED_BIN_OPS.include?(op)
        raise UnsupportedSyntaxError.new("unsupported_syntax", "unsupported_operator:#{op}")
      end
      unless left_val.is_a?(Integer) && right_val.is_a?(Integer)
        raise EvaluationTypeError.new("type_error", "arithmetic_operand_not_integer")
      end
      if (op == "/" || op == "%") && right_val.zero?
        raise ZeroDivisionError, "division_by_zero"
      end

      value = case op
              when "+" then left_val + right_val
              when "-" then left_val - right_val
              when "*" then left_val * right_val
              when "/" then left_val / right_val
              when "%" then left_val % right_val
              when "==" then left_val == right_val
              when "!=" then left_val != right_val
              when "<" then left_val < right_val
              when "<=" then left_val <= right_val
              when ">" then left_val > right_val
              when ">=" then left_val >= right_val
              end

      bits = config["fixed_width_bits"]
      if bits && ARITHMETIC_OPS.include?(op) && value.is_a?(Integer)
        min_value = -(1 << (bits.to_i - 1))
        max_value = (1 << (bits.to_i - 1)) - 1
        if value < min_value || value > max_value
          raise EvaluationException.new("overflow", "fixed_width_overflow")
        end
      end
      value
    end

    def observe_program(program, input, limits: DEFAULT_LIMITS, clock: nil, funcs: {})
      env = {}
      Array(program["params"]).each do |param|
        name = param["name"].to_s
        key = input.key?(name) ? name : (input.key?(name.to_sym) ? name.to_sym : nil)
        unless key
          return {
            "status" => "input_out_of_domain",
            "error_kind" => "missing_input:#{name}",
            "value" => nil,
            "effects" => [],
            "steps" => 0,
            "memory_bytes" => 0
          }
        end
        val = input[key]
        erasure = param["erasure"]
        if erasure.is_a?(Hash)
          check = check_erasure(erasure["constraint_id"], val, erasure)
          unless check["accepted"]
            return {
              "status" => "erasure_boundary_rejected",
              "error_kind" => check["reason"],
              "value" => nil,
              "effects" => [],
              "steps" => 0,
              "memory_bytes" => 0
            }
          end
        end
        env[name] = val
      end
      evaluate_bounded(program["body"], env: env, limits: limits, clock: clock, funcs: funcs)
    end

    def compare_observations(left, right)
      differences = []
      %w[status value error_kind effects].each do |field|
        left_val = left[field]
        right_val = right[field]
        next if left_val == right_val

        differences << { "field" => field, "left" => left_val, "right" => right_val }
      end
      equivalent = differences.empty?
      success = equivalent && left["status"] == "ok" && right["status"] == "ok"
      status = if !equivalent
                 "non_equivalent"
               elsif success
                 "equivalent_ok"
               else
                 "equivalent_non_success_observation"
               end
      {
        "equivalent" => equivalent,
        "success" => success,
        "promoted_to_success" => success,
        "status" => status,
        "differences" => differences,
        "left_status" => left["status"],
        "right_status" => right["status"],
        "resource_or_failure_not_success" => !success
      }
    end

    def rewrite_first_bin(node, state, &block)
      case node
      when Array
        node.map { |child| rewrite_first_bin(child, state, &block) }
      when Hash
        if node["kind"] == "bin" && state["done"] != true
          state["done"] = true
          return block.call(deep_copy(node))
        end
        node.each_with_object({}) do |(key, val), acc|
          acc[key] = rewrite_first_bin(val, state, &block)
        end
      else
        node
      end
    end

    def apply_mutation(program, mutation)
      name = mutation.to_s
      mutated = deep_copy(program)
      case name
      when "operator_changed"
        state = { "done" => false }
        mutated["body"] = rewrite_first_bin(mutated["body"], state) do |node|
          node["op"] = node["op"] == "+" ? "-" : "+"
          node
        end
      when "right_literal_changed"
        state = { "done" => false }
        mutated["body"] = rewrite_first_bin(mutated["body"], state) do |node|
          right = node["right"]
          if right.is_a?(Hash) && right["kind"] == "lit" && right["value"].is_a?(Integer)
            right["value"] += 1
          else
            node["right"] = lit_expr(0)
          end
          node
        end
      when "argument_swapped"
        state = { "done" => false }
        mutated["body"] = rewrite_first_bin(mutated["body"], state) do |node|
          left = node["left"]
          node["left"] = node["right"]
          node["right"] = left
          node
        end
      when "constraint_dropped"
        mutated["constraints"] = []
        Array(mutated["params"]).each { |param| param.delete("erasure") if param.is_a?(Hash) }
      when "name_collision"
        params = Array(mutated["params"])
        if params.length >= 2
          params[1]["name"] = params[0]["name"]
        end
      when "unsupported_syntax"
        mutated["syntax"] = "unsupported"
      else
        raise InvalidInput, "unknown mutation #{name.inspect}"
      end
      mutated
    end

    def collect_kinds(node, acc = [])
      case node
      when Array
        node.each { |child| collect_kinds(child, acc) }
      when Hash
        acc << node["kind"].to_s if node.key?("kind")
        node.each_value { |val| collect_kinds(val, acc) }
      end
      acc
    end

    def validate_program(program)
      unless program.is_a?(Hash)
        return { "valid" => false, "status" => "unsupported", "reason" => "invalid_program", "detail" => nil }
      end
      if %w[unsupported unsupported_syntax].include?(program["syntax"].to_s)
        return { "valid" => false, "status" => "unsupported", "reason" => "unsupported_syntax", "detail" => "declared_unsupported" }
      end
      body = program["body"]
      unless body.is_a?(Hash) && body["kind"].is_a?(String)
        return { "valid" => false, "status" => "unsupported", "reason" => "unsupported_syntax", "detail" => "missing_body" }
      end

      params = Array(program["params"])
      names = params.map { |param| param.is_a?(Hash) ? param["name"].to_s : "" }
      if names.any? { |name| name.empty? || RESERVED_IDENTIFIERS.include?(name) }
        return {
          "valid" => false,
          "status" => "rejected",
          "reason" => "name_collision",
          "detail" => "reserved_or_empty_identifier"
        }
      end
      if names.uniq.length != names.length
        return {
          "valid" => false,
          "status" => "rejected",
          "reason" => "name_collision",
          "detail" => "duplicate_parameter_name"
        }
      end

      unsupported = collect_kinds(body).reject { |kind| SUPPORTED_KINDS.include?(kind) }
      unless unsupported.empty?
        return {
          "valid" => false,
          "status" => "unsupported",
          "reason" => "unsupported_syntax",
          "detail" => unsupported.uniq.sort.join(",")
        }
      end
      { "valid" => true, "status" => "ok", "reason" => nil, "detail" => nil }
    end

    def to_ruby_ast(program)
      copy = deep_copy(program)
      copy["dialect"] = "ruby"
      copy
    end

    def to_lean_ast(program)
      copy = deep_copy(program)
      copy["dialect"] = "lean"
      copy
    end

    def emit_source(ast, dialect)
      "gap10-#{dialect}:#{JSON.generate(deep_sort(ast))}"
    end

    def parse_source(source, dialect)
      prefix = "gap10-#{dialect}:"
      unless source.to_s.start_with?(prefix)
        raise UnsupportedSyntaxError.new("unsupported_syntax", "source_prefix_mismatch")
      end
      JSON.parse(source[prefix.length..])
    end

    def compile_program(program, direction:, mutations: [])
      unless DIRECTIONS.include?(direction.to_s)
        raise InvalidInput, "unknown direction #{direction.inspect}"
      end
      dir = direction.to_s
      candidate = deep_copy(program)
      Array(mutations).each { |mutation| candidate = apply_mutation(candidate, mutation) }
      validation = validate_program(candidate)
      unless validation["valid"]
        return {
          "status" => validation["status"],
          "reason" => validation["reason"],
          "detail" => validation["detail"],
          "direction" => dir,
          "program" => nil,
          "stages" => [],
          "digests" => {}
        }
      end

      if dir == "ruby_to_lean"
        parsed = candidate
        ruby_ast = to_ruby_ast(parsed)
        lean_ast = to_lean_ast(ruby_ast)
        source = emit_source(lean_ast, "lean")
        reparsed = parse_source(source, "lean")
        stages = %w[ruby_parse ruby_ast lean_ast lean_source lean_reparse]
        start_ast = parsed
        intermediate_ast = lean_ast
        end_ast = reparsed
        source_for_reparse = emit_source(reparsed, "lean")
      else
        parsed = candidate
        lean_ast = to_lean_ast(parsed)
        ruby_ast = to_ruby_ast(lean_ast)
        source = emit_source(ruby_ast, "ruby")
        reparsed = parse_source(source, "ruby")
        stages = %w[lean_parse lean_ast ruby_ast ruby_source ruby_reparse]
        start_ast = parsed
        intermediate_ast = ruby_ast
        end_ast = reparsed
        source_for_reparse = emit_source(reparsed, "ruby")
      end

      prog_digests = {
        "start_ast" => digest_of(start_ast),
        "intermediate_ast" => digest_of(intermediate_ast),
        "end_ast" => digest_of(end_ast),
        "generated_source" => Digest::SHA256.hexdigest(source),
        "reparsed_source" => Digest::SHA256.hexdigest(source_for_reparse)
      }
      {
        "status" => "ok",
        "reason" => nil,
        "detail" => nil,
        "direction" => dir,
        "program" => reparsed,
        "stages" => stages,
        "source" => source,
        "digests" => prog_digests
      }
    rescue UnsupportedSyntaxError => error
      {
        "status" => "unsupported",
        "reason" => error.kind,
        "detail" => error.detail,
        "direction" => dir,
        "program" => nil,
        "stages" => [],
        "digests" => {}
      }
    end

    def build_round_trip_binding(direction_label, forward, back)
      forward_digests = forward["digests"] || {}
      back_digests = back["digests"] || {}
      source_seed = "#{forward['source']}|#{back['source']}"
      {
        "path_kind" => "round_trip",
        "theorem" => PATHWAY_THEOREMS["round_trip"]["theorem"],
        "direction_label" => direction_label,
        "component_theorems" => [
          PATHWAY_THEOREMS["ruby_to_lean"]["theorem"],
          PATHWAY_THEOREMS["lean_to_ruby"]["theorem"]
        ],
        "proof_check" => "not_run",
        "proven" => false,
        "start_ast_digest" => forward_digests["start_ast"],
        "intermediate_ast_digest" => forward_digests["end_ast"],
        "end_ast_digest" => back_digests["end_ast"],
        "generated_source_digest" => Digest::SHA256.hexdigest(source_seed),
        "assumption" => "Lean round-trip theorem is defined but kernel proof_check was not run in this artifact; runtime evidence is tested_only."
      }
    end

    def verify_proof_binding(binding, expected_path:, expected_digests: nil)
      checks = {}
      reasons = []
      unless binding.is_a?(Hash)
        return {
          "accepted" => false,
          "status" => "rejected",
          "reason" => "missing_binding",
          "reasons" => ["missing_binding"],
          "checks" => checks
        }
      end

      proof_check = binding["proof_check"]
      checks["proof_check_passed"] = proof_check == "passed"
      unless checks["proof_check_passed"]
        reasons << case proof_check.to_s
                   when "skipped" then "proof_check_skipped"
                   when "failed" then "proof_check_failed"
                   else "proof_check_not_passed"
                   end
      end

      expected_keys = expected_path.to_s == "round_trip" ? %w[ruby_to_lean lean_to_ruby] : [expected_path.to_s]
      if expected_keys.any? { |key| !PATHWAY_THEOREMS.key?(key) }
        raise InvalidInput, "unknown expected_path #{expected_path.inspect}"
      end

      if expected_path.to_s == "round_trip"
        one_way_theorems = [
          PATHWAY_THEOREMS["ruby_to_lean"]["theorem"],
          PATHWAY_THEOREMS["lean_to_ruby"]["theorem"]
        ]
        kind_ok = binding["path_kind"] == "round_trip"
        checks["round_trip_kind"] = kind_ok
        theorem = binding["theorem"].to_s
        if !kind_ok || one_way_theorems.include?(theorem) || theorem != PATHWAY_THEOREMS["round_trip"]["theorem"]
          reasons << "one_way_theorem_reused_for_round_trip"
        end
        component_theorems = Array(binding["component_theorems"]).map(&:to_s)
        checks["component_theorems_present"] = (one_way_theorems - component_theorems).empty?
        unless checks["component_theorems_present"]
          reasons << "missing_component_theorems"
        end
      else
        specimen = PATHWAY_THEOREMS[expected_path.to_s]
        theorem_ok = binding["theorem"].to_s == specimen["theorem"] && binding["path_kind"] == "one_way"
        checks["pathway_theorem_matches"] = theorem_ok
        reasons << "pathway_theorem_mismatch" unless theorem_ok
      end

      digest_keys = %w[
        start_ast_digest intermediate_ast_digest end_ast_digest generated_source_digest
      ]
      digests_present = digest_keys.all? do |key|
        binding[key].is_a?(String) && binding[key].match?(/\A[0-9a-f]{64}\z/)
      end
      checks["digests_present"] = digests_present
      reasons << "missing_or_invalid_ast_source_digest" unless digests_present

      if expected_digests
        expected = expected_digests.each_with_object({}) { |(key, val), acc| acc[key.to_s] = val }
        mismatched = digest_keys.select do |key|
          expected.key?(key) && expected[key] != binding[key]
        end
        checks["digests_match"] = mismatched.empty?
        unless mismatched.empty?
          reasons << "ast_or_source_digest_mismatch"
        end
      end

      accepted = reasons.empty?
      {
        "accepted" => accepted,
        "status" => accepted ? "accepted" : "rejected",
        "reason" => reasons.first,
        "reasons" => reasons,
        "checks" => checks
      }
    end

    def pbt_inputs(seed_value = 10)
      offset = seed_value.to_i % 3
      [
        { "x" => 1 + offset, "flag" => true },
        { "x" => 2 + offset, "flag" => false },
        { "x" => 4 + offset, "flag" => true },
        { "x" => 3 + offset, "flag" => false }
      ]
    end

    def round_trip_suite(program, inputs:, seed: 10, limits: DEFAULT_LIMITS)
      direction_results = {}
      [
        ["ruby_to_lean", "lean_to_ruby", "ruby_to_lean_to_ruby"],
        ["lean_to_ruby", "ruby_to_lean", "lean_to_ruby_to_lean"]
      ].each do |forward_dir, back_dir, label|
        forward = compile_program(program, direction: forward_dir)
        unless forward["status"] == "ok"
          direction_results[label] = {
            "status" => forward["status"],
            "reason" => forward["reason"],
            "forward" => forward,
            "proven" => false
          }
          next
        end
        back = compile_program(forward["program"], direction: back_dir)
        unless back["status"] == "ok"
          direction_results[label] = {
            "status" => back["status"],
            "reason" => back["reason"],
            "forward" => forward,
            "back" => back,
            "proven" => false
          }
          next
        end

        rows = inputs.map do |input|
          start_obs = observe_program(program, input, limits: limits)
          end_obs = observe_program(back["program"], input, limits: limits)
          comparison = compare_observations(start_obs, end_obs)
          {
            "input" => input,
            "start_observation" => start_obs,
            "round_trip_observation" => end_obs,
            "comparison" => comparison
          }
        end
        all_equivalent = rows.all? { |row| row.dig("comparison", "equivalent") == true }
        binding = build_round_trip_binding(label, forward, back)
        binding_check = verify_proof_binding(binding, expected_path: "round_trip")
        direction_results[label] = {
          "status" => all_equivalent ? "tested_only" : "non_equivalent",
          "all_equivalent" => all_equivalent,
          "success_observation_count" => rows.count { |row| row.dig("comparison", "success") == true },
          "non_success_equivalent_count" => rows.count do |row|
            row.dig("comparison", "equivalent") == true && row.dig("comparison", "success") != true
          end,
          "inputs" => inputs,
          "rows" => rows,
          "forward_digests" => forward["digests"],
          "back_digests" => back["digests"],
          "proof_binding" => binding,
          "proof_binding_verification" => binding_check,
          "proven" => false,
          "trust_assumption" => "runtime checks are tested_only; kernel proof_check is not_run"
        }
      end

      all_ok = direction_results.values.all? { |row| row["status"] == "tested_only" }
      {
        "status" => all_ok ? "tested_only" : "failed",
        "seed" => seed,
        "inputs" => inputs,
        "fixture_id" => program["id"],
        "directions" => direction_results,
        "proven" => false,
        "proof_check" => "not_run",
        "lean_theorem_type" => "for all accepted common-subset programs and bounded inputs, observation(compile_back(compile_forward(p)), i) = observation(p, i) under declared resource limits",
        "trust_boundary" => "model evaluator and binding verifier are tested_only; Lean kernel proof and real CRuby differential run remain required gates"
      }
    end

    def deep_sum(depth, value = 1)
      return lit_expr(value) if depth <= 0
      bin_expr("+", deep_sum(depth - 1, value), lit_expr(1))
    end

    def countdown_funcs
      {
        "count" => {
          "params" => ["n"],
          "body" => {
            "kind" => "if",
            "cond" => bin_expr(">", var_expr("n"), lit_expr(0)),
            "then" => {
              "kind" => "call",
              "name" => "count",
              "args" => [bin_expr("-", var_expr("n"), lit_expr(1))]
            },
            "else" => lit_expr(0)
          }
        }
      }
    end

    def resource_probes
      step_result = evaluate_bounded(
        deep_sum(6),
        limits: { "max_steps" => 5, "max_size_bytes" => 100_000, "max_memory_bytes" => 100_000 }
      )
      depth_result = evaluate_bounded(
        { "kind" => "call", "name" => "count", "args" => [var_expr("n")] },
        env: { "n" => 10 },
        funcs: countdown_funcs,
        limits: { "max_recursion_depth" => 3, "max_steps" => 1_000, "max_size_bytes" => 100_000, "max_memory_bytes" => 100_000 }
      )
      memory_result = evaluate_bounded(
        lit_expr(1),
        limits: { "max_memory_bytes" => 8, "max_steps" => 100, "max_size_bytes" => 100_000 }
      )
      size_result = evaluate_bounded(
        lit_expr(1),
        limits: { "max_size_bytes" => 1 }
      )
      timeout_ticks = 0
      timeout_clock = lambda do
        timeout_ticks += 1
        timeout_ticks * 5.0
      end
      timeout_result = evaluate_bounded(
        lit_expr(1),
        limits: { "timeout_seconds" => 1.0 },
        clock: timeout_clock
      )
      [
        { "id" => "step_limit", "expected_kind" => "step_limit_exceeded", "result" => step_result },
        { "id" => "recursion_depth", "expected_kind" => "recursion_depth_exceeded", "result" => depth_result },
        { "id" => "memory_limit", "expected_kind" => "memory_limit_exceeded", "result" => memory_result },
        { "id" => "size_limit", "expected_kind" => "size_limit_exceeded", "result" => size_result },
        { "id" => "timeout", "expected_kind" => "timeout_exceeded", "result" => timeout_result }
      ]
    end

    def exception_probes
      zero_result = evaluate_bounded(bin_expr("/", lit_expr(1), lit_expr(0)))
      overflow_result = evaluate_bounded(
        bin_expr("+", lit_expr(127), lit_expr(1)),
        limits: { "fixed_width_bits" => 8 }
      )
      type_result = evaluate_bounded(bin_expr("+", lit_expr("a"), lit_expr(1)))
      unsupported_result = evaluate_bounded({ "kind" => "while_loop" })
      input_result = evaluate_bounded(var_expr("missing"), env: {})
      [
        { "id" => "zero_division", "expected_status" => "exception", "expected_kind" => "zero_division", "result" => zero_result },
        { "id" => "overflow", "expected_status" => "exception", "expected_kind" => "overflow", "result" => overflow_result },
        { "id" => "type_error", "expected_status" => "type_error", "expected_kind" => "type_error", "result" => type_result },
        { "id" => "unsupported_syntax", "expected_status" => "unsupported", "expected_kind" => "unsupported_syntax", "result" => unsupported_result },
        { "id" => "input_out_of_domain", "expected_status" => "input_out_of_domain", "expected_kind" => "unbound_variable", "result" => input_result }
      ]
    end

    def mutated_program(program, mutation)
      compile_program(program, direction: "ruby_to_lean", mutations: [mutation])["program"]
    end

    def self_verification(seed: 10)
      checks = {}

      matrix = guarantee_matrix
      all_statuses = matrix.fetch("paths").values.flat_map { |path| path.fetch("edges").map { |edge| edge["status"] } }
      checks["matrix_has_all_paths"] = %w[ruby_to_lean lean_to_ruby round_trip].all? { |key| matrix.fetch("paths").key?(key) }
      checks["matrix_statuses_valid"] = all_statuses.all? { |status| STATUSES.include?(status) }
      checks["matrix_no_unproven_proven_entries"] = matrix["proven_entries"].empty? && !all_statuses.include?("proven")
      checks["matrix_declares_unsupported_and_out_of_scope"] =
        all_statuses.include?("unsupported") && all_statuses.include?("out_of_scope")

      checks["erasure_nat_negative_rejected"] =
        check_erasure("nat_nonnegative", -1).fetch("accepted") == false
      fin_bound_result = check_erasure("fin_bound", 5, { "bound" => 5 })
      fin_ok_result = check_erasure("fin_bound", 4, { "bound" => 5 })
      checks["erasure_fin_upper_bound_enforced"] =
        fin_bound_result.fetch("accepted") == false &&
        fin_bound_result.fetch("detail") == "fin_upper_bound_exceeded" &&
        fin_ok_result.fetch("accepted") == true
      checks["erasure_subtype_positive_enforced"] =
        check_erasure("subtype_positive", 0).fetch("accepted") == false &&
        check_erasure("subtype_positive", 1).fetch("accepted") == true
      checks["erasure_prop_requires_contract"] =
        check_erasure("prop_predicate", true).fetch("reason") == "erased_constraint_requires_approved_contract" &&
        check_erasure("prop_predicate", true, { "contract_approved" => true, "predicate_verified" => true }).fetch("accepted") == true
      checks["erasure_unknown_constraint_rejected"] =
        check_erasure("unregistered_kind", 1).fetch("reason") == "unregistered_erasure_constraint"
      checks["erasure_type_violation_rejected"] =
        check_erasure("nat_nonnegative", "1").fetch("reason") == "erasure_type_violation"

      resource_rows = resource_probes
      resource_rows.each do |row|
        result = row.fetch("result")
        checks["resource_#{row['id']}_fail_closed"] =
          result["status"] == "resource_exceeded" &&
          result["error_kind"] == row["expected_kind"] &&
          result["value"].nil?
      end
      timeout_row = resource_rows.find { |row| row["id"] == "timeout" }
      timeout_obs = timeout_row.fetch("result")
      timeout_compare = compare_observations(timeout_obs, timeout_obs)
      checks["timeout_observation_not_success"] =
        timeout_obs["status"] == "resource_exceeded" &&
        timeout_compare["equivalent"] == true &&
        timeout_compare["success"] == false &&
        timeout_compare["status"] == "equivalent_non_success_observation"
      checks["resource_vs_ok_non_equivalent"] =
        compare_observations(timeout_obs, evaluate_bounded(lit_expr(1)))["equivalent"] == false

      exception_rows = exception_probes
      exception_rows.each do |row|
        result = row.fetch("result")
        checks["exception_#{row['id']}_classified"] =
          result["status"] == row["expected_status"] &&
          result["error_kind"] == row["expected_kind"]
      end
      zero_row = exception_rows.find { |row| row["id"] == "zero_division" }
      overflow_row = exception_rows.find { |row| row["id"] == "overflow" }
      checks["exception_kinds_non_equivalent"] =
        compare_observations(zero_row.fetch("result"), overflow_row.fetch("result"))["equivalent"] == false

      inputs = pbt_inputs(seed)
      arithmetic_suite = round_trip_suite(NEUTRAL_FIXTURE, inputs: inputs, seed: seed)
      list_suite = round_trip_suite(
        LIST_OPTION_FIXTURE,
        inputs: [{ "x" => 0, "flag" => true }, { "x" => 2, "flag" => false }, { "x" => 3, "flag" => true }],
        seed: seed
      )
      checks["neutral_arithmetic_branch_round_trip_tested_only"] = arithmetic_suite["status"] == "tested_only"
      checks["neutral_list_option_round_trip_tested_only"] = list_suite["status"] == "tested_only"
      checks["round_trip_not_claimed_proven"] =
        arithmetic_suite["proven"] == false &&
        arithmetic_suite["proof_check"] == "not_run" &&
        arithmetic_suite["directions"].values.all? { |row| row["proven"] == false }

      original_obs = observe_program(NEUTRAL_FIXTURE, { "x" => 1, "flag" => true })
      right_changed_obs = observe_program(mutated_program(NEUTRAL_FIXTURE, "right_literal_changed"), { "x" => 1, "flag" => true })
      op_changed_obs = observe_program(mutated_program(NEUTRAL_FIXTURE, "operator_changed"), { "x" => 1, "flag" => true })
      checks["right_literal_mutation_detected"] =
        compare_observations(original_obs, right_changed_obs)["equivalent"] == false
      checks["operator_mutation_detected"] =
        compare_observations(original_obs, op_changed_obs)["equivalent"] == false

      arg_program = deep_copy(NEUTRAL_FIXTURE)
      arg_program["body"] = bin_expr("-", var_expr("x"), lit_expr(1))
      arg_original = observe_program(arg_program, { "x" => 3, "flag" => true })
      arg_swapped = observe_program(mutated_program(arg_program, "argument_swapped"), { "x" => 3, "flag" => true })
      checks["argument_swap_mutation_detected"] =
        compare_observations(arg_original, arg_swapped)["equivalent"] == false

      dropped_program = mutated_program(NEUTRAL_FIXTURE, "constraint_dropped")
      constrained_obs = observe_program(NEUTRAL_FIXTURE, { "x" => -1, "flag" => true })
      dropped_obs = observe_program(dropped_program, { "x" => -1, "flag" => true })
      checks["erased_constraint_drop_detected"] =
        constrained_obs["status"] == "erasure_boundary_rejected" &&
        dropped_obs["status"] == "ok" &&
        compare_observations(constrained_obs, dropped_obs)["equivalent"] == false

      collision_compile = compile_program(NEUTRAL_FIXTURE, direction: "ruby_to_lean", mutations: ["name_collision"])
      checks["name_collision_rejected"] =
        collision_compile["status"] == "rejected" && collision_compile["reason"] == "name_collision"
      unsupported_compile = compile_program(NEUTRAL_FIXTURE, direction: "ruby_to_lean", mutations: ["unsupported_syntax"])
      checks["unsupported_syntax_rejected"] =
        unsupported_compile["status"] == "unsupported" && unsupported_compile["reason"] == "unsupported_syntax"
      worker_ok = validate_worker_call(%w[Int String], [1, "ok"])
      worker_swapped = validate_worker_call(%w[Int String], ["ok", 1])
      checks["worker_argument_swap_rejected"] =
        worker_ok["accepted"] == true &&
        worker_swapped["accepted"] == false &&
        worker_swapped["reason"] == "argument_type_boundary_violation"

      digest_a = "a" * 64
      synthetic_binding = {
        "path_kind" => "round_trip",
        "theorem" => PATHWAY_THEOREMS["round_trip"]["theorem"],
        "component_theorems" => [
          PATHWAY_THEOREMS["ruby_to_lean"]["theorem"],
          PATHWAY_THEOREMS["lean_to_ruby"]["theorem"]
        ],
        "proof_check" => "passed",
        "start_ast_digest" => digest_a,
        "intermediate_ast_digest" => digest_a,
        "end_ast_digest" => digest_a,
        "generated_source_digest" => digest_a
      }
      checks["proof_binding_verifier_accepts_complete_synthetic_contract"] =
        verify_proof_binding(synthetic_binding, expected_path: "round_trip")["accepted"] == true
      one_way_binding = deep_copy(synthetic_binding).merge(
        "path_kind" => "one_way",
        "theorem" => PATHWAY_THEOREMS["ruby_to_lean"]["theorem"]
      )
      checks["one_way_theorem_reuse_rejected"] =
        verify_proof_binding(one_way_binding, expected_path: "round_trip")["reason"] == "one_way_theorem_reused_for_round_trip"
      checks["skipped_proof_check_rejected"] =
        verify_proof_binding(deep_copy(synthetic_binding).merge("proof_check" => "skipped"), expected_path: "round_trip")["reason"] == "proof_check_skipped"
      checks["failed_proof_check_rejected"] =
        verify_proof_binding(deep_copy(synthetic_binding).merge("proof_check" => "failed"), expected_path: "round_trip")["reason"] == "proof_check_failed"
      checks["validated_without_passed_rejected"] =
        verify_proof_binding(deep_copy(synthetic_binding).merge("proof_check" => "validated"), expected_path: "round_trip")["reason"] == "proof_check_not_passed"
      checks["digest_mismatch_rejected"] =
        verify_proof_binding(
          synthetic_binding,
          expected_path: "round_trip",
          expected_digests: { "start_ast_digest" => "b" * 64 }
        )["reason"] == "ast_or_source_digest_mismatch"

      all_passed = checks.values.all? { |val| val == true }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "seed" => seed,
        "status" => all_passed ? "tested_only" : "failed",
        "proven" => false,
        "proof_check" => "not_run",
        "proof_status_note" => "No Lean kernel proof_check was run in this artifact; tested_only checks pass and proven remains false.",
        "checks" => checks,
        "failed_checks" => checks.reject { |_key, val| val == true }.keys,
        "matrix" => matrix,
        "resource_probes" => resource_rows,
        "exception_probes" => exception_rows,
        "round_trip" => {
          "arithmetic_branch" => arithmetic_suite,
          "list_option" => list_suite
        },
        "trust_boundary" => "Ruby model evaluator, verifier metadata logic and CLI are TCB for tested_only claims; real Lean kernel, CRuby differential harness and #84 synchronization remain external gates."
      }
    end
  end
end
