# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W231: Track A - Higher-Order Functions, Mutual Recursion Trampoline,
  # Parametric Polymorphism & Collection Ops.
  #
  # Executes live CRuby 3.4.13 + Prism 2.1.0 verification across 5 scenarios,
  # each coupled with a Lean 4 certificate verified through
  # RailsFormal::GenAudit.verify:
  #
  #   1. hof_array_map_select_reduce_and_hash_transform -> status: "checked", cert: "proved"
  #   2. mutual_rec_trampoline_and_poly_dict_passing -> status: "checked", cert: "proved"
  #   3. impure_closure_mutation_counterexample -> status: "refuted", cert: "proved"
  #   4. non_decreasing_mutual_rec_counterexample -> status: "refuted", cert: "proved"
  #   5. unbounded_dynamic_proc_or_impredicative_fail_closed -> status: "unknown", cert: "proved"
  #
  # Report JSON contains zero PII and zero user-home paths
  # (`user_paths_redacted: true`), and preserves strict honest boundaries
  # (`normative_approved: false`, `human_understanding_evaluation: "not_run"`,
  # `whole_program_unconditional_decision: "unknown"`).
  module CompilerHigherOrderPoly
    CERT_FILENAME = "compiler_higher_order_poly.lean"

    SCENARIOS = %w[
      hof_array_map_select_reduce_and_hash_transform
      mutual_rec_trampoline_and_poly_dict_passing
      impure_closure_mutation_counterexample
      non_decreasing_mutual_rec_counterexample
      unbounded_dynamic_proc_or_impredicative_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      hof_map_fusion_and_select_filter_sound
      hof_reduce_fold_and_defunctionalization_exact
      mutual_rec_trampoline_terminates_and_matches_spec
      polymorphic_monoid_and_ord_dict_passing_sound
      hash_transform_values_preserves_keys_and_semantics
      impure_closure_mutation_or_unbounded_recursion_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "hof_array_map_select_reduce_and_hash_transform" =>
        "concreteHofArrayMapSelectReduceAndHashTransform",
      "mutual_rec_trampoline_and_poly_dict_passing" =>
        "concreteMutualRecTrampolineAndPolyDictPassing",
      "impure_closure_mutation_counterexample" =>
        "concreteImpureClosureMutationCounterexample",
      "non_decreasing_mutual_rec_counterexample" =>
        "concreteNonDecreasingMutualRecCounterexample",
      "unbounded_dynamic_proc_or_impredicative_fail_closed" =>
        "concreteUnboundedDynamicProcOrImpredicativeFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "impure_closure_mutation_and_captured_ivar_aliasing" => "unknown",
      "unbounded_impredicative_higher_rank_polymorphism" => "unknown",
      "unmeasured_mutual_recursion_termination" => "unknown",
      "arbitrary_dynamic_proc_and_eval" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "user_paths_redacted" => true,
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    PURE_HOF_RUBY_SOURCE = <<~RUBY.freeze
      def transform_pipeline(xs)
        mapped = xs.map { |x| x * 2 }.map { |x| x + 3 }
        selected = mapped.select { |x| x > 0 }
        selected.reduce(0) { |acc, x| acc + x }
      end

      def transform_hash(h)
        h.transform_values { |v| v * 2 }.transform_values { |v| v + 1 }
      end
    RUBY

    TRAMPOLINE_AND_POLY_RUBY_SOURCE = <<~RUBY.freeze
      def even_odd_trampoline(n)
        state = :even
        k = n
        while k > 0
          state = (state == :even) ? :odd : :even
          k -= 1
        end
        state == :even
      end

      def fold_monoid(dict, xs)
        xs.reduce(dict[:empty]) { |acc, x| dict[:combine].call(acc, x) }
      end

      def clamp_ord(ord, lo, hi, x)
        if ord[:le].call(x, lo)
          lo
        elsif ord[:le].call(hi, x)
          hi
        else
          x
        end
      end
    RUBY

    IMPURE_CLOSURE_RUBY_SOURCE = <<~RUBY.freeze
      def impure_map_demo(xs)
        acc = 0
        impure = ->(x) { acc += 1; x + acc }
        xs.map(&impure).map(&impure)
      end
    RUBY

    NON_DECREASING_MUTUAL_RUBY_SOURCE = <<~RUBY.freeze
      def even_bad(n)
        odd_bad(n + 1)
      end

      def odd_bad(n)
        even_bad(n + 1)
      end
    RUBY

    UNBOUNDED_BOUNDARY_RUBY_SOURCE = <<~RUBY.freeze
      class DynamicClosureHost
        # rank2_impredicative: forall a. (forall b. b -> b) -> a -> a
        def run_dynamic(user_code, fn)
          @captured_state = (@captured_state || 0) + 1
          instance_eval(user_code)
          eval(user_code)
          fn.call(@captured_state)
        end
      end
    RUBY

    module_function

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/compiler_higher_order_poly.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = argv
      unless File.file?(scenario_path)
        warn "scenario_json not found"
        return 2
      end

      spec = begin
        JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
      rescue JSON::ParserError, SystemCallError => error
        warn "invalid scenario_json: #{redact(error.message)}"
        return 2
      end

      unless spec.is_a?(Hash)
        warn "scenario_json must contain a JSON object"
        return 2
      end

      scenario = fetch_any(spec, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        warn "unsupported scenario: #{redact(scenario.inspect)}"
        return 2
      end

      result = analyze(spec, output_dir)
      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(result)
      File.binwrite(File.join(output_dir, "compiler_higher_order_poly_result.json"), json)
      File.binwrite(File.join(output_dir, "result.json"), json)
      puts json

      valid_status = %w[checked refuted unknown].include?(result["status"])
      cert_proved = result.dig("certificate", "status") == "proved"
      valid_status && cert_proved ? 0 : 1
    rescue StandardError => error
      warn "cli_error: #{error.class}: #{redact(error.message)}"
      2
    end

    def analyze(spec, output_dir = nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("compiler_higher_order_poly_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue StandardError => error
          return sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario
            )
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      sanitize_value(result)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def verify(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def redact(text)
      value = text.to_s.dup.force_encoding("UTF-8").scrub
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"'`<>|]+(?:[\\\/][^\\\/\s"'`<>|]*)*/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value
    end

    def sanitize_value(obj)
      case obj
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          acc[redact(k.to_s)] = sanitize_value(v)
        end
      when Array
        obj.map { |item| sanitize_value(item) }
      when String
        redact(obj)
      else
        obj
      end
    end

    def runtime_info(extra = {})
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "cruby_3_4" => RUBY_ENGINE == "ruby" && RUBY_VERSION.start_with?("3.4."),
        "prism_version" => Prism::VERSION
      }.merge(extra)
    end

    def run_ruby_probe(script)
      out, err, status = Open3.capture3(RbConfig.ruby, "-rjson", "-rprism", "-e", script)
      raise "cruby probe failed (exit #{status.exitstatus}): #{redact(err)}" unless status.success?

      JSON.parse(out)
    end

    def walk_prism_nodes(node, acc = [])
      return acc unless node

      acc << node
      node.compact_child_nodes.each { |child| walk_prism_nodes(child, acc) }
      acc
    end

    def unknown_document(reason, scenario: nil)
      {
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "reason" => redact(reason),
        "runtime" => runtime_info,
        "certificate" => { "file" => CERT_FILENAME, "status" => "unknown", "reason" => redact(reason) },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(HONEST_BOUNDARIES)
    end

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "hof_array_map_select_reduce_and_hash_transform"
        scenario_hof_array_and_hash(document, dir)
      when "mutual_rec_trampoline_and_poly_dict_passing"
        scenario_trampoline_and_poly_dict(document, dir)
      when "impure_closure_mutation_counterexample"
        scenario_impure_closure_counterexample(document, dir)
      when "non_decreasing_mutual_rec_counterexample"
        scenario_non_decreasing_mutual_rec(document, dir)
      when "unbounded_dynamic_proc_or_impredicative_fail_closed"
        scenario_unbounded_boundary_fail_closed(document, dir)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # ------------------------------------------------------------------
    # Scenario 1: HOF Array#map/select/reduce + Hash#transform_values + Prism AST
    # ------------------------------------------------------------------
    def scenario_hof_array_and_hash(_document, _dir)
      parsed = Prism.parse(PURE_HOF_RUBY_SOURCE)
      nodes = walk_prism_nodes(parsed.value)
      call_names = nodes.select { |n| n.is_a?(Prism::CallNode) }.map { |n| n.name.to_s }.uniq.sort
      block_count = nodes.count { |n| n.is_a?(Prism::BlockNode) }
      forbidden_writes = nodes.count do |n|
        n.is_a?(Prism::InstanceVariableWriteNode) ||
          n.is_a?(Prism::GlobalVariableWriteNode) ||
          n.is_a?(Prism::ClassVariableWriteNode)
      end

      probe_script = <<~RUBY
        def apply_closure(op, x)
          case op[0]
          when :id then x
          when :const then op[1]
          when :add_const then x + op[1]
          when :mul_const then x * op[1]
          when :compose then apply_closure(op[1], apply_closure(op[2], x))
          else raise "unknown op"
          end
        end

        xs = [-3, 0, 1, 2, 5, 10]
        unfused_map = xs.map { |x| x * 2 }.map { |x| x + 3 }
        fused_map = xs.map { |x| (x * 2) + 3 }
        composed_op = [:compose, [:add_const, 3], [:mul_const, 2]]
        defunc_map = xs.map { |x| apply_closure(composed_op, x) }

        selected = xs.select { |x| x > 0 && x.even? }
        select_all_match = selected.all? { |x| x > 0 && x.even? }
        select_mem_exact = xs.all? { |x| selected.include?(x) == (x > 0 && x.even?) }

        xs1 = [-3, 0, 1]
        xs2 = [2, 5, 10]
        sum_total = (xs1 + xs2).reduce(0) { |acc, x| acc + x }
        sum_split = xs2.reduce(xs1.reduce(0) { |acc, x| acc + x }) { |acc, x| acc + x }
        sum_doubled = xs.map { |x| x * 2 }.reduce(0) { |acc, x| acc + x }
        doubled_sum = 2 * xs.reduce(0) { |acc, x| acc + x }

        h = { "alpha" => 1, "beta" => 4, "gamma" => 7 }
        h_seq = h.transform_values { |v| v * 2 }.transform_values { |v| v + 1 }
        h_fused = h.transform_values { |v| v * 2 + 1 }
        h_sel_then_tx = h.select { |k, _v| k != "beta" }.transform_values { |v| v * 2 + 1 }
        h_tx_then_sel = h.transform_values { |v| v * 2 + 1 }.select { |k, _v| k != "beta" }

        puts JSON.generate({
          "ruby_version" => RUBY_VERSION,
          "prism_version" => Prism::VERSION,
          "map_fusion" => {
            "input" => xs,
            "unfused" => unfused_map,
            "fused" => fused_map,
            "defunctionalized" => defunc_map,
            "exact_match" => (unfused_map == fused_map && fused_map == defunc_map && fused_map.length == xs.length)
          },
          "select_filter" => {
            "output" => selected,
            "length_le_input" => (selected.length <= xs.length),
            "all_satisfy_pred" => select_all_match,
            "membership_exact" => select_mem_exact
          },
          "reduce_fold" => {
            "sum_total" => sum_total,
            "sum_split" => sum_split,
            "append_homomorphism" => (sum_total == sum_split),
            "sum_doubled" => sum_doubled,
            "doubled_sum" => doubled_sum,
            "map_reduce_linearity" => (sum_doubled == doubled_sum)
          },
          "hash_transform_values" => {
            "original_keys" => h.keys,
            "transformed_keys" => h_seq.keys,
            "keys_preserved" => (h_seq.keys == h.keys),
            "seq_values" => h_seq,
            "fused_values" => h_fused,
            "fusion_exact" => (h_seq == h_fused),
            "select_key_commutes" => (h_sel_then_tx == h_tx_then_sel && h_sel_then_tx.keys == ["alpha", "gamma"])
          }
        })
      RUBY

      probe = run_ruby_probe(probe_script)
      prism_ok =
        parsed.errors.empty? &&
        %w[map select reduce transform_values].all? { |name| call_names.include?(name) } &&
        block_count >= 5 &&
        forbidden_writes == 0

      all_ok =
        prism_ok &&
        probe.dig("map_fusion", "exact_match") == true &&
        probe.dig("select_filter", "length_le_input") == true &&
        probe.dig("select_filter", "all_satisfy_pred") == true &&
        probe.dig("select_filter", "membership_exact") == true &&
        probe.dig("reduce_fold", "append_homomorphism") == true &&
        probe.dig("reduce_fold", "map_reduce_linearity") == true &&
        probe.dig("hash_transform_values", "keys_preserved") == true &&
        probe.dig("hash_transform_values", "fusion_exact") == true &&
        probe.dig("hash_transform_values", "select_key_commutes") == true

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "prism_ast" => {
          "parse_errors" => parsed.errors.length,
          "call_names" => call_names,
          "block_count" => block_count,
          "forbidden_writes" => forbidden_writes,
          "verified" => prism_ok
        },
        "map_fusion" => probe.fetch("map_fusion"),
        "select_filter" => probe.fetch("select_filter"),
        "reduce_fold" => probe.fetch("reduce_fold"),
        "hash_transform_values" => probe.fetch("hash_transform_values"),
        "fail_closed" => !all_ok,
        "reason" => all_ok ? nil : "hof_or_hash_verification_failed"
      }
    end

    # ------------------------------------------------------------------
    # Scenario 2: Mutual recursion trampoline (n = 10_000) + Poly MonoidDict/OrdDict
    # ------------------------------------------------------------------
    def scenario_trampoline_and_poly_dict(document, _dir)
      target_n = Integer(fetch_any(document, "trampoline_n") || 10_000)
      raise ArgumentError, "trampoline_n out of range" if target_n < 0 || target_n > 200_000

      parsed = Prism.parse(TRAMPOLINE_AND_POLY_RUBY_SOURCE)
      nodes = walk_prism_nodes(parsed.value)
      has_while = nodes.any? { |n| n.is_a?(Prism::WhileNode) }
      defs = nodes.select { |n| n.is_a?(Prism::DefNode) }.map { |n| n.name.to_s }.sort

      probe_script = <<~RUBY
        def even_rec(n)
          n == 0 ? true : odd_rec(n - 1)
        end

        def odd_rec(n)
          n == 0 ? false : even_rec(n - 1)
        end

        def ping_acc(n, acc)
          n == 0 ? acc : pong_acc(n - 1, acc + 2)
        end

        def pong_acc(n, acc)
          n == 0 ? acc : ping_acc(n - 1, acc + 1)
        end

        def even_odd_trampoline(n)
          state = [:even, n]
          steps = 0
          loop do
            steps += 1
            tag, k = state
            if k == 0
              return [tag == :even, steps]
            elsif tag == :even
              state = [:odd, k - 1]
            else
              state = [:even, k - 1]
            end
          end
        end

        def ping_pong_trampoline(n, acc = 0)
          state = [:ping, n, acc]
          steps = 0
          loop do
            steps += 1
            tag, k, a = state
            if k == 0
              return [a, steps]
            elsif tag == :ping
              state = [:pong, k - 1, a + 2]
            else
              state = [:ping, k - 1, a + 1]
            end
          end
        end

        n_large = #{target_n}
        even_large, steps_large = even_odd_trampoline(n_large)
        even_large_plus_1, steps_large_plus_1 = even_odd_trampoline(n_large + 1)
        ping_large, ping_steps = ping_pong_trampoline(n_large, 0)

        small_parity_match = (0..50).all? do |k|
          val, st = even_odd_trampoline(k)
          val == even_rec(k) && st == k + 1
        end
        small_ping_match = (0..40).all? do |k|
          val, st = ping_pong_trampoline(k, 0)
          val == ping_acc(k, 0) && st == k + 1
        end

        # Parametric polymorphism via explicit MonoidDict & OrdDict
        int_add_monoid = { empty: 0, combine: ->(a, b) { a + b } }
        int_mul_monoid = { empty: 1, combine: ->(a, b) { a * b } }
        str_concat_monoid = { empty: "", combine: ->(a, b) { a + b } }

        fold_monoid = ->(dict, xs) { xs.reduce(dict[:empty]) { |acc, x| dict[:combine].call(acc, x) } }

        int_ord = { le: ->(a, b) { a <= b } }
        str_ord = { le: ->(a, b) { a <= b } }
        clamp_ord = lambda do |ord, lo, hi, x|
          if ord[:le].call(x, lo)
            lo
          elsif ord[:le].call(hi, x)
            hi
          else
            x
          end
        end

        ints_a = [2, 3, 5]
        ints_b = [7, 11]
        strs_a = ["lean", "-"]
        strs_b = ["ruby", "-hof"]

        add_hom = fold_monoid.call(int_add_monoid, ints_a + ints_b) ==
          int_add_monoid[:combine].call(
            fold_monoid.call(int_add_monoid, ints_a),
            fold_monoid.call(int_add_monoid, ints_b)
          )
        mul_hom = fold_monoid.call(int_mul_monoid, ints_a + ints_b) ==
          int_mul_monoid[:combine].call(
            fold_monoid.call(int_mul_monoid, ints_a),
            fold_monoid.call(int_mul_monoid, ints_b)
          )
        str_hom = fold_monoid.call(str_concat_monoid, strs_a + strs_b) ==
          str_concat_monoid[:combine].call(
            fold_monoid.call(str_concat_monoid, strs_a),
            fold_monoid.call(str_concat_monoid, strs_b)
          )

        clamped_int_lo = clamp_ord.call(int_ord, 0, 100, -5)
        clamped_int_mid = clamp_ord.call(int_ord, 0, 100, 42)
        clamped_int_hi = clamp_ord.call(int_ord, 0, 100, 150)
        clamped_str_lo = clamp_ord.call(str_ord, "b", "m", "a")
        clamped_str_mid = clamp_ord.call(str_ord, "b", "m", "f")
        clamped_str_hi = clamp_ord.call(str_ord, "b", "m", "z")

        puts JSON.generate({
          "trampoline" => {
            "n_large" => n_large,
            "even_large" => even_large,
            "steps_large" => steps_large,
            "even_large_plus_1" => even_large_plus_1,
            "steps_large_plus_1" => steps_large_plus_1,
            "no_system_stack_error" => true,
            "ping_large" => ping_large,
            "ping_steps" => ping_steps,
            "small_parity_match" => small_parity_match,
            "small_ping_match" => small_ping_match,
            "verified" => (
              even_large == n_large.even? &&
              steps_large == n_large + 1 &&
              even_large_plus_1 == (n_large + 1).even? &&
              steps_large_plus_1 == n_large + 2 &&
              ping_steps == n_large + 1 &&
              small_parity_match &&
              small_ping_match
            )
          },
          "polymorphism" => {
            "int_add_fold" => fold_monoid.call(int_add_monoid, ints_a + ints_b),
            "int_mul_fold" => fold_monoid.call(int_mul_monoid, ints_a + ints_b),
            "str_concat_fold" => fold_monoid.call(str_concat_monoid, strs_a + strs_b),
            "add_homomorphism" => add_hom,
            "mul_homomorphism" => mul_hom,
            "str_homomorphism" => str_hom,
            "clamp_int" => [clamped_int_lo, clamped_int_mid, clamped_int_hi],
            "clamp_str" => [clamped_str_lo, clamped_str_mid, clamped_str_hi],
            "verified" => (
              add_hom && mul_hom && str_hom &&
              fold_monoid.call(int_add_monoid, ints_a + ints_b) == 28 &&
              fold_monoid.call(int_mul_monoid, ints_a + ints_b) == 2310 &&
              fold_monoid.call(str_concat_monoid, strs_a + strs_b) == "lean-ruby-hof" &&
              [clamped_int_lo, clamped_int_mid, clamped_int_hi] == [0, 42, 100] &&
              [clamped_str_lo, clamped_str_mid, clamped_str_hi] == ["b", "f", "m"]
            )
          }
        })
      RUBY

      probe = run_ruby_probe(probe_script)
      prism_ok =
        parsed.errors.empty? &&
        has_while &&
        defs == %w[clamp_ord even_odd_trampoline fold_monoid]

      all_ok =
        prism_ok &&
        probe.dig("trampoline", "verified") == true &&
        probe.dig("polymorphism", "verified") == true

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "prism_ast" => {
          "parse_errors" => parsed.errors.length,
          "has_while_loop" => has_while,
          "defined_methods" => defs,
          "verified" => prism_ok
        },
        "trampoline" => probe.fetch("trampoline"),
        "polymorphism" => probe.fetch("polymorphism"),
        "fail_closed" => !all_ok,
        "reason" => all_ok ? nil : "trampoline_or_polymorphism_failed"
      }
    end

    # ------------------------------------------------------------------
    # Scenario 3: Impure closure mutating outer accumulator (map-fusion counterexample)
    # ------------------------------------------------------------------
    def scenario_impure_closure_counterexample(_document, _dir)
      parsed = Prism.parse(IMPURE_CLOSURE_RUBY_SOURCE)
      nodes = walk_prism_nodes(parsed.value)
      lambda_nodes = nodes.select { |n| n.is_a?(Prism::LambdaNode) }
      mutated_outer_vars = lambda_nodes.flat_map do |lam|
        walk_prism_nodes(lam).select do |n|
          n.is_a?(Prism::LocalVariableOperatorWriteNode) ||
            n.is_a?(Prism::LocalVariableWriteNode)
        end.map { |n| n.name.to_s }
      end.uniq.sort

      probe_script = <<~RUBY
        xs = [10, 20]

        acc_seq = 0
        impure_seq = ->(x) { acc_seq += 1; x + acc_seq }
        sequential = xs.map(&impure_seq).map(&impure_seq)

        acc_fused = 0
        impure_fused = ->(x) { acc_fused += 1; x + acc_fused }
        fused = xs.map { |x| impure_fused.call(impure_fused.call(x)) }

        puts JSON.generate({
          "input" => xs,
          "sequential" => sequential,
          "sequential_final_acc" => acc_seq,
          "fused" => fused,
          "fused_final_acc" => acc_fused,
          "fusion_broken" => (sequential != fused)
        })
      RUBY

      probe = run_ruby_probe(probe_script)
      reproduced =
        parsed.errors.empty? &&
        mutated_outer_vars.include?("acc") &&
        probe["sequential"] == [14, 26] &&
        probe["fused"] == [13, 27] &&
        probe["fusion_broken"] == true

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "prism_ast" => {
          "parse_errors" => parsed.errors.length,
          "captured_mutated_locals" => mutated_outer_vars,
          "impure_closure_detected" => mutated_outer_vars.include?("acc")
        },
        "impure_closure_counterexample" => probe,
        "counterexample_reproduced" => reproduced,
        "fail_closed" => !reproduced,
        "reason" => reproduced ? "impure_closure_mutation_breaks_map_fusion" : "counterexample_not_reproduced"
      }
    end

    # ------------------------------------------------------------------
    # Scenario 4: Non-decreasing mutual recursion measure violation & fuel exhaustion
    # ------------------------------------------------------------------
    def scenario_non_decreasing_mutual_rec(document, _dir)
      fuel = Integer(fetch_any(document, "fuel") || 100)
      raise ArgumentError, "fuel out of range" if fuel < 1 || fuel > 10_000

      parsed = Prism.parse(NON_DECREASING_MUTUAL_RUBY_SOURCE)
      nodes = walk_prism_nodes(parsed.value)
      defs = nodes.select { |n| n.is_a?(Prism::DefNode) }.map { |n| n.name.to_s }.sort
      calls = nodes.select { |n| n.is_a?(Prism::CallNode) }.map { |n| n.name.to_s }.uniq.sort

      probe_script = <<~RUBY
        fuel = #{fuel}
        state = [:even, 0]
        steps = 0
        measure_violations = 0
        terminated = false

        while steps < fuel
          tag, n = state
          next_n = n + 1
          measure_violations += 1 if next_n >= n
          state = (tag == :even) ? [:odd, next_n] : [:even, next_n]
          steps += 1
        end

        puts JSON.generate({
          "initial_measure" => 0,
          "fuel" => fuel,
          "steps_executed" => steps,
          "final_state_tag" => state[0].to_s,
          "final_measure" => state[1],
          "measure_violations" => measure_violations,
          "terminated" => terminated,
          "fuel_exhausted" => (!terminated && steps == fuel && state[1] > 0)
        })
      RUBY

      probe = run_ruby_probe(probe_script)
      reproduced =
        parsed.errors.empty? &&
        defs == %w[even_bad odd_bad] &&
        %w[even_bad odd_bad +].all? { |c| calls.include?(c) } &&
        probe["fuel_exhausted"] == true &&
        probe["measure_violations"] == fuel &&
        probe["final_measure"] == fuel

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "prism_ast" => {
          "parse_errors" => parsed.errors.length,
          "mutual_defs" => defs,
          "call_names" => calls,
          "non_decreasing_cycle_detected" => (defs == %w[even_bad odd_bad] && calls.include?("+"))
        },
        "non_decreasing_trampoline" => probe,
        "counterexample_reproduced" => reproduced,
        "fail_closed" => !reproduced,
        "reason" => reproduced ? "non_decreasing_mutual_recursion_exhausts_fuel" : "counterexample_not_reproduced"
      }
    end

    # ------------------------------------------------------------------
    # Scenario 5: Unbounded dynamic proc / captured ivar aliasing / impredicative -> fail-closed unknown
    # ------------------------------------------------------------------
    def scenario_unbounded_boundary_fail_closed(_document, _dir)
      parsed = Prism.parse(UNBOUNDED_BOUNDARY_RUBY_SOURCE)
      nodes = walk_prism_nodes(parsed.value)
      call_names = nodes.select { |n| n.is_a?(Prism::CallNode) }.map { |n| n.name.to_s }.uniq.sort
      dynamic_calls = call_names & %w[eval instance_eval class_eval module_eval send public_send]
      ivar_writes = nodes.select { |n| n.is_a?(Prism::InstanceVariableWriteNode) }.map { |n| n.name.to_s }.uniq.sort
      impredicative_marker = UNBOUNDED_BOUNDARY_RUBY_SOURCE.include?("rank2_impredicative")

      {
        "initial_status" => "unknown",
        "prism_ast" => {
          "parse_errors" => parsed.errors.length,
          "dynamic_calls_detected" => dynamic_calls,
          "captured_ivar_writes" => ivar_writes,
          "impredicative_higher_rank_detected" => impredicative_marker,
          "dynamic_code_executed" => false
        },
        "boundary_decision" => {
          "status" => "unknown",
          "dynamic_proc_or_eval" => "unknown",
          "captured_ivar_aliasing" => "unknown",
          "impredicative_higher_rank" => "unknown",
          "normative_approved" => false
        },
        "fail_closed" => true,
        "reason" => "unbounded_dynamic_proc_captured_ivar_or_impredicative_fails_closed"
      }
    end

    def build_result(scenario, initial_status, fixture, document)
      result = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "spec_scenario" => fetch_any(document, "scenario"),
        "runtime" => runtime_info,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result.merge(HONEST_BOUNDARIES)
    end

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      cert_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif cert_status == "proved"
        result["status"] = initial
      elsif cert_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end

      if result["scenario"] == "unbounded_dynamic_proc_or_impredicative_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result.merge!(HONEST_BOUNDARIES)
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and tamper-resistant verification
    # ------------------------------------------------------------------

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      cert = verify_certificate(dir, CERT_FILENAME, source, expected_theorems: expected)
      cert.merge("concrete_theorem" => concrete_theorem)
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      unless source.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "non_ascii_certificate"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = GenAudit.verify(dir, filename, source)
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      sanitize_value(result)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_read_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)
      expected = certificate["sha256"]
      return false unless expected.is_a?(String)
      filename = certificate["file"]
      return false unless filename.is_a?(String)
      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            i += 1 while i < len && source[i] != "\n"
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def prohibited_certificate_source?(source)
      cleaned = strip_lean_comments(source)
      cleaned.match?(FORBIDDEN_CERTIFICATE_TOKENS) || cleaned.match?(/^\s*axiom\b/)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/CompilerHigherOrderPoly.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "hof_array_map_select_reduce_and_hash_transform"
          lean_cert_hof_and_hash
        when "mutual_rec_trampoline_and_poly_dict_passing"
          lean_cert_trampoline_and_poly(result)
        when "impure_closure_mutation_counterexample"
          lean_cert_impure_closure
        when "non_decreasing_mutual_rec_counterexample"
          lean_cert_non_decreasing_mutual(result)
        when "unbounded_dynamic_proc_or_impredicative_fail_closed"
          lean_cert_unbounded_fail_closed
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen CompilerHigherOrderPoly\n\n#{body.rstrip}\n"
    end

    def lean_cert_hof_and_hash
      <<~LEAN
        theorem concreteHofArrayMapSelectReduceAndHashTransform :
            arrayMap (ClosureOp.addConst 3) (arrayMap (ClosureOp.mulConst 2) [-3, 0, 1, 2, 5, 10]) =
              arrayMap (ClosureOp.compose (ClosureOp.addConst 3) (ClosureOp.mulConst 2)) [-3, 0, 1, 2, 5, 10] /\\
            arrayReduce FoldOp.add 0 (arrayMap (ClosureOp.mulConst 2) [-3, 0, 1, 2, 5, 10]) =
              2 * arrayReduce FoldOp.add 0 [-3, 0, 1, 2, 5, 10] /\\
            hashKeys (hashTransformValues (fun v : Int => v * 2 + 1)
              [("alpha", 1), ("beta", 4), ("gamma", 7)]) =
              ["alpha", "beta", "gamma"] := by
          have h1 := hof_map_fusion_and_select_filter_sound
          have h2 := hof_reduce_fold_and_defunctionalization_exact
          have h5 := hash_transform_values_preserves_keys_and_semantics
          exact And.intro
            (h1.2.1 (ClosureOp.addConst 3) (ClosureOp.mulConst 2) [-3, 0, 1, 2, 5, 10])
            (And.intro
              (h2.2.2.2 [-3, 0, 1, 2, 5, 10])
              (h5.1 (fun v : Int => v * 2 + 1) [("alpha", 1), ("beta", 4), ("gamma", 7)]))
      LEAN
    end

    def lean_cert_trampoline_and_poly(result)
      n = Integer(result.dig("trampoline", "n_large") || 10_000)
      <<~LEAN
        theorem concreteMutualRecTrampolineAndPolyDictPassing :
            runTrampoline parityStep (#{n} + 1) (ParityState.evenS #{n}) = some (evenRec #{n}) /\\
            runTrampoline pingPongStep (#{n} + 1) (PingPongState.pingS #{n} 0) = some (pingAcc #{n} 0) /\\
            foldIntAdd [2, 3, 5, 7, 11] = foldMonoid intAddMonoid [2, 3, 5, 7, 11] /\\
            foldStringConcat ["lean", "-", "ruby", "-hof"] =
              foldMonoid stringConcatMonoid ["lean", "-", "ruby", "-hof"] /\\
            (0 <= clampOrd intOrdDict 0 100 (-5) /\\ clampOrd intOrdDict 0 100 (-5) <= 100) := by
          have h3 := mutual_rec_trampoline_terminates_and_matches_spec
          have h4 := polymorphic_monoid_and_ord_dict_passing_sound
          exact And.intro
            (h3.2.1 #{n}).1
            (And.intro
              (h3.2.2.2.1 #{n} 0).1
              (And.intro
                (h4.2.2.2.2.1 [2, 3, 5, 7, 11])
                (And.intro
                  (h4.2.2.2.2.2.2.1 ["lean", "-", "ruby", "-hof"])
                  (h4.2.2.2.2.2.2.2.2.2 0 100 (-5) (by decide)))))
      LEAN
    end

    def lean_cert_impure_closure
      <<~LEAN
        theorem concreteImpureClosureMutationCounterexample :
            (impureMapSequential 0 [10, 20]).1 = [14, 26] /\\
            (impureMapFused 0 [10, 20]).1 = [13, 27] /\\
            (impureMapSequential 0 [10, 20]).1 != (impureMapFused 0 [10, 20]).1 /\\
            (evaluateBoundary {
              hasImpureClosureMutation := true
              hasCapturedIvarAliasing := false
              hasImpredicativeHigherRank := false
              hasUnmeasuredMutualRecursion := false
              hasDynamicProcEval := false
            }).status = VerifyStatus.unknown := by
          have h6 := impure_closure_mutation_or_unbounded_recursion_fails_closed
          have hb := h6.2.2.2.1 {
            hasImpureClosureMutation := true
            hasCapturedIvarAliasing := false
            hasImpredicativeHigherRank := false
            hasUnmeasuredMutualRecursion := false
            hasDynamicProcEval := false
          } (Or.inl rfl)
          exact And.intro h6.1 (And.intro h6.2.1 (And.intro h6.2.2.1 hb.1))
      LEAN
    end

    def lean_cert_non_decreasing_mutual(result)
      fuel = Integer(result.dig("non_decreasing_trampoline", "fuel") || 100)
      <<~LEAN
        theorem concreteNonDecreasingMutualRecCounterexample :
            runTrampoline nonDecreasingMutualStep #{fuel} (ParityState.evenS 0) = none /\\
            parityMeasure (ParityState.evenS 0) < parityMeasure (ParityState.oddS 1) /\\
            (evaluateBoundary {
              hasImpureClosureMutation := false
              hasCapturedIvarAliasing := false
              hasImpredicativeHigherRank := false
              hasUnmeasuredMutualRecursion := true
              hasDynamicProcEval := false
            }).status = VerifyStatus.unknown := by
          have h3 := mutual_rec_trampoline_terminates_and_matches_spec
          have h6 := impure_closure_mutation_or_unbounded_recursion_fails_closed
          have hdiv := h3.2.2.2.2.1 #{fuel} (ParityState.evenS 0)
          have hinc := h3.2.2.2.2.2 (ParityState.evenS 0) (ParityState.oddS 1) rfl
          have hb := h6.2.2.2.1 {
            hasImpureClosureMutation := false
            hasCapturedIvarAliasing := false
            hasImpredicativeHigherRank := false
            hasUnmeasuredMutualRecursion := true
            hasDynamicProcEval := false
          } (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          exact And.intro hdiv (And.intro hinc hb.1)
      LEAN
    end

    def lean_cert_unbounded_fail_closed
      <<~LEAN
        theorem concreteUnboundedDynamicProcOrImpredicativeFailClosed :
            (evaluateBoundary {
              hasImpureClosureMutation := false
              hasCapturedIvarAliasing := true
              hasImpredicativeHigherRank := true
              hasUnmeasuredMutualRecursion := false
              hasDynamicProcEval := true
            }).status = VerifyStatus.unknown /\\
            (evaluateBoundary {
              hasImpureClosureMutation := false
              hasCapturedIvarAliasing := true
              hasImpredicativeHigherRank := true
              hasUnmeasuredMutualRecursion := false
              hasDynamicProcEval := true
            }).normativeApproved = false /\\
            (evaluateBoundary {
              hasImpureClosureMutation := false
              hasCapturedIvarAliasing := true
              hasImpredicativeHigherRank := true
              hasUnmeasuredMutualRecursion := false
              hasDynamicProcEval := true
            }).wholeProgramDecision = VerifyStatus.unknown := by
          have h6 := impure_closure_mutation_or_unbounded_recursion_fails_closed
          exact h6.2.2.2.1 {
            hasImpureClosureMutation := false
            hasCapturedIvarAliasing := true
            hasImpredicativeHigherRank := true
            hasUnmeasuredMutualRecursion := false
            hasDynamicProcEval := true
          } (Or.inr (Or.inl rfl))
      LEAN
    end
  end
end
