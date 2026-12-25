# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/frontend_emitter_validation"

class FrontendEmitterValidationTest < Minitest::Test
  V = RailsFormal::FrontendEmitterValidation

  def setup
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)
  end

  def test_failure_classes_are_distinguished
    assert_equal :unsupported_type, V.classify_failure("unsupported type `Float` in verified Lean -> Ruby subset")
    assert_equal :unsupported_syntax, V.classify_failure("higher-order function type is unsupported in verified Ruby subset")
    assert_equal :acceptance_violation, V.classify_failure("call to `foo` passes 1 arguments, expected 2")
    assert_equal :resource_limit, V.classify_failure("LeanRuntime::StackDepthError")
    assert_equal :input_out, V.classify_failure("total must be a non-negative Integer (Lean Nat), got a negative Integer")
    assert_equal :type_violation, V.classify_failure("xs must be an Array (Lean List), got #<String bytesize=10>")
    assert_equal :type_violation, V.classify_failure("total must be an Integer (Lean Int), got #<String bytesize=1>")
    assert_equal :type_violation, V.classify_failure("name must be a valid UTF-8 String (Lean String), got #<Integer 1>")
    assert_equal :type_violation, V.classify_failure("is_vip must be a Boolean (Lean Bool), got #<String bytesize=4>")
    assert_equal :unknown, V.classify_failure("something else")
  end

  def test_actual_lcnf_literal_lowering_preserves_the_core_evaluator_value
    source = <<~LEAN
      import LeanRuby
      open LeanRuby.CoreToRuby LeanRuby.Frontend Lean.Compiler.LCNF
      #print axioms LeanRuby.Frontend.checkExprCallsArity_call_target_and_arity
      #print axioms LeanRuby.Frontend.checkExprCallsArity_rejects_missing_target
      #print axioms LeanRuby.Frontend.checkExprCallsArity_sound
      #print axioms LeanRuby.Frontend.checkExprCallsArityList_sound
      #print axioms LeanRuby.Frontend.checkExprCallsArityArms_sound
      #print axioms LeanRuby.Frontend.compileExpr_preserves_callsValid
      #print axioms LeanRuby.Frontend.compileExprList_preserves_callsValid
      #print axioms LeanRuby.Frontend.compileArms_preserves_callsValid
      #print axioms LeanRuby.Frontend.checkExprCallsArity_rejects_missing_in_let_body
      #print axioms LeanRuby.Frontend.checkExprCallsArity_rejects_missing_in_case_arm
      def checkerArities : Std.HashMap String Nat := Std.HashMap.ofList [("one", 1), ("zero", 0)]
      #eval IO.println (reprStr (checkExprCallsArity "caller" checkerArities
        (.letE "x" (.lit (.nat 0)) (.call "one" [.call "zero" []]))))
      #eval IO.println (reprStr (checkExprCallsArity "caller" checkerArities
        (.cases (.lit .unit) [⟨"Ctor", [], .call "zero" []⟩]
          (some (.call "one" [.lit (.nat 1)])))))
      #eval IO.println (reprStr (checkExprCallsArity "caller" checkerArities
        (.letE "x" (.lit (.nat 0)) (.call "missing" []))))
      #eval IO.println (reprStr (checkExprCallsArity "caller" checkerArities
        (.cases (.lit .unit) [⟨"Ctor", [], .call "zero" []⟩]
          (some (.call "one" [])))))
      #eval IO.println ("NESTED_CASES:" ++ reprStr (checkExprCallsArity "caller" checkerArities
        (.cases (.lit .unit)
          [⟨"Outer", [], .cases (.lit .unit)
            [⟨"Inner", [], .call "missing" []⟩] none⟩]
          none)))
      #print axioms LeanRuby.Frontend.runtimeCaseParams_spec
      #print axioms LeanRuby.Frontend.checkCaseBinderArity_ok_iff
      example (ctorName : Lean.Name) (count : Nat) :
          checkCaseBinderArity ctorName count count = .ok () := by
        exact (checkCaseBinderArity_ok_iff ctorName count count).2 rfl
      example (ctorName : Lean.Name) (binders fields : Nat)
          (checked : checkCaseBinderArity ctorName binders fields = .ok ()) : binders = fields :=
        (checkCaseBinderArity_ok_iff ctorName binders fields).1 checked
      example : checkCaseBinderArity `ProofMix 2 2 = .ok () := by rfl
      example : ∃ message, checkCaseBinderArity `ProofMix 1 2 = .error message := by simp [checkCaseBinderArity]

      example : bindMany ["left", "right"] [4, 7] [] = .ok [("left", 4), ("right", 7)] := by
        rfl
      #print axioms LeanRuby.CoreToRuby.bindMany_eq_zip_append
      #print axioms LeanRuby.CoreToRuby.evalCases_selected_arm

      example (value : Nat) : evalLit (lowerLit (.nat value)) = .nat value := by rfl
      example (value : String) : evalLit (lowerLit (.str value)) = .string value := by rfl
      example (value : UInt8) : evalLit (lowerLit (.uint8 value)) = .nat value.toNat := by rfl
      example (value : UInt16) : evalLit (lowerLit (.uint16 value)) = .nat value.toNat := by rfl
      example (value : UInt32) : evalLit (lowerLit (.uint32 value)) = .nat value.toNat := by rfl
      example (value : UInt64) : evalLit (lowerLit (.uint64 value)) = .nat value.toNat := by rfl
      example (value : UInt64) : evalLit (lowerLit (.usize value)) = .nat value.toNat := by rfl
      #print axioms LeanRuby.Frontend.lowerLit_semantics
      example (prog : Prog) (env : Env) (fuel : Nat) (value : UInt8) :
          evalCore prog (fuel + 1) env (lowerLitExpr (.uint8 value)) = .ok (.nat value.toNat) := by
        simpa [lowerLit_semantics] using lowerLitExpr_semantics prog env fuel (.uint8 value)
      #print axioms LeanRuby.Frontend.lowerLitExpr_semantics

      example (prog : Prog) (fuel : Nat) (env : Env) (rhs body : Expr)
          (rhsValue result : Val) (name : String)
          (rhsEval : evalCore prog fuel env rhs = .ok rhsValue)
          (bodyEval : evalCore prog fuel ((name, rhsValue) :: env) body = .ok result) :
          evalCore prog (fuel + 1) env (lowerLetExpr name rhs body) = .ok result :=
        lowerLetExpr_semantics prog fuel env name rhs body rhsValue result rhsEval bodyEval
      #print axioms LeanRuby.Frontend.lowerLetExpr_semantics
    LEAN

    output, error, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source,
                                           chdir: File.expand_path("..", __dir__))

    assert status.success?, "#{error}\n#{output}"
    assert_includes output, "runtimeCaseParams_spec' depends on axioms: [propext, Quot.sound]"
    assert_includes output, "checkExprCallsArity_call_target_and_arity' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert_match(/checkExprCallsArity_rejects_missing_target' depends on axioms: \[propext,\s*Classical.choice,\s*Quot.sound\]/, output)
    assert_equal 2, output.scan("Except.ok ()").length
    assert_includes output, "Except.error \"`caller` calls `missing`, which was not lowered\""
    assert_includes output, "Except.error \"arity mismatch calling `one` from `caller`: got 0, expected 1 (partial application is unsupported)\""
    assert_includes output, "checkCaseBinderArity_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert_includes output, "bindMany_eq_zip_append' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert_includes output, "evalCases_selected_arm' depends on axioms: [propext, Classical.choice, Quot.sound]"
    %w[
      checkExprCallsArity_sound
      checkExprCallsArityList_sound
      checkExprCallsArityArms_sound
      compileExpr_preserves_callsValid
      compileExprList_preserves_callsValid
      compileArms_preserves_callsValid
      checkExprCallsArity_rejects_missing_in_let_body
      checkExprCallsArity_rejects_missing_in_case_arm
    ].each do |theorem|
      assert_match(/#{theorem}' depends on axioms: \[propext,\s*Classical.choice,\s*Quot.sound\]/, output,
                   "missing standard axiom closure for #{theorem}")
    end
    assert_includes output,
                    "NESTED_CASES:Except.error \"`caller` calls `missing`, which was not lowered\""
    assert_includes output, "lowerLit_semantics' does not depend on any axioms"
    assert_includes output, "lowerLitExpr_semantics' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert_includes output, "lowerLetExpr_semantics' depends on axioms: [propext, Classical.choice, Quot.sound]"
    refute_includes output, "sorryAx"
  end

  def test_frontend_acceptance_and_emitter_structure
    acceptance = V.acceptance("Examples.Recursion")
    assert_equal "rejected", acceptance.fetch("status"), acceptance.inspect
    assert_equal 3, acceptance.fetch("unproved_semantic_obligations").length
    assert acceptance.fetch("violations").any? { |violation| violation.include?("unproved semantic obligations") }
    assert_empty acceptance.fetch("skipped_declarations")
    assert_empty acceptance.fetch("uncertified_theorems")
    assert_equal "LeanRuby.Frontend.TranspileReport.accepted", acceptance.fetch("acceptance_predicate")
    assert_equal "LeanRuby.Frontend.LCNFRefinesCore", acceptance.fetch("semantic_premise")
    assert_equal "LeanRuby.Frontend.ReportDescribesProgram", acceptance.fetch("program_binding_premise")
    assert_equal "passed", acceptance.dig("program_binding", "status")
    assert_equal acceptance.dig("program_binding", "reported_declaration_count"),
                 acceptance.dig("program_binding", "core_program_declaration_count")

    Dir.mktmpdir("frontend-emitter") do |directory|
      path = File.join(directory, "recursion.rb")
      emitted = V.transpile("Examples.Recursion", out: path)
      structure = V.structural_validation(path, exported: acceptance.fetch("exported"))
      assert_equal "passed", structure.fetch("status"), structure.inspect
      assert_empty structure.fetch("missing_exports")
      assert_equal emitted.fetch("sha256"), structure.fetch("sha256")
      assert_includes structure.fetch("public_methods"), "sum_list"
      assert_includes structure.fetch("public_methods"), "tree_sum"
      correspondence = structure.fetch("wrapper_correspondence")
      assert_equal "passed", correspondence.fetch("status"), correspondence.inspect
      assert_empty correspondence.fetch("missing_workers")
      assert_empty correspondence.fetch("arity_mismatches")
      assert_empty correspondence.fetch("wrappers_not_delegating")
    end
  end

  def test_program_binding_uses_declaration_multisets_and_rejects_missing_or_duplicate_names
    matching = {
      "exported" => ["M.public"],
      "helpers" => ["M.helper"],
      "program_declarations" => ["M.helper", "M.public"]
    }
    assert_equal "passed", V.program_binding(matching).fetch("status")

    missing = matching.merge("program_declarations" => ["M.public"])
    assert_equal "failed", V.program_binding(missing).fetch("status")
    assert_equal ["M.helper"], V.program_binding(missing).fetch("missing_from_core_program")

    duplicated = matching.merge("program_declarations" => ["M.helper", "M.public", "M.public"])
    assert_equal "failed", V.program_binding(duplicated).fetch("status")

    duplicated_in_both = {
      "exported" => ["M.public", "M.public"], "helpers" => ["M.helper"],
      "program_declarations" => ["M.helper", "M.public", "M.public"]
    }
    result = V.program_binding(duplicated_in_both)
    assert_equal "failed", result.fetch("status")
    assert_equal ["M.public"], result.fetch("duplicate_core_program_declarations")
  end

  def test_report_parser_rejects_missing_sections_and_inconsistent_counts
    valid = <<~REPORT
      Modules: Demo
      Exported functions (1): Demo.run
      Lowered helpers (0):
      Core program declarations (1): Demo.run
      ADTs / Structures (0):
      Erased theorems (0):
      Uncertified theorems (0):
      Skipped declarations (0):
      Types with Prop invariants not enforced at the Ruby boundary (0):
      Unproved semantic obligations (0):
    REPORT
    assert_empty V.report_format_errors(valid)

    truncated = valid.lines.reject { |line| line.start_with?("Core program declarations") }.join
    assert_includes V.report_format_errors(truncated), "missing or malformed Core program declarations section"

    inconsistent = valid.sub("Exported functions (1): Demo.run", "Exported functions (2): Demo.run")
    assert_includes V.report_format_errors(inconsistent), "Exported functions count does not match listed names"
  end

  def test_differential_rejects_result_type_drift_and_malformed_options
    Dir.mktmpdir do |directory|
      path = File.join(directory, "probe.rb")
      File.write(path, <<~RUBY)
        require_relative "lean_runtime"
        module Probe
          def self.identity(x) = x
          def self.floating = [1.0]
        end
      RUBY
      refute V.evaluation_matches?(path, "Probe", "floating", [], [1])
      none = { "tag" => "none" }
      assert V.evaluation_matches?(path, "Probe", "identity", [none], none)
      refute V.evaluation_matches?(path, "Probe", "identity", [{ "tag" => "unknown" }], none)
      refute V.evaluation_matches?(path, "Probe", "identity", [none.merge("value" => 1)], none)
      refute V.evaluation_matches?(path, "Probe", "identity", [{ "tag" => "some" }], { "tag" => "some", "value" => nil })
    end
  end

  def test_wrapper_must_return_the_worker_call_with_the_original_positional_arguments
    validate = lambda do |body, params = "a, b"|
      V.wrapper_correspondence(<<~RUBY, exported: ["Demo.diff"])
        def diff(#{params})
          #{body}
        end
        def _impl_diff(a, b)
          a - b
        end
      RUBY
    end
    assert_equal "passed", validate.call("_impl_diff(a, b)").fetch("status")
    ["_impl_diff(b, a)", "_impl_diff(a, a)", "_impl_diff(a, b); 0",
     "other._impl_diff(a, b)", "_impl_diff = 0", "_impl_diff(a, b) if false",
     "return 1; _impl_diff(a, b)", "a = b; _impl_diff(a, b)"].each do |body|
      assert_equal "failed", validate.call(body).fetch("status"), body
    end
    assert_equal "failed", validate.call("_impl_diff(a, b)", "a, b = 0").fetch("status")
  end

  def test_mutated_wrapper_delegation_is_rejected
    Dir.mktmpdir("frontend-wrapper-mutation") do |directory|
      path = File.join(directory, "recursion.rb")
      V.transpile("Examples.Recursion", out: path)
      source = File.read(path, encoding: "utf-8")
      mutated = source.sub("_impl_sum_list(", "_impl_tree_sum(")
      refute_equal source, mutated
      mutated_path = File.join(directory, "mutated.rb")
      File.write(mutated_path, mutated)

      original = V.structural_validation(path, exported: ["Examples.Recursion.sum_list", "Examples.Recursion.tree_sum"])
      changed = V.structural_validation(mutated_path, exported: ["Examples.Recursion.sum_list", "Examples.Recursion.tree_sum"])
      assert_equal "passed", original.fetch("status")
      assert_equal "failed", changed.fetch("status")
      assert_includes changed.fetch("wrapper_correspondence").fetch("wrappers_not_delegating"), "sum_list"
    end
  end

  def test_name_collisions_are_renamed_and_still_correspond
    acceptance = V.acceptance("Examples.NameCollisions")
    assert_equal "rejected", acceptance.fetch("status"), acceptance.inspect

    Dir.mktmpdir("frontend-name-collisions") do |directory|
      path = File.join(directory, "name_collisions.rb")
      V.transpile("Examples.NameCollisions", out: path)
      structure = V.structural_validation(path, exported: acceptance.fetch("exported"))
      assert_equal "passed", structure.fetch("status"), structure.inspect
      assert_empty structure.fetch("missing_exports")
      names = structure.fetch("wrapper_correspondence").fetch("method_names")
      refute_equal names.fetch("Examples.NameCollisions.method"), names.fetch("Examples.NameCollisions.format")
      assert_equal "then_val", names.fetch("Examples.NameCollisions.then'")
      assert_equal "private_fn", names.fetch("Examples.NameCollisions.private")
    end
  end

  def test_printer_is_deterministic
    report = V.printer_determinism("Examples.Recursion")
    assert_equal "deterministic", report.fetch("status"), report.inspect
    assert_equal report.fetch("first_sha256"), report.fetch("second_sha256")
  end

  def test_mutated_emitter_artifact_is_rejected
    Dir.mktmpdir("frontend-mutation") do |directory|
      path = File.join(directory, "arithmetic.rb")
      V.transpile("ImportedExamples.Arithmetic", ruby_module: "ArithmeticRT", out: path)
      V.prepare_runtime(directory)
      assert_equal 0, V.run_vector(path, "ArithmeticRT", "sign", [0])

      source = File.read(path, encoding: "utf-8")
      marker = "def _impl_sign(n)\n    x_1 = 0\n    x_2 = x_1\n    x_3 = x_2 < n"
      replacement = "def _impl_sign(n)\n    x_1 = 0\n    x_2 = x_1\n    x_3 = x_2 <= n"
      mutated = source.sub(marker, replacement)
      assert_includes source, marker
      refute_equal source, mutated
      mutated_path = File.join(directory, "mutated.rb")
      File.write(mutated_path, mutated)
      assert_equal 1, V.run_vector(mutated_path, "ArithmeticRT", "sign", [0])
      refute V.evaluation_matches?(mutated_path, "ArithmeticRT", "sign", [0], 0)
      refute_equal V.structural_validation(path, exported: ["Arithmetic.sign"]).fetch("sha256"),
                   V.structural_validation(mutated_path, exported: ["Arithmetic.sign"]).fetch("sha256")

      branch_marker = "  def _impl_sign(n)\n    x_1 = 0\n    x_2 = x_1\n    x_3 = x_2 < n\n    if x_3\n      x_8 = 1"
      branch_replacement = branch_marker.sub("x_8 = 1", "x_8 = 2")
      assert_includes source, branch_marker
      branch_mutated = File.join(directory, "branch_mutated.rb")
      File.write(branch_mutated, source.sub(branch_marker, branch_replacement))
      assert_equal 1, V.run_vector(path, "ArithmeticRT", "sign", [5])
      assert_equal 2, V.run_vector(branch_mutated, "ArithmeticRT", "sign", [5])
      refute V.evaluation_matches?(branch_mutated, "ArithmeticRT", "sign", [5], 1)
    end
  end

  def test_emitter_evaluation_matches_the_lean_oracle
    report = V.emitter_differential
    assert_equal "validated", report.fetch("status"), report.inspect
    assert_operator report.fetch("vectors"), :>, 0
    assert_empty report.fetch("mismatches")
  end

  def test_string_prefix_suffix_and_contains_match_independent_cruby_values
    proof_source = <<~LEAN
      import LeanRuby.CoreToRuby.Proofs
      import Examples.StringPredicates
      open LeanRuby.CoreToRuby

      example : rubyStringStartsWith "alpha" "al" = true := by native_decide
      example : rubyStringStartsWith "alpha" "β" = false := by native_decide
      example : rubyStringEndsWith "café" "fé" = true := by native_decide
      example : rubyStringEndsWith "café" "fa" = false := by native_decide
      example : rubyStringContains "aλpha" "λp" = true := by native_decide
      example : rubyStringContains "aλpha" "λx" = false := by native_decide
      example : Examples.StringPredicates.optionStringListContains [some "alpha", none] "alpha" = true := by native_decide
      example : Examples.StringPredicates.optionStringListContains [some "alpha", none] "beta" = false := by native_decide
      #print axioms compile_strStartsWith_sound
      #print axioms compile_strEndsWith_sound
      #print axioms compile_strContains_sound
    LEAN
    output, error, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: proof_source,
                                           chdir: File.expand_path("..", __dir__))
    assert status.success?, "#{error}\n#{output}"
    %w[compile_strStartsWith_sound compile_strEndsWith_sound compile_strContains_sound].each do |theorem|
      assert_includes output, "#{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    end
    refute_includes output, "sorryAx"

    Dir.mktmpdir("frontend-string-predicates") do |directory|
      path = File.join(directory, "string_predicates.rb")
      V.transpile("Examples.StringPredicates", ruby_module: "StringPredicates", out: path)
      V.prepare_runtime(directory)

      cases = [
        ["starts_with", "alpha", "al", true],
        ["starts_with", "alpha", "β", false],
        ["starts_with", "alpha", "", true],
        ["ends_with", "café", "fé", true],
        ["ends_with", "café", "fa", false],
        ["ends_with", "alpha", "", true],
        ["contains", "aλpha", "λp", true],
        ["contains", "aλpha", "λx", false],
        ["contains", "alpha", "", true]
      ]
      cases.each do |method, haystack, needle, expected|
        independent = case method
                      when "starts_with" then haystack.start_with?(needle)
                      when "ends_with" then haystack.end_with?(needle)
                      when "contains" then haystack.include?(needle)
                      end
        assert_equal expected, independent, "independent #{method}(#{haystack.inspect}, #{needle.inspect})"
        assert_equal independent, V.run_vector(path, "StringPredicates", method, [haystack, needle]),
                     "generated #{method}(#{haystack.inspect}, #{needle.inspect})"
      end

      random = Random.new(20_261_222)
      alphabet = ["a", "Z", "λ", "é", "e\u0301", "👩", "💻", "\u200D", "\u0000", "\u{10FFFF}"]
      vectors = Array.new(120) do
        haystack = Array.new(random.rand(0..8)) { alphabet.fetch(random.rand(alphabet.length)) }.join
        needle = Array.new(random.rand(0..4)) { alphabet.fetch(random.rand(alphabet.length)) }.join
        [haystack, needle]
      end
      methods = %w[starts_with ends_with contains]
      calls = vectors.flat_map do |haystack, needle|
        methods.map { |method| [method, haystack, needle] }
      end
      expected = calls.map do |method, haystack, needle|
        case method
        when "starts_with" then haystack.start_with?(needle)
        when "ends_with" then haystack.end_with?(needle)
        when "contains" then haystack.include?(needle)
        end
      end
      lean_string = ->(value) { "(String.ofList [#{value.codepoints.map { |codepoint| "Char.ofNat #{codepoint}" }.join(", ")}])" }
      lean_calls = calls.map do |method, haystack, needle|
        "Examples.StringPredicates.#{method == 'starts_with' ? 'startsWith' : method == 'ends_with' ? 'endsWith' : 'contains'} #{lean_string.call(haystack)} #{lean_string.call(needle)}"
      end
      expected_lean_bools = expected.map { |value| value ? "true" : "false" }.join(", ")
      lean_batch_source = <<~LEAN
        import LeanRuby.CoreToRuby.Proofs
        import Examples.StringPredicates
        def randomOracle : List Bool := [#{lean_calls.join(",\n")}]
        example : randomOracle = [#{expected_lean_bools}] := by native_decide
        #eval IO.println ("ORACLE:" ++ String.intercalate "," (randomOracle.map fun value => if value then "true" else "false"))
      LEAN
      lean_batch_output, lean_batch_error, lean_batch_status = Open3.capture3(
        "lake", "env", "lean", "--stdin", stdin_data: lean_batch_source,
        chdir: File.expand_path("..", __dir__)
      )
      assert lean_batch_status.success?, "#{lean_batch_error}\n#{lean_batch_output}"
      oracle_line = lean_batch_output.lines.find { |line| line.start_with?("ORACLE:") }
      refute_nil oracle_line, lean_batch_output
      lean_actual = oracle_line.delete_prefix("ORACLE:").strip.split(",").map { |value| value == "true" }
      assert_equal expected, lean_actual, "Lean native oracle disagrees with independent CRuby across fixed-seed Unicode vectors"
      batch_script = <<~'RUBY'
        require "json"
        require "string_predicates"
        calls = JSON.parse(ARGV.fetch(0))
        puts JSON.generate(calls.map do |method, haystack, needle|
          StringPredicates.public_send(method, haystack, needle)
        end)
      RUBY
      batch_output, batch_error, batch_status = Open3.capture3(
        RbConfig.ruby, "-I", directory, "-e", batch_script, JSON.generate(calls)
      )
      assert batch_status.success?, batch_error
      actual = JSON.parse(batch_output)
      assert_equal lean_actual, actual, "Lean and generated Ruby disagree across fixed-seed Unicode vectors"
      assert_equal expected, actual, "generated string predicates disagree with independent CRuby across fixed-seed Unicode vectors"

      some_alpha = { "tag" => "some", "value" => "alpha" }
      none = { "tag" => "none" }
      assert_equal true, V.run_vector(path, "StringPredicates", "option_string_list_contains", [[some_alpha, none], "alpha"])
      assert_equal false, V.run_vector(path, "StringPredicates", "option_string_list_contains", [[some_alpha, none], "beta"])

      invalid_utf8 = File.join(directory, "invalid_utf8.rb")
      File.write(invalid_utf8, <<~'RUBY')
        require "json"
        require "string_predicates"
        invalid = "\xFF".force_encoding("UTF-8")
        begin
          StringPredicates.starts_with(invalid, "x")
          warn "invalid Lean String unexpectedly reached the predicate"
          exit 1
        rescue ArgumentError => error
          abort error.message unless error.message.include?("valid UTF-8 String (Lean String)")
          puts "rejected"
        end
      RUBY
      invalid_output, invalid_error, invalid_status = Open3.capture3(
        RbConfig.ruby, "-I", directory, invalid_utf8
      )
      assert invalid_status.success?, invalid_error
      assert_equal "rejected\n", invalid_output

      nested_invalid_utf8 = File.join(directory, "nested_invalid_utf8.rb")
      File.write(nested_invalid_utf8, <<~'RUBY')
        require "json"
        require "string_predicates"
        invalids = ["\xFF".force_encoding("UTF-8"), "binary".b, "ascii".encode(Encoding::US_ASCII)]
        invalids.each do |invalid|
          values = [LeanRuntime::Option::Some.new(value: invalid), LeanRuntime::Option::None.new]
          begin
            StringPredicates.option_string_list_contains(values, "x")
            warn "invalid nested Lean String unexpectedly reached the predicate"
            exit 1
          rescue ArgumentError => error
            abort error.message unless error.message.include?("valid UTF-8 String (Lean String)")
          end
        end
        puts "rejected #{invalids.length}"
      RUBY
      nested_output, nested_error, nested_status = Open3.capture3(
        RbConfig.ruby, "-I", directory, nested_invalid_utf8
      )
      assert nested_status.success?, nested_error
      assert_equal "rejected 3\n", nested_output

      source = File.read(path, encoding: "utf-8")
      marker = "hay.start_with?(needle)"
      assert_includes source, marker
      mutated_path = File.join(directory, "mutated.rb")
      File.write(mutated_path, source.sub(marker, "hay.end_with?(needle)"), encoding: "utf-8")
      refute V.evaluation_matches?(mutated_path, "StringPredicates", "starts_with", ["alpha", "al"], true)
    end
  end

  def test_emitter_differential_rejects_incomplete_oracle_coverage
    original = V.method(:oracle_expected)
    V.define_singleton_method(:oracle_expected) { |_vectors| { "list_and_option" => [] } }

    report = V.emitter_differential

    assert_equal "incomplete_oracle_coverage", report.fetch("status"), report.inspect
    assert_operator report.fetch("requested_vectors"), :>, 0
    assert_equal 0, report.fetch("returned_vectors")
    refute_empty report.fetch("requested_kind_counts")
    assert_empty report.fetch("returned_kind_counts")
  ensure
    V.define_singleton_method(:oracle_expected, original) if original
  end

  def test_ruby_lean_ruby_round_trip_pbt_and_proof_binding
    report = V.round_trip_arithmetic(trials: 20)
    assert_equal "incomplete", report.fetch("status"), report.inspect
    assert_equal "rejected", report.dig("frontend_acceptance", "status")
    assert_equal 400, report.fetch("vectors")
    assert_empty report.fetch("mismatches")
    assert_equal "LeanRuby.RubyImport.imported_sound", report.fetch("proof_theorem")
    assert_equal "verified", report.dig("proof_check", "status"), report.inspect
    assert_equal "LeanRuby.CoreToRuby.ObservationalEq", report.fetch("observational_equivalence")
    assert_equal "passed", report.dig("structure", "status"), report.inspect
    assert_equal "passed", report.dig("structure", "wrapper_correspondence", "status"), report.inspect
    assert_equal "matched", report.dig("import_regeneration", "status"), report.inspect
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("source_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("generated_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("proof_sha256"))
    assert_equal "verified", report.dig("round_trip_certificate", "status"), report.inspect
    assert_equal V::ROUND_TRIP_THEOREMS.sort,
                 report.dig("round_trip_certificate", "theorems").map { |row| row.fetch("theorem").split(".").last }.sort
    assert(report.dig("round_trip_certificate", "theorems").all? { |row| row.fetch("standard_axioms") })
    assert_equal "verified", report.dig("proof_binding", "theorem_signature").include?("evalRuby") ? "verified" : "missing"
    assert_match(/\A[0-9a-f]{64}\z/, report.dig("proof_binding", "binding_sha256"))
    assert_includes report.fetch("round_trip_contract").fetch("observations"), "return value"
    assert_equal 20_261_210, report.fetch("seed")
  end

  def test_proof_check_rejects_a_missing_theorem_or_the_wrong_type
    missing = V.proof_check(theorem: "definitely_missing_round_trip_theorem")
    assert_equal "failed", missing.fetch("status"), missing.inspect
    refute missing.fetch("kernel_checked")

    wrong_type = V.proof_check(theorem: "imported_sound", expected_type: "definitely_not_the_theorem_type")
    assert_equal "failed", wrong_type.fetch("status"), wrong_type.inspect
    assert_equal false, wrong_type.fetch("type_matches")

    positive = V.proof_check(theorem: "imported_sound", expected_type: "evalRuby")
    assert_equal "verified", positive.fetch("status"), positive.inspect
    assert positive.fetch("kernel_checked")
  end

  def test_round_trip_cannot_be_validated_when_proof_check_fails
    original = V.method(:proof_check)
    V.define_singleton_method(:proof_check) { |**_kwargs| { "status" => "failed", "axioms" => [] } }
    report = V.round_trip_arithmetic(trials: 1)
    assert_equal "incomplete", report.fetch("status"), report.inspect
    assert_equal "failed", report.dig("proof_check", "status")
    refute_equal "validated", report.fetch("status")
  ensure
    V.define_singleton_method(:proof_check, original) if original
  end

  def test_round_trip_certificate_rejects_a_missing_theorem
    report = V.lean_round_trip_certificate(theorems: ["definitely_missing_round_trip_theorem"])
    assert_equal "failed", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("theorems").first.fetch("kernel_checked")
  end

  def test_round_trip_suite_binds_neutral_fixtures_seed_and_theorems
    report = V.round_trip_suite(trials: 2)
    assert_equal "incomplete", report.fetch("status"), report.inspect
    assert_equal 2, report.fetch("trials")
    assert_equal 20_261_210, report.fetch("seed")
    assert_equal "incomplete", report.dig("arithmetic", "status")
    assert_equal "validated", report.dig("emitter_list_option", "status")
    assert_equal "rejected", report.dig("erasure", "status")
    assert_equal "verified", report.dig("certificate", "status")
    assert_match(/\A[0-9a-f]{64}\z/, report.dig("artifacts", "arithmetic_source_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, report.dig("artifacts", "certificate_source_sha256"))
  end

  def test_erasure_boundary_report_classifies_fin_nat_and_unsupported_types
    report = V.erasure_boundary_report
    assert_equal "rejected", report.fetch("status"), report.inspect
    observed = report.dig("boundary_cases", "observed")
    assert_equal "input_out", observed.fetch("nat_negative")
    assert_equal "input_out", observed.fetch("fin_upper_bound")
    assert_equal "unsupported_type", observed.fetch("unsupported_fin_type")
    assert_equal "resource_limit", observed.fetch("resource_limit")
    assert_includes report.dig("prop", "unenforced_prop_invariants"), "Examples.EdgeCases.PropMid"

    contract = V.refinement_contract
    rejected = V.erasure_boundary_report(
      contract: contract.merge(
        "constraints" => [
          { "kind" => "fin", "type" => "Examples.EdgeCases.FinIndex",
            "input_boundary" => "0 <= index < n" }
        ]
      )
    )
    assert_equal "rejected", rejected.fetch("status"), rejected.inspect
    assert rejected.fetch("problems").any? { |problem| problem.include?("Fin/Subtype needs") }

    registered = V.erasure_boundary_report(
      contract: contract.merge(
        "constraints" => [
          { "kind" => "prop", "type" => "Examples.EdgeCases.PropMid",
            "input_boundary" => "constructor argument", "runtime_guard" => "positive check" },
          { "kind" => "prop", "type" => "Examples.NestedStructs.PositiveQuantity",
            "input_boundary" => "constructor argument", "runtime_guard" => "positive check" }
        ]
      )
    )
    assert_equal "rejected", registered.fetch("status"), registered.inspect
    assert_empty registered.fetch("unregistered")
  end

  def test_refinement_erasure_contract_is_explicit
    accepted = V.refinement_erasure_report
    assert_equal "rejected", accepted.fetch("status"), accepted.inspect
    assert_includes accepted.fetch("unenforced_prop_invariants"), "Examples.EdgeCases.PropMid"
    assert_includes accepted.fetch("unenforced_prop_invariants"), "Examples.NestedStructs.PositiveQuantity"

    rejected = V.refinement_erasure_report(contract: { "allowed" => {} })
    assert_equal "rejected", rejected.fetch("status")
    assert_includes rejected.fetch("unapproved"), "Examples.EdgeCases.PropMid"
    assert_includes rejected.fetch("unapproved"), "Examples.NestedStructs.PositiveQuantity"
  end

  def test_erased_prop_field_is_absent_from_generated_ruby
    Dir.mktmpdir("frontend-erasure") do |directory|
      path = File.join(directory, "nested_structs.rb")
      V.transpile("Examples.NestedStructs", out: path)
      report = V.erased_field_absence(path, forbidden: %w[isPositive])
      assert_equal "passed", report.fetch("status"), report.inspect
      assert_empty report.fetch("present")
    end
  end

  def test_generated_guards_reject_out_of_type_arguments
    Dir.mktmpdir("frontend-guards") do |directory|
      path = File.join(directory, "arithmetic_guard.rb")
      V.transpile("ImportedExamples.Arithmetic", ruby_module: "ArithmeticGuard", out: path)
      V.prepare_runtime(directory)

      rejected = V.failure_probe(path, "ArithmeticGuard", "sign", ["not-an-integer"])
      assert_equal "rejected", rejected.fetch("status"), rejected.inspect
      assert_equal "type_violation", rejected.fetch("classification")

      accepted = V.failure_probe(path, "ArithmeticGuard", "sign", [0])
      assert_equal "accepted", accepted.fetch("status"), accepted.inspect
      assert_equal 0, accepted.fetch("value")
    end
  end

  def test_nat_int_and_list_boundaries_are_reported
    Dir.mktmpdir("frontend-nat-int") do |directory|
      path = File.join(directory, "list_and_option.rb")
      V.transpile("Examples.ListAndOption", ruby_module: "ListBoundary", out: path)
      V.prepare_runtime(directory)

      negative = V.failure_probe(path, "ListBoundary", "sum_list", [[-1]])
      assert_equal "rejected", negative.fetch("status"), negative.inspect
      assert_equal "input_out", negative.fetch("classification")

      accepted = V.failure_probe(path, "ListBoundary", "sum_list", [[1, 2, 3]])
      assert_equal "accepted", accepted.fetch("status"), accepted.inspect
      assert_equal 6, accepted.fetch("value")

      signed = V.failure_probe(path, "ListBoundary", "int_div_mod_sum", [-7, 3])
      assert_equal "accepted", signed.fetch("status"), signed.inspect
    end
  end

  def test_argument_swap_in_generated_artifact_is_rejected
    Dir.mktmpdir("frontend-argument-swap") do |directory|
      path = File.join(directory, "arithmetic_swap.rb")
      V.transpile("ImportedExamples.Arithmetic", ruby_module: "ArithmeticSwap", out: path)
      V.prepare_runtime(directory)
      assert_equal true, V.run_vector(path, "ArithmeticSwap", "in_range", [5, 0, 10])

      source = File.read(path, encoding: "utf-8")
      marker = "def _impl_in_range(n, low, high)\n    x_1 = low <= n"
      replacement = "def _impl_in_range(n, low, high)\n    x_1 = n <= low"
      assert_includes source, marker
      mutated_path = File.join(directory, "arithmetic_swap_mutated.rb")
      File.write(mutated_path, source.sub(marker, replacement))
      assert_equal false, V.run_vector(mutated_path, "ArithmeticSwap", "in_range", [5, 0, 10])
      refute V.evaluation_matches?(mutated_path, "ArithmeticSwap", "in_range", [5, 0, 10], true)
    end
  end

  def test_failure_boundaries_are_classified
    report = V.failure_boundary_report
    assert_equal "classified", report.fetch("status"), report.inspect
    assert_equal "resource_limit", report.fetch("observed").fetch("resource_limit")
    assert_equal "type_violation", report.fetch("observed").fetch("type_violation")
    assert_equal "input_out", report.fetch("observed").fetch("input_out")
    assert_equal "unsupported_syntax", report.fetch("observed").fetch("unsupported_syntax")
  end

  def test_unused_int_argument_constant_transpiles_and_ignores_the_argument
    independent = ->(n) { 9 }
    assert_equal 9, independent.call(3)
    refute_equal 8, independent.call(3)
    Dir.mktmpdir("frontend-unused-int") do |directory|
      File.write(File.join(directory, "Const.lean"), "def candidate_0 (x1 : Int) : Int := 9\n")
      _out, err, lean = Open3.capture3("lake", "env", "lean", "-R", directory, "-o", File.join(directory, "Const.olean"),
                                      File.join(directory, "Const.lean"), chdir: V::ROOT)
      assert lean.success?, err
      generated = File.join(directory, "recovered.rb")
      output, status = Open3.capture2e({ "LEAN_PATH" => directory }, "lake", "exe", "lean_ruby", "transpile",
                                       "--module", "Const", "--ruby-module", "Recovered", "--standalone",
                                       "--out", generated, chdir: V::ROOT)
      assert status.success?, output
      V.prepare_runtime(directory)
      require generated
      assert_equal 9, Recovered.candidate_0(3)
      refute_equal 8, Recovered.candidate_0(3)
      assert_equal 9, Recovered.candidate_0(8)
    end
  end

  def test_non_erased_let_continuation_matches_independent_ruby_and_mri
    independent = ->(n) { value = n + 1; value * 2 }
    assert_equal 8, independent.call(3)
    refute_equal 7, independent.call(3)
    Dir.mktmpdir("frontend-let-continuation") do |directory|
      source = <<~LEAN
        def candidate_0 (x : Nat) : Nat :=
          let value := x + 1
          value * 2
      LEAN
      File.write(File.join(directory, "LetChain.lean"), source)
      _out, err, lean = Open3.capture3("lake", "env", "lean", "-R", directory, "-o", File.join(directory, "LetChain.olean"),
                                      File.join(directory, "LetChain.lean"), chdir: V::ROOT)
      assert lean.success?, err
      generated = File.join(directory, "recovered.rb")
      output, status = Open3.capture2e({ "LEAN_PATH" => directory }, "lake", "exe", "lean_ruby", "transpile",
                                       "--module", "LetChain", "--ruby-module", "Recovered", "--standalone",
                                       "--out", generated, chdir: V::ROOT)
      assert status.success?, output
      V.prepare_runtime(directory)
      require generated
      assert_equal 8, Recovered.candidate_0(3)
      assert_equal independent.call(10), Recovered.candidate_0(10)
      refute_equal 7, Recovered.candidate_0(3)
    end
  end

  def test_constructor_case_binder_continuation_matches_independent_ruby_and_mri
    independent = ->(value) { value.nil? ? 0 : value + 1 }
    assert_equal 5, independent.call(4)
    assert_equal 0, independent.call(nil)
    refute_equal 6, independent.call(4)
    Dir.mktmpdir("frontend-case-binder") do |directory|
      source = <<~LEAN
        def candidate_0 (box : Option Nat) : Nat :=
          match box with
          | none => 0
          | some value => value + 1
        def candidate_1 (pair : Nat × Nat) : Nat :=
          match pair with
          | (left, right) => left * 10 + right
        structure ProofMix where
          left : Nat
          positive : left > 0
          right : Nat
        structure TypeMix where
          left : Nat
          witnessType : Type
          right : Nat
        def candidate_2 (box : ProofMix) : Nat :=
          match box with
          | ⟨left, _proof, right⟩ => left * 10 + right
        def candidate_3 (xs : List (Option Int)) : Bool := xs == [none, none]
        def candidate_4 (box : TypeMix) : Nat :=
          match box with
          | ⟨left, _witnessType, right⟩ => left * 10 + right
      LEAN
      File.write(File.join(directory, "CaseBinder.lean"), source)
      _out, err, lean = Open3.capture3("lake", "env", "lean", "-R", directory, "-o", File.join(directory, "CaseBinder.olean"),
                                      File.join(directory, "CaseBinder.lean"), chdir: V::ROOT)
      assert lean.success?, err
      generated = File.join(directory, "recovered.rb")
      output, status = Open3.capture2e({ "LEAN_PATH" => directory }, "lake", "exe", "lean_ruby", "transpile",
                                       "--module", "CaseBinder", "--ruby-module", "Recovered", "--standalone",
                                       "--out", generated, chdir: V::ROOT)
      assert status.success?, output
      V.prepare_runtime(directory)
      require generated
      assert_equal 5, Recovered.candidate_0(LeanRuntime::Option::Some.new(value: 4))
      assert_equal 0, Recovered.candidate_0(nil)
      assert_equal independent.call(10), Recovered.candidate_0(LeanRuntime::Option::Some.new(value: 10))
      assert_equal 0, Recovered.candidate_0(LeanRuntime::Option::None.new)
      refute_equal 6, Recovered.candidate_0(LeanRuntime::Option::Some.new(value: 4))
      independent_pair = ->(left, right) { left * 10 + right }
      assert_equal 47, independent_pair.call(4, 7)
      assert_equal 47, Recovered.candidate_1(LeanRuntime::Prod.new(4, 7))
      assert_equal independent_pair.call(2, 9), Recovered.candidate_1(LeanRuntime::Prod.new(2, 9))
      refute_equal 74, Recovered.candidate_1(LeanRuntime::Prod.new(4, 7))
      proof_mix = Recovered::ProofMix.new(4, 7)
      assert_equal 47, Recovered.candidate_2(proof_mix)
      assert_equal 29, Recovered.candidate_2(Recovered::ProofMix.new(2, 9))
      refute_equal 74, Recovered.candidate_2(proof_mix)
      type_mix = Recovered::TypeMix.new(4, 7)
      assert_equal 47, Recovered.candidate_4(type_mix)
      assert_equal 29, Recovered.candidate_4(Recovered::TypeMix.new(2, 9))
      refute_equal 74, Recovered.candidate_4(type_mix)
      assert_equal true, Recovered.candidate_3([nil, nil])
      refute_equal true, Recovered.candidate_3([nil, LeanRuntime::Option::Some.new(value: 1)])
      assert_raises(ArgumentError) { Recovered.candidate_3([nil, 1]) }

      generated_source = File.read(generated, encoding: "utf-8")
      swaps = 0
      mutated_source = generated_source.gsub(/in (ProofMix|TypeMix)\[([^,\]]+), ([^\]]+)\]/) do
        swaps += 1
        "in #{$1}[#{$3}, #{$2}]"
      end
      assert_equal 2, swaps, "both erased constructor patterns must be present in the emitted artifact"
      mutated = File.join(directory, "binder_order_mutated.rb")
      File.write(mutated, mutated_source, encoding: "utf-8")
      [["ProofMix", "candidate_2"], ["TypeMix", "candidate_4"]].each do |type_name, method_name|
        script = <<~RUBY
          require #{File.expand_path(mutated).inspect}
          value = Recovered.const_get(#{type_name.inspect}).new(4, 7)
          puts Recovered.public_send(#{method_name.inspect}, value)
        RUBY
        output, error, status = Open3.capture3(RbConfig.ruby, "-e", script)
        assert status.success?, error
        assert_equal "74", output.strip, "mutated #{type_name} binder order must swap the result"
        refute_equal 47, Integer(output), "the mutated artifact must fail the independent expectation"
      end
    end
  end

  def test_float_return_stays_unsupported_for_transpile
    Dir.mktmpdir("frontend-float") do |directory|
      File.write(File.join(directory, "Floaty.lean"), "def candidate_0 (x1 : Int) : Float := 1.0\n")
      _out, err, lean = Open3.capture3("lake", "env", "lean", "-R", directory, "-o", File.join(directory, "Floaty.olean"),
                                      File.join(directory, "Floaty.lean"), chdir: V::ROOT)
      assert lean.success?, err
      generated = File.join(directory, "recovered.rb")
      output, status = Open3.capture2e({ "LEAN_PATH" => directory }, "lake", "exe", "lean_ruby", "transpile",
                                       "--module", "Floaty", "--ruby-module", "Recovered", "--standalone",
                                       "--out", generated, chdir: V::ROOT)
      refute status.success?, output
      assert_match(/unsupported type `Float`/, output)
      refute_equal true, File.file?(generated)
    end
  end

  def test_pure_scalar_printer_roundtrip_and_yarv_bridge
    source = <<~LEAN
      import LeanRuby
      open LeanRuby.Emit
      #print axioms LeanRuby.Emit.printPureExpr_roundtrip
      #print axioms LeanRuby.Emit.compile_toCore_eq_toRExpr
      #print axioms LeanRuby.Emit.core_to_yarv_scalar_sound
      #eval IO.println ("EMPTY:" ++ reprStr (parsePureExpr ""))
      #eval IO.println ("MALFORMED:" ++ reprStr (parsePureExpr "(1 +"))
      #eval IO.println ("PRINT:" ++ printPureExpr (.add (.var "x") (.var "y")))
      #eval IO.println ("PRINT:" ++ printPureExpr (.sub (.var "x") (.var "y")))
      #eval IO.println ("PRINT:" ++ printPureExpr (.mul (.var "x") (.var "y")))
      #eval IO.println ("PRINT:" ++ printPureExpr (.lt (.var "y") (.var "x")))
      #eval IO.println ("PRINT:" ++ printPureExpr (.le (.var "x") (.var "y")))
      #eval IO.println ("PRINT:" ++ printPureExpr (.eq (.var "x") (.litInt 7)))
      #eval IO.println ("PRINT:" ++ printPureExpr (.boolNot (.litBool true)))
      #eval IO.println ("PRINT:" ++ printPureExpr (.boolNot (.lt (.litInt 1) (.litInt 2))))
      #eval IO.println ("PRINT:" ++ printPureExpr (.boolNot (.lt (.litInt 2) (.litInt 1))))
    LEAN

    output, error, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source,
                                           chdir: File.expand_path("..", __dir__))

    assert status.success?, "#{error}\n#{output}"
    %w[
      printPureExpr_roundtrip
      compile_toCore_eq_toRExpr
      core_to_yarv_scalar_sound
    ].each do |theorem|
      line = output.lines.find { |candidate| candidate.include?(theorem) && candidate.include?("axioms") }
      refute_nil line, "missing #print axioms output for #{theorem}:\n#{output}"
      axioms = line[/\[([^\]]*)\]/, 1].to_s.split(/,\s*/).reject(&:empty?)
      assert_empty axioms - %w[propext Classical.choice Quot.sound],
                   "unexpected axioms for #{theorem}: #{axioms}"
    end
    refute_includes output, "sorryAx"
    assert_includes output, "EMPTY:none"
    assert_includes output, "MALFORMED:none"

    expressions = output.lines.map(&:strip).select { |line| line.start_with?("PRINT:") }
                                  .map { |line| line.delete_prefix("PRINT:") }
    assert_equal 9, expressions.length, output

    ruby_script = <<~RUBY
      expressions = #{expressions.inspect}
      results = expressions.map do |expr|
        source = "x = 7; y = -3; \#{expr}"
        evaluated = eval(source)
        iseq = RubyVM::InstructionSequence.compile(source)
        raise "empty bytecode for \#{expr}" if iseq.to_a.empty? || iseq.disasm.empty?
        compiled = iseq.eval
        raise "eval/iseq mismatch for \#{expr}: \#{evaluated} vs \#{compiled}" unless evaluated == compiled
        evaluated.to_s
      end
      puts results.join("\\n")
    RUBY
    ruby_output, ruby_error, ruby_status = Open3.capture3(RbConfig.ruby, "-e", ruby_script)
    assert ruby_status.success?, ruby_error
    expected = [
      (7 + (-3)).to_s,
      (7 - (-3)).to_s,
      (7 * (-3)).to_s,
      ((-3) < 7).to_s,
      (7 <= -3).to_s,
      (7 == 7).to_s,
      false.to_s,
      false.to_s,
      true.to_s
    ]
    assert_equal expected, ruby_output.lines.map(&:strip)
    refute_equal expected.map { |value| value == "true" ? "false" : "wrong" }, ruby_output.lines.map(&:strip)
  end

  def test_pure_cond_printer_roundtrip_and_cruby_differential
    source = <<~LEAN
      import LeanRuby
      open LeanRuby.Emit
      #print axioms LeanRuby.Emit.printPureCond_roundtrip
      #print axioms LeanRuby.Emit.parsePureCond_rejects_malformed
      #print axioms LeanRuby.Emit.core_to_yarv_cond_sound
      #eval IO.println ("COND:" ++ printPureCond (.ifElse (.lt (.var "x") (.litInt 5))
        (.add (.var "x") (.litInt 1)) (.mul (.var "x") (.litInt 2))))
      #eval IO.println ("COND_MALFORMED:" ++ reprStr (parsePureCond "(if true then 1)"))
      #eval IO.println ("COND_PARSE:" ++ reprStr (parsePureCond "(if (x < 5) then (x + 1) else (x * 2) end)"))
    LEAN

    output, error, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source,
                                           chdir: File.expand_path("..", __dir__))

    assert status.success?, "#{error}\n#{output}"
    %w[printPureCond_roundtrip parsePureCond_rejects_malformed core_to_yarv_cond_sound].each do |theorem|
      line = output.lines.find { |candidate| candidate.include?(theorem) && candidate.include?("axioms") }
      refute_nil line, "missing #print axioms output for #{theorem}:\n#{output}"
      axioms = line[/\[([^\]]*)\]/, 1].to_s.split(/,\s*/).reject(&:empty?)
      assert_empty axioms - %w[propext Classical.choice Quot.sound],
                   "unexpected axioms for #{theorem}: #{axioms}"
    end
    refute_includes output, "sorryAx"
    assert_includes output, "COND_MALFORMED:none"
    cond_line = output.lines.map(&:strip).find { |line| line.start_with?("COND:") }
    refute_nil cond_line, output
    cond = cond_line.delete_prefix("COND:")
    assert_equal "(if (x < 5) then (x + 1) else (x * 2) end)", cond
    parse_line = output.lines.map(&:strip).find { |line| line.start_with?("COND_PARSE:") }
    refute_nil parse_line, output
    assert_includes parse_line, "PureCond.ifElse"
    assert_includes output, "PureExpr.lt"

    ruby_script = <<~RUBY
      cond = #{cond.inspect}
      values = [-2, 0, 3, 4, 5, 7]
      expected = values.map { |x| x < 5 ? x + 1 : x * 2 }
      actual = values.map do |x|
        source = "x = \#{x}; \#{cond}"
        evaluated = eval(source)
        iseq = RubyVM::InstructionSequence.compile(source)
        raise "empty bytecode for \#{source}" if iseq.to_a.empty? || iseq.disasm.empty?
        compiled = iseq.eval
        raise "eval/iseq mismatch for \#{source}" unless evaluated == compiled
        evaluated
      end
      raise "independent mismatch: \#{expected.inspect} vs \#{actual.inspect}" unless expected == actual
      puts actual.join("\\n")
    RUBY
    ruby_output, ruby_error, ruby_status = Open3.capture3(RbConfig.ruby, "-e", ruby_script)
    assert ruby_status.success?, ruby_error
    assert_equal ["-1", "1", "4", "5", "10", "14"], ruby_output.lines.map(&:strip)
  end

  def test_pure_let_printer_roundtrip_and_cruby_differential
    printer_soundness = File.read(File.expand_path("../LeanRuby/Emit/PrinterSoundness.lean", __dir__))
    source = printer_soundness + <<~LEAN
      open LeanRuby.Emit
      #eval IO.println ("LET1:" ++ printPureLet (.letIn "x" (.add (.litInt 2) (.litInt 3)) (.mul (.var "x") (.litInt 4))))
      #eval IO.println ("LET2:" ++ printPureLet (.letIn "flag" (.lt (.litInt 1) (.litInt 2)) (.boolNot (.var "flag"))))
      #eval IO.println ("LET3:" ++ printPureLet (.letIn "n" (.sub (.litInt 10) (.litInt 3)) (.le (.var "n") (.litInt 7))))
      #eval IO.println ("LET_MALFORMED:" ++ reprStr (parsePureLet "(x = 1)"))
      #eval IO.println ("LET_PARSE:" ++ reprStr (parsePureLet "(x = (2 + 3); (x * 4))"))
    LEAN

    output, error, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source,
                                           chdir: File.expand_path("..", __dir__))

    assert status.success?, "#{error}\n#{output}"
    %w[printPureLet_roundtrip parsePureLet_rejects_malformed core_to_yarv_let_sound].each do |theorem|
      line = output.lines.find { |candidate| candidate.include?(theorem) && candidate.include?("axioms") }
      refute_nil line, "missing #print axioms output for #{theorem}:\n#{output}"
      axioms = line[/\[([^\]]*)\]/, 1].to_s.split(/,\s*/).reject(&:empty?)
      assert_empty axioms - %w[propext Classical.choice Quot.sound],
                   "unexpected axioms for #{theorem}: #{axioms}"
    end
    refute_includes output, "sorryAx"
    assert_includes output, "LET_MALFORMED:none"
    parse_line = output.lines.map(&:strip).find { |line| line.start_with?("LET_PARSE:") }
    refute_nil parse_line, output
    assert_includes parse_line, "PureLet.letIn"
    assert_includes output, "PureExpr.add"

    forms = output.lines.map(&:strip)
                   .select { |line| line.start_with?("LET1:", "LET2:", "LET3:") }
                   .map { |line| line.sub(/\ALET\d:/, "") }
    assert_equal [
      "(x = (2 + 3); (x * 4))",
      "(flag = (1 < 2); (!flag))",
      "(n = (10 - 3); (n <= 7))"
    ], forms

    ruby_script = <<~RUBY
      forms = #{forms.inspect}
      expected = [20, false, true]
      results = forms.each_with_index.map do |form, index|
        evaluated = eval(form)
        iseq = RubyVM::InstructionSequence.compile(form)
        raise "empty bytecode for \#{form}" if iseq.to_a.empty? || iseq.disasm.empty?
        compiled = iseq.eval
        raise "eval/iseq mismatch for \#{form}: \#{evaluated.inspect} vs \#{compiled.inspect}" unless evaluated == compiled
        raise "expected mismatch for \#{form}: \#{expected[index].inspect} vs \#{evaluated.inspect}" unless evaluated == expected[index]
        evaluated.to_s
      end
      puts results.join("\\n")
    RUBY
    ruby_output, ruby_error, ruby_status = Open3.capture3(RbConfig.ruby, "-e", ruby_script)
    assert ruby_status.success?, ruby_error
    assert_equal ["20", "false", "true"], ruby_output.lines.map(&:strip)
  end

  def test_tail_loop_and_trampoline_soundness_matches_lean_runtime
    runtime_path = File.expand_path("../LeanRuby/Emit/lean_runtime.rb", __dir__)
    ruby_script = <<~RUBY
      require #{runtime_path.dump}
      require "json"

      module TailProbe
        def self._step_even_tail(n)
          return true if n == 0
          LeanRuntime::TailCall.new(:_step_odd_tail, [n - 1])
        end

        def self._step_odd_tail(n)
          return false if n == 0
          LeanRuntime::TailCall.new(:_step_even_tail, [n - 1])
        end

        def self.even_tail(n)
          LeanRuntime.run_tail_calls(self, _step_even_tail(n))
        end

        def self.odd_tail(n)
          LeanRuntime.run_tail_calls(self, _step_odd_tail(n))
        end

        def self._step_sum_tail(n, acc)
          return acc if n == 0
          LeanRuntime::TailCall.new(:_step_sum_tail, [n - 1, acc + n])
        end

        def self.sum_tail(n)
          LeanRuntime.run_tail_calls(self, _step_sum_tail(n, 0))
        end

        def self.self_loop_countdown(n)
          while true
            return 0 if n == 0
            n = n - 1
            next
          end
        end

        def self.self_loop_sum(n, acc)
          while true
            return acc if n == 0
            n, acc = n - 1, acc + n
            next
          end
        end
      end

      begin
        depth = 5000
        payload = {
          "even_5000" => TailProbe.even_tail(depth),
          "odd_5000" => TailProbe.odd_tail(depth),
          "even_5001" => TailProbe.even_tail(depth + 1),
          "sum_5000" => TailProbe.sum_tail(depth),
          "self_loop" => [0, 1, 10, 5000].map do |n|
            [n, TailProbe.self_loop_countdown(n), TailProbe.self_loop_sum(n, 0)]
          end,
          "trampoline_sums" => [0, 1, 10, 5000].map do |n|
            [n, TailProbe.sum_tail(n)]
          end
        }
        puts JSON.generate(payload)
      rescue SystemStackError => error
        warn "SystemStackError: \#{error.message}"
        exit 1
      end
    RUBY

    ruby_output, ruby_error, ruby_status = Open3.capture3(RbConfig.ruby, "-e", ruby_script)
    assert ruby_status.success?, "#{ruby_error}\n#{ruby_output}"
    payload = JSON.parse(ruby_output)

    assert_equal true, payload.fetch("even_5000")
    assert_equal false, payload.fetch("odd_5000")
    assert_equal false, payload.fetch("even_5001")
    assert_equal 12_502_500, payload.fetch("sum_5000")

    expected = [0, 1, 10, 5000].map { |n| [n, 0, n * (n + 1) / 2] }
    assert_equal expected, payload.fetch("self_loop")
    assert_equal expected.map { |n, _countdown, sum| [n, sum] }, payload.fetch("trampoline_sums")
  end

  def test_runtime_guards_and_option_list_cases_lowering_differential
    lean_source = <<~LEAN
      import LeanRuby.Emit.RuntimeSoundness
      import LeanRuby.Frontend.Lower
      #print axioms LeanRuby.Emit.RuntimeSoundness.optionGuard_none
      #print axioms LeanRuby.Emit.RuntimeSoundness.optionGuard_some_iff
      #print axioms LeanRuby.Emit.RuntimeSoundness.listGuard_nil
      #print axioms LeanRuby.Emit.RuntimeSoundness.listGuard_cons_some_iff
      #print axioms LeanRuby.Emit.RuntimeSoundness.listGuard_rejects_bad_head
      #print axioms LeanRuby.Emit.RuntimeSoundness.utf8StringGuard_accepts_valid
      #print axioms LeanRuby.Emit.RuntimeSoundness.utf8StringGuard_rejects_invalid
      #print axioms LeanRuby.Emit.RuntimeSoundness.intEdiv_zero_dividend
      #print axioms LeanRuby.Emit.RuntimeSoundness.intEmod_zero_dividend
      #print axioms LeanRuby.Emit.RuntimeSoundness.intEdiv_neg_divisor
      #print axioms LeanRuby.Frontend.lowerCasesOptionExpr_semantics
      #print axioms LeanRuby.Frontend.lowerCasesListExpr_semantics
    LEAN

    output, error, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: lean_source,
                                           chdir: File.expand_path("..", __dir__))
    assert status.success?, "#{error}\n#{output}"
    %w[
      LeanRuby.Emit.RuntimeSoundness.optionGuard_none
      LeanRuby.Emit.RuntimeSoundness.optionGuard_some_iff
      LeanRuby.Emit.RuntimeSoundness.listGuard_nil
      LeanRuby.Emit.RuntimeSoundness.listGuard_cons_some_iff
      LeanRuby.Emit.RuntimeSoundness.listGuard_rejects_bad_head
      LeanRuby.Emit.RuntimeSoundness.utf8StringGuard_accepts_valid
      LeanRuby.Emit.RuntimeSoundness.utf8StringGuard_rejects_invalid
      LeanRuby.Emit.RuntimeSoundness.intEdiv_zero_dividend
      LeanRuby.Emit.RuntimeSoundness.intEmod_zero_dividend
      LeanRuby.Emit.RuntimeSoundness.intEdiv_neg_divisor
      LeanRuby.Frontend.lowerCasesOptionExpr_semantics
      LeanRuby.Frontend.lowerCasesListExpr_semantics
    ].each do |qualified|
      line = output.lines.find { |candidate| candidate.include?(qualified) && candidate.include?("axioms") }
      refute_nil line, "missing #print axioms output for #{qualified}:\n#{output}"
      axioms = line[/\[([^\]]*)\]/, 1].to_s.split(/,\s*/).reject(&:empty?)
      assert_empty axioms - %w[propext Classical.choice Quot.sound],
                   "unexpected axioms for #{qualified}: #{axioms}"
    end
    refute_includes output, "sorryAx"

    runtime_path = File.expand_path("../LeanRuby/Emit/lean_runtime.rb", __dir__)
    ruby_script = "require #{runtime_path.dump}\n" + <<~'RUBY'
      require "json"

      def euclidean_div(a, b)
        return 0 if b == 0

        q = a.abs / b.abs
        q = -q if (a < 0) != (b < 0)
        r = a - q * b
        q += (b > 0 ? -1 : 1) if r < 0
        q
      end

      def euclidean_mod(a, b)
        return a if b == 0

        a - euclidean_div(a, b) * b
      end

      failures = []

      nat_pairs = [[0, 0], [7, 0], [7, 3], [7, 4], [0, 3], [9, 3]]
      nat_pairs.each do |a, b|
        expected_div = b == 0 ? 0 : a / b
        expected_mod = b == 0 ? a : a % b
        actual_div = LeanRuntime.nat_div(a, b)
        actual_mod = LeanRuntime.nat_mod(a, b)
        unless actual_div == expected_div
          failures << "nat_div(#{a}, #{b}) = #{actual_div.inspect}, expected #{expected_div}"
        end
        unless actual_mod == expected_mod
          failures << "nat_mod(#{a}, #{b}) = #{actual_mod.inspect}, expected #{expected_mod}"
        end
      end

      int_values = [-7, -6, -3, -1, 0, 1, 3, 6, 7]
      int_results = {}
      int_values.each do |a|
        int_values.each do |b|
          expected_div = euclidean_div(a, b)
          expected_mod = euclidean_mod(a, b)
          actual_div = LeanRuntime.int_ediv(a, b)
          actual_mod = LeanRuntime.int_emod(a, b)
          int_results["#{a},#{b}"] = [actual_div, actual_mod]
          unless actual_div == expected_div
            failures << "int_ediv(#{a}, #{b}) = #{actual_div.inspect}, expected #{expected_div}"
          end
          unless actual_mod == expected_mod
            failures << "int_emod(#{a}, #{b}) = #{actual_mod.inspect}, expected #{expected_mod}"
          end
          next if b == 0

          unless actual_mod >= 0 && actual_mod < b.abs && a == b * actual_div + actual_mod
            failures << "Euclidean invariant failed for (#{a}, #{b}): q=#{actual_div}, r=#{actual_mod}"
          end
        end
      end

      def expect_argument_error(failures, label)
        yield
        failures << "#{label} unexpectedly accepted"
      rescue ArgumentError
        nil
      end

      nat_guard = {
        "0" => LeanRuntime.nat!(0),
        "42" => LeanRuntime.nat!(42)
      }
      expect_argument_error(failures, "nat!(-1)") { LeanRuntime.nat!(-1) }
      expect_argument_error(failures, 'nat!("3")') { LeanRuntime.nat!("3") }

      none = LeanRuntime.option!(nil)
      unless none.instance_of?(LeanRuntime::Option::None)
        failures << "option!(nil) did not return Option::None"
      end
      none_instance = LeanRuntime::Option::None.new
      some_instance = LeanRuntime::Option::Some.new(value: 1)
      unless LeanRuntime.option!(none_instance).equal?(none_instance)
        failures << "option!(Option::None) did not return the accepted value"
      end
      unless LeanRuntime.option!(some_instance).equal?(some_instance)
        failures << "option!(Option::Some) did not return the accepted value"
      end
      expect_argument_error(failures, "option!(1)") { LeanRuntime.option!(1) }

      source_array = [1, 2]
      copied = LeanRuntime.array!(source_array)
      failures << "array! did not return a copy" if copied.equal?(source_array)
      failures << "array! content mismatch" unless copied == source_array
      copied << 3
      failures << "array! copy is not private" unless source_array == [1, 2]
      expect_argument_error(failures, 'array!("abc")') { LeanRuntime.array!("abc") }

      valid_utf8 = "hello".encode(Encoding::UTF_8)
      accepted_string = LeanRuntime.str!(valid_utf8)
      failures << "str! accepted value mismatch" unless accepted_string == valid_utf8
      unless accepted_string.frozen? && accepted_string.encoding == Encoding::UTF_8
        failures << "str! accepted value is not a frozen UTF-8 String"
      end
      expect_argument_error(failures, "str!(invalid UTF-8)") do
        LeanRuntime.str!("\xFF".force_encoding("UTF-8"))
      end
      expect_argument_error(failures, "str!(ASCII-8BIT)") do
        LeanRuntime.str!("binary".b)
      end

      warn failures.join("\n") unless failures.empty?
      puts JSON.generate({ "failures" => failures, "nat_guard" => nat_guard, "int_results" => int_results })
      exit 1 unless failures.empty?
    RUBY

    ruby_output, ruby_error, ruby_status = Open3.capture3(RbConfig.ruby, "-e", ruby_script)
    assert ruby_status.success?, "#{ruby_error}\n#{ruby_output}"
    payload = JSON.parse(ruby_output)
    assert_empty payload.fetch("failures")
    assert_equal({ "0" => 0, "42" => 42 }, payload.fetch("nat_guard"))
    int_results = payload.fetch("int_results")
    assert_equal [0, 0], int_results.fetch("0,3")
    assert_equal [0, 7], int_results.fetch("7,0")
    assert_equal [0, 0], int_results.fetch("0,0")
    assert_equal [-3, 2], int_results.fetch("-7,3")
    assert_equal [3, 2], int_results.fetch("-7,-3")
    assert_equal [-2, 1], int_results.fetch("7,-3")
  end
end
