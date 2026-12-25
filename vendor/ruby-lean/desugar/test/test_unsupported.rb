# frozen_string_literal: true

require_relative "test_helper"

# Programs the desugarer must decline, and the reason it gives. Declining is
# how the front end stays faithful: a construct it cannot translate exactly is
# reported, never approximated.
class TestUnsupported < Minitest::Test
  include DesugarTestHelper

  EXAMPLES = {
    "a parse error" => ["1 +", "parse error"],
    "TracePoint line observation" => ["TracePoint.new(:line) { |tp| tp.lineno }",
                                      "TracePoint source-location events"],
    "a backtick string" => ["`ls`", "backtick x-string"],
    "a flip-flop" => ["if (a==1)..(a==2) then 1 end", "flip-flop operator"],
    "an unknown node type" => ["BEGIN { 1 }", "node type :pre_execution_node"],
    "pattern matching" => ["1 => a", "node type :match_required_node"],
    "case pattern without else" => ["case x; in 1; :one; end", "case pattern without else"],
    "case array find pattern" => ["case x; in [*, a, *]; a; else; nil; end",
                                  "case pattern :find_pattern_node"],
    "case hash rest pattern" => ["case x; in { a: , **rest }; rest; else; nil; end",
                                 "case hash rest pattern"],
    "eval of a string" => ['eval("1")', "eval of string"],
    "instance_eval of a string" => ['instance_eval("1")', "instance_eval of string"],
    "a for loop with a rest target" => ["for a, *b in c; end", "for multi-target with rest"],
    "**nil" => ["def f(*a, **nil) = 1", "keyword-rest :no_keywords_parameter_node"],
    "a splat in return" => ["def f = return *a", "splat in return"],
    "a safe-navigation multiple-assignment target" => ["a&.b, c = 1, 2", "parse error"],
    "a regex encoding flag" => ["/a/u", "regex encoding flag"],
    "a safe-navigation op-assign" => ["a&.b += 1", "safe-navigation op-assign"]
  }.freeze

  EXAMPLES.each do |label, (src, reason)|
    define_method(:"test_declines_#{test_name(label)}") { assert_unsupported(src, reason) }
  end

  def test_the_command_line_exits_3_with_the_reason
    exe = File.expand_path("../bin/export-json", __dir__)
    out, err, status = Open3.capture3(RbConfig.ruby, exe, stdin_data: "`ls`")
    assert_equal 3, status.exitstatus
    assert_empty out
    assert_includes err, "backtick x-string"
  end

  def test_internal_desugar_helpers_reject_unrecognized_prism_nodes
    desugar = Desugar.new
    node = Prism.parse("1").value
    cases = {
      alias_name: [node, "alias name"],
      call_block: [node, "call block type"],
      const_def_name: [node, "constant-path name"],
      else_of: [node, "if subsequent"],
      req_param: [node, "non-simple param"],
      interp_concat: [[node], "interp part"],
      massign_target: [node, "massign target"]
    }
    cases.each do |method, (argument, reason)|
      error = assert_raises(Desugar::Unsupported) { desugar.send(method, argument) }
      assert_includes error.message, reason
    end
  end

  def test_case_pattern_without_subject_is_rejected_by_the_desugar_rule
    node = Prism.parse("case; in 1; :one; else; :other; end").value.statements.body.first
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:desugar_case_match, node)
    end
    assert_includes error.message, "case pattern without subject"
  end

  def test_case_pattern_rejects_a_non_in_clause_node
    clause = Struct.new(:type).new(:when_node)
    node = Struct.new(:predicate, :else_clause, :conditions).new(:subject, :fallback, [clause])
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:desugar_case_match, node)
    end
    assert_includes error.message, "case pattern clause :when_node"
  end

  def test_case_pattern_rejects_a_guard_with_no_pattern
    guard = Struct.new(:type, :predicate, :statements).new(:if_node, :condition, nil)
    clause = Struct.new(:type, :pattern, :statements).new(:in_node, guard, nil)
    node = Struct.new(:predicate, :else_clause, :conditions).new(:subject, :fallback, [clause])
    error = assert_raises(Desugar::Unsupported) { Desugar.new.send(:desugar_case_match, node) }
    assert_includes error.message, "case pattern guard without pattern"
  end

  def test_case_pattern_unless_guard_rejects_a_missing_pattern
    guard = Struct.new(:type, :predicate, :statements).new(:unless_node, :condition, nil)
    clause = Struct.new(:type, :pattern, :statements).new(:in_node, guard, nil)
    node = Struct.new(:predicate, :else_clause, :conditions).new(:subject, :fallback, [clause])
    error = assert_raises(Desugar::Unsupported) { Desugar.new.send(:desugar_case_match, node) }
    assert_includes error.message, "case pattern guard without pattern"
  end

  def test_case_pattern_condition_rejects_an_unknown_nested_pattern
    pattern = Struct.new(:type).new(:unknown_nested_pattern)
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:case_pattern_condition, [:nil], pattern)
    end
    assert_includes error.message, "case pattern :unknown_nested_pattern"
  end

  def test_case_pattern_condition_rejects_find_patterns
    pattern = Prism.parse("case x; in [*, a, *]; a; else; nil; end").value.statements.body.first.conditions.first.pattern
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:case_pattern_condition, [:nil], pattern)
    end
    assert_includes error.message, "case array find pattern"
  end

  def test_case_pattern_alternation_rejects_variable_bindings
    pattern = Prism.parse("case x; in value | 1; nil; else; nil; end")
      .value.statements.body.first.conditions.first.pattern
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:case_pattern_condition, [:nil], pattern)
    end
    assert_includes error.message, "case pattern alternation with bindings"
  end

  def test_case_pattern_binding_check_recognizes_capture_and_wildcard
    desugar = Desugar.new
    capture = Prism.parse("case x; in value => 1; nil; else; nil; end")
      .value.statements.body.first.conditions.first.pattern
    wildcard = Prism.parse("case x; in _; nil; else; nil; end")
      .value.statements.body.first.conditions.first.pattern

    assert desugar.send(:case_pattern_has_binding?, capture)
    refute desugar.send(:case_pattern_has_binding?, wildcard)
  end

  def test_case_array_pattern_rejects_a_non_splat_rest_node
    pattern = Prism.parse("case x; in [a]; a; else; nil; end").value.statements.body.first.conditions.first.pattern
    invalid_rest = Struct.new(:type, :expression).new(:unknown_rest_node, nil)
    pattern.define_singleton_method(:rest) { invalid_rest }
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:case_array_pattern, [:nil], pattern)
    end
    assert_includes error.message, "case array rest pattern :unknown_rest_node"
  end

  def test_case_hash_pattern_rejects_non_association_elements
    pattern = Prism.parse("case x; in {}; nil; else; nil; end").value.statements.body.first.conditions.first.pattern
    invalid_element = Struct.new(:type).new(:unknown_element)
    pattern.define_singleton_method(:elements) { [invalid_element] }
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:case_hash_pattern, [:nil], pattern)
    end
    assert_includes error.message, "case hash pattern element :unknown_element"
  end

  def test_case_hash_pattern_rejects_an_association_without_a_key
    pattern = Prism.parse("case x; in {}; nil; else; nil; end").value.statements.body.first.conditions.first.pattern
    element = Struct.new(:type, :key, :value).new(:assoc_node, nil, nil)
    pattern.define_singleton_method(:elements) { [element] }
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:case_hash_pattern, [:nil], pattern)
    end
    assert_includes error.message, "case hash pattern key"
  end

  def test_numeric_literal_encoder_rejects_an_unmodeled_component
    error = assert_raises(Desugar::Unsupported) { Desugar.new.send(:numeric_lit, Complex(1, 2)) }
    assert_includes error.message, "imaginary component"
  end

  def test_massign_target_preparation_rejects_safe_navigation
    target = Object.new
    target.define_singleton_method(:type) { :call_target_node }
    target.define_singleton_method(:safe_navigation?) { true }

    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:prepare_massign_target, target, [])
    end
    assert_includes error.message, "safe-navigation massign target"
  end

  def test_massign_assignment_rejects_an_unrecognized_prepared_target
    error = assert_raises(Desugar::Unsupported) do
      Desugar.new.send(:assign_target, [:unknown_target], [:nil], [])
    end
    assert_includes error.message, "massign target descriptor :unknown_target"
  end
end
