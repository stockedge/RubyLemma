# frozen_string_literal: true

require_relative "test_helper"
require "roundtrip"
require "rbconfig"

# The round-trip check (`Roundtrip.check`) and the observation it rests on
# (`Observe.run`), which runs a program under CRuby. Each test here starts a
# CRuby process.
class TestRoundtrip < Minitest::Test
  # Prints "x" each time `x` is evaluated, and `x` is falsy.
  ORDER = "def x; print \"x\"; nil; end; x && 1"

  def test_a_faithful_translation_agrees
    result = Roundtrip.check(ORDER)
    assert_equal :agree, result.status
    assert result.normal_form
    assert result.ast_idempotent
  end

  def test_top_level_return_terminates_with_a_process_level_observation
    _core, _coverage, has_top_level_return = Desugar.program("return 7", with_metadata: true)
    result = Roundtrip.check("puts :before; return 7; puts :after")

    assert has_top_level_return
    assert_equal :agree, result.status, result.reason
    assert_equal "before\n", result.obs_src.stdout
    assert_equal "<top-level-return>", result.obs_src.value
    assert_equal result.obs_src, result.obs_core
  end

  def test_top_level_return_runs_ensure_before_termination
    result = Roundtrip.check("begin; puts :before; return 7; ensure; puts :ensured; end; puts :after")

    assert_equal :agree, result.status, result.reason
    assert_equal "before\nensured\n", result.obs_src.stdout
    assert_equal result.obs_src, result.obs_core
  end

  def test_return_inside_a_lambda_targets_the_lambda
    _core, _coverage, has_top_level_return = Desugar.program("f = -> { return 7; 9 }", with_metadata: true)
    result = Roundtrip.check("f = -> { return 7; 9 }; puts f.call")

    refute has_top_level_return
    assert_equal :agree, result.status, result.reason
    assert_equal "7\n", result.obs_src.stdout
    assert_equal "nil", result.obs_src.value
  end

  def test_parser_failure_is_reported_as_out_of_fragment
    result = Roundtrip.check("def broken(\n")
    assert_equal :out_of_fragment, result.status
    assert_equal "parse error", result.reason
  end

  def test_implicit_it_roundtrip_preserves_implicit_parameter_metadata
    result = Roundtrip.check("Proc.new { it }.parameters")
    assert_equal :agree, result.status
    assert_equal "{ it }", result.rendered[/\{.*\}/]
    assert result.normal_form
  end

  def test_explicit_it_parameter_remains_explicit
    result = Roundtrip.check("Proc.new { |it| it }.parameters")
    assert_equal :agree, result.status
    assert_equal "{ |it| it }", result.rendered[/\{.*\}/]
    assert result.normal_form
  end

  def test_source_location_literals_keep_file_and_line_context
    filepath = "app/policies/leave_policy.rb"
    result = Roundtrip.check("def location\n  [__FILE__, __LINE__]\nend\nlocation",
                             filepath: filepath)

    assert_equal :agree, result.status, result.reason
    assert_includes result.rendered, "\"#{filepath}\""
    assert_includes result.rendered, "2"
    assert result.normal_form
    assert_equal "[\"#{filepath}\", 2]", result.obs_src.value
  end

  def test_source_line_after_multiple_lines_is_preserved
    result = Roundtrip.check("first = 1\nsecond = 2\n__LINE__")

    assert_equal :agree, result.status, result.reason
    assert_equal "3", result.obs_src.value
  end

  def test_source_file_without_a_filepath_uses_the_empty_parse_path
    result = Roundtrip.check("__FILE__")

    assert_equal :agree, result.status, result.reason
    assert_equal "\"<compiled>\"", result.obs_src.value
  end

  def test_evaluating_an_operand_twice_is_caught_by_the_output
    result = Roundtrip.check(ORDER, inject_bug: true)
    assert_equal :disagree, result.status
    assert_equal :trace, result.bucket
    assert_equal 'stdout: "x" vs "xx"', result.reason
  end

  def test_evaluating_a_logical_operand_twice_is_caught_by_the_output
    result = Roundtrip.check('def left; print "l"; nil; end; def right; print "r"; 1; end; left && right',
                             inject_bug: true)
    assert_equal :disagree, result.status
    assert_equal :trace, result.bucket
    assert_equal 'stdout: "l" vs "ll"', result.reason
  end

  def test_non_source_location_tracepoint_events_remain_in_fragment
    result = Roundtrip.check("TracePoint.new(:c_call) {}.enable { 1 + 2 }")
    assert_equal :agree, result.status, result.reason
  end

  def test_tracepoint_constructor_with_no_event_does_not_change_other_constructors
    tracepoint = Roundtrip.check("TracePoint.new")
    assert_equal :agree, tracepoint.status, tracepoint.reason

    ordinary = Roundtrip.check("Object.new")
    assert_equal :agree, ordinary.status, ordinary.reason
  end

  def test_empty_source_location_tracepoint_callback_remains_in_fragment
    result = Roundtrip.check("TracePoint.new(:line) { }.enable { 1 + 2 }")
    assert_equal :agree, result.status, result.reason
  end

  def test_tracepoint_constant_path_preserves_native_name_error
    result = Roundtrip.check("::TracePoint::Line")
    assert_equal :agree, result.status, result.reason
    assert_equal ["NameError", "uninitialized constant TracePoint::Line"], result.obs_src.exc
  end

  def test_a_declined_program_is_reported_with_the_reason
    result = Roundtrip.check("`ls`")
    assert_equal :out_of_fragment, result.status
    assert_includes result.reason, "backtick x-string"
  end

  def test_an_exception_is_part_of_the_observation
    result = Roundtrip.check('raise ArgumentError, "m"')
    assert_equal :agree, result.status
    assert_equal %w[ArgumentError m], result.obs_src.exc
  end

  def test_the_triage_of_a_disagreement
    a = Observe::Obs.new(stdout: "a", value: "1")
    assert_equal :value_exc, Roundtrip.bucket_for(a, Observe::Obs.new(stdout: "a", value: "2"))
    assert_equal :trace, Roundtrip.bucket_for(a, Observe::Obs.new(stdout: "b", value: "1"))
    assert_equal 'value: "1" vs "2" | exc: nil vs ["E", "m"]',
                 Roundtrip.diff(a, Observe::Obs.new(stdout: "a", value: "2", exc: %w[E m]))
  end

  def test_observe_captures_output_and_value
    assert_equal({ stdout: "1\n", value: ":sym", exc: nil, error: nil }, Observe.run("puts 1; :sym").to_h)
  end

  def test_oracle_defaults_to_the_running_ruby_when_homebrew_is_unavailable
    original_path = ENV.fetch("PATH")
    ENV["PATH"] = ""
    assert_equal RbConfig.ruby, Observe.default_oracle
  ensure
    ENV["PATH"] = original_path
  end

  def test_observe_hides_object_addresses
    assert_equal "#<Object:0xXXXX>\n", Observe.run("p Object.new").stdout
  end

  def test_observe_survives_a_value_that_cannot_be_inspected
    assert_equal "<uninspectable>", Observe.run("x = Object.new; def x.inspect = raise; x").value
  end

  def test_observe_stops_a_program_that_runs_too_long
    assert_equal "timeout", Observe.run("sleep 5", timeout: 1).error
  end
end
