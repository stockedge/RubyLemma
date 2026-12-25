require "minitest/autorun"
require_relative "../lib/rails_formal/gen_opencode"
require_relative "../lib/rails_formal/gen_app"

class GenOpencodeTest < Minitest::Test
  def request
    {"kind"=>RailsFormal::Gen03::REQUEST_KIND, "target"=>"PrivateClass.run", "input_type"=>"Int",
     "output_type"=>"Int", "variables"=>{"x"=>"Int"}, "allowed_evidence_ids"=>["private_spec.rb:1"],
     "expectations"=>[{"id"=>"private_spec.rb:1", "input"=>[17], "expected"=>18, "positive"=>true}]}
  end

  def test_redacted_data_and_reference_binding
    adapter = RailsFormal::GenOpencode.new
    mock = lambda { |text|
      refute_includes text, "PrivateClass"
      refute_includes text, "private_spec"
      assert_includes text, "17"
      JSON.generate({"type"=>"text", "part"=>{"text"=>JSON.generate({"target"=>"rule","evidence_ids"=>["e0"],"body"=>{}})}})
    }
    adapter.define_singleton_method(:invoke) { |text| mock.call(text) }
    result = adapter.propose(request)
    assert_equal ["private_spec.rb:1"], result["evidence_ids"]
    assert_equal "PrivateClass.run", result["target"]
  end

  def test_reject_tool_use_and_non_json
    ["not json", '{"type":"tool_use"}', '{"type":"error"}'].each do |s|
      adapter = RailsFormal::GenOpencode.new
      adapter.define_singleton_method(:invoke) { |_| s }
      assert_raises(ArgumentError) { adapter.propose(request) }
    end
  end
  def test_negative_booleans_are_explained_without_using_actual
    data = request.merge("output_type"=>"Bool", "expectations"=>[
      {"id"=>"private_spec.rb:1", "input"=>[17], "expected"=>true, "positive"=>false, "actual"=>777}
    ])
    adapter = RailsFormal::GenOpencode.new
    captured = nil
    adapter.define_singleton_method(:invoke) { |text| captured = text; "" }
    assert_raises(ArgumentError) { adapter.propose(data) }
    assert_includes captured, "rule(17) == false"
    refute_includes captured, "777"
  end
  def test_reproposal_is_bounded_and_only_for_live_inference
    app = RailsFormal::GenApp
    attempts = 0
    result = app.infer_with_checks("opencode") do
      attempts += 1
      raise RailsFormal::Gen08::InputError.new("invalid_input", "invalid_provider_candidate", 2) if attempts == 1
      {"status"=>"refuted", "reason"=>"expectation_value_mismatch"}
    end
    assert_equal 3, attempts
    assert_equal "refuted", result["status"]
    assert_equal 3, result["attempts"].length
    runs = 0
    app.infer_with_checks(nil) { runs += 1; {"status"=>"refuted"} }
    assert_equal 1, runs
    result = app.infer_with_checks("opencode") { {"status"=>"blocked"} }
    assert_equal 1, result["attempts"].length
  end
end
