require "minitest/autorun"
require_relative "../lib/rails_formal/gen_effect_matcher"
require_relative "../lib/rails_formal/gen_message"

class GenEffectGuardTest < Minitest::Test
  def statements(code)
    ast = Prism.parse(code)
    assert ast.success?, code
    ast.value.statements.body
  end

  def effect(source, positive: true)
    RailsFormal::GenEffectMatcher.decode(statements(source).first, positive: positive)
  end

  def test_separate_projection_and_bound_types
    delta = effect("change { Batch.count }.by_at_least(-2)")
    assert_equal "ge", delta["relation"]
    assert_equal(-2, delta["expected"])
    assert_equal delta["suffix"], effect("change(Batch, :count).by(4)")["suffix"]
    post = effect("change { Batch.count }.from(1).to(4)")
    refute_equal delta["suffix"], post["suffix"]
    assert_equal [1,4], post.values_at("before","expected")
    assert_nil effect("change { Batch.count }.by(3)",positive:false)
    assert_equal "#raise_error(Errors::Denied)",effect("raise_exception(Errors::Denied)")["suffix"]
    assert_equal "le",effect("have_enqueued_job(Ping).at_most(2).times")["relation"]
    refute_equal effect("have_enqueued_job(Ping).with(3)")["suffix"],
                 effect('have_enqueued_job(Ping).with("3")')["suffix"]
  end

  def test_executable_or_ambiguous_forms_are_excluded
    ["change { log!; Batch.count }", "change { Batch&.count }", "change { Batch.count + 1 }",
     "change { Batch.count }.by(n)", "change { Batch.count }.by(1).by(2)",
     "raise_error(make_exception)", "raise_error(TypeError) { log! }",
     "have_enqueued_job(Ping).with(fetch_id)", "have_enqueued_job(Ping).once.twice",
     "have_enqueued_job(Ping).with(1).with(2)"].each { |source| assert_nil effect(source), source }
  end

  def test_messages_reject_unbound_or_competing_actions
    prefix = "expect(Sink).to receive(:post)"
    [prefix + "; submit(3)", prefix + "; Queue.send_it(1); Queue.send_it(2)",
     prefix + ".and_return(4); Queue.send_it(1)", prefix + ".with(dynamic); Queue.send_it(1)",
     "allow(Other).to receive(:post); Queue.send_it(1); expect(Sink).to have_received(:post)"].each do |code|
      assert_nil RailsFormal::GenMessage.decode(statements(code)), code
    end
    neg = RailsFormal::GenMessage.decode(statements("expect(Sink).not_to receive(:post); Queue.send_it(0)"))
    assert_equal [0,true,"eq"],neg.values_at("expected","positive","relation")
  end
end
