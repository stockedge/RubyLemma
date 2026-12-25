require "minitest/autorun"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalReplayTest < Minitest::Test
  Replay = RailsFormal::GenEvalReplay
  Scope = RailsFormal::GenEvalScope

  def frame(x,y)
    binding
  end

  def test_real_iseq_and_binding_differential
    rng = Random.new(1515)
    numbers = [0,-1,1,2**100,-2**129] + Array.new(6) { rng.rand(-1000..1000) }
    numbers.product(%w[+ - *],%w[+ - *]).each do |x,op,update|
      y = numbers.sample(random:rng)
      env = frame(x,y)
      text = "t = x #{op} y; y #{update}= t; x = y - x; x * t"
      prediction = nil
      trace = TracePoint.new(:script_compiled) do |tp|
        next unless tp.method_id == :eval && tp.eval_script == text
        payload = Scope.capture(tp,tp.instruction_sequence,[env,true,{}])
        prediction = Replay.predict(payload,[[:x,:y],[x,y]],[[0,1]])
      end
      value = trace.enable { env.eval(text) }
      expected = [value,[[:x,:y],[:x,:y].map { |k| env.local_variable_get(k) }],[env.local_variable_get(:t)]]
      assert_equal expected,prediction,[text,x,y].inspect
    end
  end

  def test_limits_and_malformed_programs
    assert Replay.bounded?(-(1 << 4096))
    assert Replay.bounded?((1 << 4096)-1)
    refute Replay.bounded?(1 << 4096)
    refute Replay.bounded?(-(1 << 4096)-1)
    programs = [
      [["outer_read",2]], [["outer_read",4]], [["read",3,2]],
      [["dup"]], [["pop"]], [["add"]], [["outer_write",3]],
      [["outer_read",3],["push",2],["mul"]], [["push",1],["dup"]],
      [["unknown"]], [["push",1],["leave"]]
    ]
    programs.each do |code|
      scope = {"code"=>code + [["leave"]],"inner_size"=>0}
      assert_nil Replay.predict(scope,[[:x],[1 << 4095]],[[0]]),code.inspect
    end
  end
end
