require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_inference"

class YarvInferenceTest < Minitest::Test
  SPEC = <<~SPEC
    RSpec::Matchers.define(:past_limit) { |floor| match { |value| value > floor } }
    RSpec::Matchers.define(:positive_int) { match { |actual| actual > 0 } }
    RSpec.describe "confidential label" do
      it "checks both" do
        expect(4).to past_limit(2)
        expect(4).to positive_int
        expect(0).not_to positive_int
      end
    end
  SPEC

  def infer(dir,source=SPEC,&block)
    provider = Object.new
    provider.define_singleton_method(:invoke) { |prompt| block.call(prompt) }
    RailsFormal::YarvInference.new(provider:provider).analyze(source:source,dir:dir)
  end

  def self.events(expr)
    [JSON.generate(type:"text",part:{text:JSON.generate(predicate:expr)}),
     JSON.generate(type:"step_finish",part:{reason:"stop"})].join("\n")
  end

  def test_indexed_inference_preserves_arity_and_exception_domain
    source = <<~SPEC
      RSpec::Matchers.define(:confidential_branch) do |branch_slot, secret_limit|
        match { |private_value| [private_value < secret_limit, private_value == secret_limit][branch_slot] }
      end
      RSpec::Matchers.define(:choose_flag) do |position|
        match { |entry| [entry == 0, entry > 2][position] }
      end
      RSpec.describe "private label" do
        it "checks both" do
          expect(3).to confidential_branch(0, 5)
          expect { expect(5).to confidential_branch(#{1 << 100}, 5) }.to raise_error(RangeError)
          expect(0).to choose_flag(0)
          expect(1).not_to choose_flag(-1)
        end
      end
    SPEC
    ["[x1 == 0, x1 > 2][x0]", "[[x1 == 0, x1 > 2]][x0]"].each_with_index do |flag,i|
      Dir.mktmpdir do |dir|
        prompts = Queue.new
        result = infer(dir,source) do |prompt|
          prompts << prompt
          YarvInferenceTest.events(prompt.include?("x0, x1, x2") ? "[x2 < x1, x2 == x1][x0]" : flag)
        end
        assert_equal 2,prompts.size
        2.times do
          prompt = prompts.pop
          refute_match(/confidential_branch|private label|branch_slot|secret_limit|private_value|choose_flag|RSpec/,prompt)
          assert_includes prompt,"RangeError"
          assert_includes prompt,'{"op":"newarray","n":2}'
        end
        assert_equal i.zero? ? "proved" : "unknown",result["status"],result.inspect
        assert_equal "[private_value < secret_limit, private_value == secret_limit][branch_slot]",
                     result.dig("candidates","confidential_branch")
      end
    end
  end

  def test_parallel_anonymized_inference
    Dir.mktmpdir do |dir|
      calls = Queue.new
      result = infer(dir) do |prompt|
        calls << prompt
        YarvInferenceTest.events(prompt.include?("x0, x1") ? "x1 > x0" : "x0 > 0")
      end
      assert_equal "proved",result["status"],result.inspect
      assert_equal 2,calls.size
      2.times do
        prompt = calls.pop
        refute_match(/past_limit|positive_int|confidential|floor|actual|RSpec/,prompt)
        assert_includes prompt,"Examples"
      end
      saved = JSON.parse(File.binread(File.join(dir,"candidates.json")))
      assert_equal({"past_limit"=>"value > floor","positive_int"=>"actual > 0"},saved)
      assert_equal result["candidates"],saved
      assert_equal Digest::SHA256.file(File.join(dir,"spec_yarv.lean")).hexdigest,result.dig("certificate","sha256")
    end
  end

  def test_overfit_does_not_pass
    Dir.mktmpdir do |dir|
      result = infer(dir) do |prompt|
        YarvInferenceTest.events(prompt.include?("x0, x1") ? "x1 > x0" : "x0 > 1")
      end
      assert_equal "unknown",result["status"]
      assert_equal "unknown",result.dig("certificate","status")
    end
  end

  def test_unavailable_or_invalid_provider
    Dir.mktmpdir do |dir|
      assert_equal "blocked",infer(dir) { raise Errno::ENOENT }["status"]
      valid = self.class.events("x0 > 0")
      [valid.lines.first,"{}", "oops", self.class.events("eval('raise')"),
       self.class.events("x5 > 1"),valid.sub("stop","length"),
       JSON.generate(type:"tool_use") + "\n" + valid].each do |response|
        assert_equal "unknown",infer(dir) { response }["status"]
      end
      assert_empty Dir.children(dir)
    end
  end

  def test_division_inference_preserves_exception_domain
    source = <<~SPEC
      RSpec::Matchers.define(:large_ratio) { |d| match { |n| n / d > 1 } }
      RSpec.describe "ratio" do
        it "compares" do
          expect(3).not_to large_ratio(2)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      prompts = Queue.new
      provider = lambda do |prompt|
        prompts << prompt
        YarvInferenceTest.events("x1 / x0 > 1")
      end
      result = infer(dir,source,&provider)
      assert_equal "proved",result["status"],result.inspect
      assert_includes prompts.pop(true),"opt_div uses Ruby floor division"
      assert_equal "n / d > 1",result.dig("candidates","large_ratio")
      fault = source.sub("large_ratio(2)","large_ratio(0)")
      assert_equal "unknown",infer(dir,fault,&provider)["status"]
    end
  end

  def test_unsupported_input_is_never_sent
    Dir.mktmpdir do |dir|
      result = infer(dir,SPEC.sub("expect(4)","expect(eval('raise'))")) { raise "unexpected provider call" }
      assert_equal "unknown",result["status"]
    end
  end
end
