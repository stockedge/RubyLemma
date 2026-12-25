require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenBoundsTest < Minitest::Test
  def identity
    {"pre"=>{"op"=>"const","value"=>true}, "body"=>{"op"=>"var","name"=>"x"}}
  end

  def test_relations_are_constraints_not_samples
    rows = [["ge",3,2,true],["between_exclusive",4,3,true],["between_inclusive",6,1,false],["eq",7,7,true]].map do |rel,x,k,pos|
      {"id"=>x.to_s,"target"=>"Rule.id","input"=>[x],"expected"=>k,"positive"=>pos,
       "relation"=>rel}.merge(rel.start_with?("between") ? {"upper"=>5} : {})
    end
    result = RailsFormal::GenApp.prove(rows, identity, nil)
    assert_equal "proved", result["status"], result["reason"]
    assert_includes result["lean_source"], "generalization_sound"
    assert_includes result["lean_source"], "strict_separation"
    assert_includes result["lean_source"], " < "
    rows[1]["upper"] = 4
    assert_equal "refuted", RailsFormal::GenApp.prove(rows, identity, nil)["status"]
    rows[1]["relation"] = "unknown"
    refute_equal "proved", RailsFormal::GenApp.prove(rows, identity, nil)["status"]
  end

  def test_static_and_dynamic_match
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "score_spec.rb"), <<~SPEC)
        class Score
          def self.value(n) = n
        end
        RSpec.describe Score do
          it { expect(Score.value(5)).to be > 2 }
          it { expect(Score.value(5)).not_to be_between(0,5).exclusive }
          it { expect(Score.value(8)).to eq(8) }
        end
      SPEC
      [false,true].each do |runtime|
        result = RailsFormal::GenApp.analyze(dir, {"Score.value"=>identity}, nil, runtime: runtime)
        assert_equal "proved", result["status"], result["issues"].inspect
        assert_equal 3, result.dig("counts","proved_assertions")
      end
    end
  end
end
