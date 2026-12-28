require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_observed_laws"

class YarvObservedLawsTest < Minitest::Test
  def project
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      path = File.join(root,"spec","values_spec.rb")
      File.binwrite(path,<<~SPEC)
        RSpec.describe "private label" do
          def amount = @value
          it "checks values" do
            @value = -2
            expect(amount).to eq(-2)
            @value = 4
            expect(amount).to eq(4)
          end
        end
      SPEC
      yield root,path
    end
  end

  def check(root,candidates:nil,&block)
    provider = Object.new
    provider.define_singleton_method(:invoke, &(block || ->(_) { flunk "unexpected inference" }))
    Dir.mktmpdir do |dir|
      RailsFormal::YarvObservedLaws.new(provider:provider).analyze(root:root,dir:dir,candidates:candidates)
    end
  end

  def test_relations_check_intermediate_writes_even_when_endpoints_agree
    model = RailsFormal::YarvObservedLaws.new
    mapping = {"b"=>["UPDATE","ledger","b","id",2],"a"=>["UPDATE","ledger","a","id",2]}
    traces = {"one"=>[{"op"=>"DEFER","state"=>[]},{"op"=>"BEGIN","state"=>[8,2]},
                      {"op"=>"UPDATE","state"=>[5,5]},{"op"=>"COMMIT","state"=>[4,6]}]}
    states = model.send(:snapshots,traces,mapping)
    assert_equal [[8,2],[5,5],[4,6]],states
    groups = {}
    cross = model.send(:relation_groups,states,mapping,groups)
    assert_equal [6,0,-2],groups.fetch("difference:a:b").map { |r| r["expected"] }
    rows = [{"actual"=>8,"expected"=>8,"polarity"=>"to","accessor"=>"a"}]
    bounds = {"a"=>{"lower"=>4,"upper"=>8,"step"=>4},
              "sum:a:b"=>{"lower"=>10,"upper"=>10,"step"=>1},
              "difference:a:b"=>{"lower"=>-2,"upper"=>6,"step"=>2}}
    Dir.mktmpdir do |dir|
      check = lambda do
        proof = RailsFormal::YarvObservation.proof(rows) + model.send(:laws,rows,bounds) +
          model.send(:relation_laws,states,cross,bounds)
        RailsFormal::GenAudit.verify(dir,"cells.lean",proof)["status"]
      end
      assert_equal "proved",check.call
      states[1] = [6,6]
      assert_equal "unknown",check.call
    end
    traces["one"][2]["state"] = [nil,5]
    assert_raises(ArgumentError) { model.send(:snapshots,traces,mapping) }
    assert_raises(ArgumentError) { model.send(:snapshots,traces,{"a"=>mapping["b"],"b"=>mapping["b"]}) }
  end

  def test_db_deltas_keep_examples_and_targets_separate
    model = RailsFormal::YarvObservedLaws.new
    rows = [["a","x",3],["b","x",11],["a","y",8],["a","x",-1],["a","y",8]].each_with_index.map do |(id,name,v),i|
      {"example"=>id,"accessor"=>name,"expected"=>v,"event"=>i}
    end
    pairs = model.send(:transitions,rows,{"y"=>nil,"x"=>nil})
    assert_equal [[0,3,-4],[2,4,0]],pairs.map { |p| p.values_at("from","to","expected") }
    assert_raises(ArgumentError) { model.send(:transitions,rows.take(2),{"x"=>nil}) }
    assert_raises(ArgumentError) { model.send(:transitions,rows,{"x"=>nil,"z"=>nil}) }
  end

  def test_anonymous_inference_and_current_source_replay
    project do |root,path|
      prompts = []
      result = check(root) do |prompt|
        prompts << prompt
        [JSON.generate(type:"text",part:{text:JSON.generate(lower:-2,upper:4,step:2)}),
         JSON.generate(type:"step_finish",part:{reason:"stop"})].join("\n")
      end
      assert_equal "proved",result["status"],result.inspect
      assert_equal "unknown",result["project_proof"]
      assert_equal "unknown",result["unseen_executions"]
      assert_equal 2,result["sites"].map { |r| r["start_offset"] }.uniq.size
      assert_equal 1,prompts.size
      refute_match(/amount|private label|values_spec/,prompts.first)
      candidate = result.fetch("candidates")
      assert_equal "proved",check(root,candidates:candidate)["status"]
      candidate["bounds"]["amount"]["step"] = 4
      assert_equal "unknown",check(root,candidates:candidate)["status"]
      candidate["bounds"]["amount"]["step"] = 2
      File.open(path,"ab") { |f| f.write("# changed\n") }
      assert_equal "unknown",check(root,candidates:candidate)["status"]
    end
  end

  def test_no_partial_inference_on_negated_or_failed_examples
    project do |root,path|
      original = File.binread(path)
      ["not_to eq(3)","to eq(3)"].each do |replacement|
        File.binwrite(path,original.sub("to eq(4)",replacement))
        result = check(root)
        assert_equal "unknown",result["status"]
        refute result.key?("candidates")
      end
    end
  end
end
