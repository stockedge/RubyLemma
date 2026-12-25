require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalScopeTest < Minitest::Test
  def test_slot_swap_cannot_be_proved
    outer = [:x,:y]
    payload = {"integer"=>[true,true],"inner"=>RailsFormal::GenEvalScope.layout([]),
      "code"=>[["outer_read",3],["leave"]]}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenEvalScope.new.validate(outer,"x",payload,dir,{})
      assert_equal "unknown",r["status"]
    end
  end

  def test_same_return_cannot_hide_lost_outer_write
    payload = {"integer"=>[true,true],"inner"=>RailsFormal::GenEvalScope.layout([]),
      "code"=>[["push",7],["outer_write",3],["push",1],["leave"]]}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenEvalScope.new.validate([:x,:y],"x = 7; 1",payload,dir,{})
      assert_equal "unknown",r["status"]
      payload["code"][1] = ["outer_write",4]
      ok = RailsFormal::GenEvalScope.new.validate([:x,:y],"x = 7; 1",payload,dir,{})
      assert_equal "proved",ok["status"]
    end
  end

  def test_shadowed_local_is_not_the_parent_slot
    scopes = [[:item],[:item]]
    payload = {"integer"=>[true],"inner"=>RailsFormal::GenEvalScope.layout([]),
      "code"=>[["push",7],["write",3,2],["push",1],["leave"]]}
    Dir.mktmpdir do |dir|
      bad = RailsFormal::GenEvalScope.new.validate(scopes,"item = 7; 1",payload,dir,{})
      assert_equal "unknown",bad["status"]
      payload["code"][1] = ["outer_write",3]
      ok = RailsFormal::GenEvalScope.new.validate(scopes,"item = 7; 1",payload,dir,{})
      assert_equal "proved",ok["status"],ok.inspect
      assert_equal({"item"=>1},ok["write_depths"])
    end
  end

  def test_redefined_binding_with_identical_local_names
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","foreign_spec.rb"),<<~'RUBY')
        class OtherScope
          def self.make(x)
            binding
          end
        end
        class Redirected
          def binding
            OtherScope.make(90)
          end
          def compute(x)
            eval("x + 1",binding)
          end
        end
        RSpec.describe "overridden binding" do
          it { expect(Redirected.new.compute(3)).to eq(91) }
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      scopes = doc.dig("runtime","events").filter_map { |e| e["eval_scope"] }
      assert_equal [["unknown","frame_mismatch"]],scopes.map { |r| r.values_at("status","reason") }
    end
  end

  def test_actual_eval_frames
    src = <<~'RUBY'
      def compute(x,y)
        result = eval("z = x + y; x = z * 2; x - y")
        [result,x,defined?(z)]
      end
      def choose(x,flag)
        eval(flag ? "x = x + 1" : "x - 1")
      end
      def twice(x,y)
        eval("x += y")
        eval("x *= 2")
        x
      end
      def external(x,env)
        eval("x + 1",env)
      end
      def direct(x)
        eval("x += 1",binding)
        x
      end
      def nested(x,y)
        [10].each do |x; z|
          z = 7
          [11].each do |v|
            eval("y = v + z + x + y",binding)
            eval("x += y")
          end
        end
        [x,y]
      end
      RSpec.describe "eval scope" do
        it do
          expect(compute(2,3)).to eq([7,10,nil])
          expect(compute(-4,1)).to eq([-7,-6,nil])
          expect(choose(5,true)).to eq(6)
          expect(choose(5,false)).to eq(4)
          expect(choose(1.5,true)).to eq(2.5)
          x = 4
          expect(external(90,binding)).to eq(5)
          expect(twice(2,3)).to eq(10)
          expect(direct(4)).to eq(5)
          expect(nested(1,2)).to eq([1,30])
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","scope_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      results = events.map { |e| e["eval_scope"] }
      assert_equal %w[proved proved proved proved unknown unknown proved proved proved proved proved],results.map { |r| r && r["status"] },results.inspect
      assert_equal ["matched"]*9,results.select { |r| r["status"] == "proved" }.map { |r| r["runtime_comparison"] }
      assert_equal ["x"],results.first["outer_writes"]
      assert_equal ["z"],results.first["inner_locals"]
      assert_equal "input_type",results[4]["reason"]
      assert_equal "unsupported_context",results[5]["reason"]
      assert_equal [true,true,false],results.last(3).map { |r| r["explicit_binding"] }
      assert_equal [{"y"=>3},{"x"=>2}],results.last(2).map { |r| r["write_depths"] }
      assert_equal results.first["file"],results[1]["file"]
      assert_includes File.read(File.join(out,results.first["file"])),"theorem evalScope"
    end
  end
end
