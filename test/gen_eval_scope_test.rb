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

  def test_handler_frame_paths
    src = <<~'RUBY'
      def guarded_calc(x)
        eval("x + 1")
      rescue ZeroDivisionError
        99
      ensure
        x = 42
      end
      RSpec.describe "handler frames" do
        it { expect(guarded_calc(2)).to eq(3) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","handler_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      scopes = runtime.fetch("events").filter_map { |e| e["eval_scope"] }
      assert_equal ["proved"],scopes.map { |s| s["status"] },scopes.inspect
    end
  end

  def test_handler_frame_digest
    src = "def f(x); eval('x'); rescue; 99; ensure; x = 42; end"
    digest = ->(body,path) do
      seq = RubyVM::InstructionSequence.compile(body,path,path).to_a
      RailsFormal::GenGuardRuntime.digest(seq[13].find { |op| Array === op && op.first == :definemethod }[2])
    end
    expected = digest.call(src,"a.rb")
    refute_nil expected
    refute_equal expected,digest.call(src.sub("99","98"),"a.rb")
    refute_equal expected,digest.call(src.sub("42","43"),"a.rb")
    assert_equal expected,digest.call(src,"b.rb")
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

  def test_payload_dispatch_rejects_equal_result_with_side_effect
    src = <<~'RUBY'
      def shifted(x)
        eval("x = x.succ; x * 2")
      end
      def signed_steps(x)
        eval("t = (~x).succ; x = (+(-t)).next.pred")
      end
      def distance(x)
        eval("x.magnitude.abs")
      end
      module EqualPred
        refine Integer do
          def pred
            self - 1
          end
        end
      end
      using EqualPred
      def refined_step(x)
        eval("x.pred")
      end
      RSpec.describe "payload dispatch" do
        it do
          expect(shifted(2)).to eq(6)
          calls = []
          original = Integer.instance_method(:succ)
          begin
            Integer.define_method(:succ) { calls << self; self + 1 }
            expect(shifted(2)).to eq(6)
          ensure
            Integer.define_method(:succ,original)
          end
          expect(calls).to include(2)
          expect(shifted(2)).to eq(6)
          expect(signed_steps(-4)).to eq(-4)
          expect(distance(-9)).to eq(9)
          original = Integer.instance_method(:magnitude)
          begin
            Integer.define_method(:magnitude) { calls << self; abs }
            expect(distance(-9)).to eq(9)
          ensure
            Integer.define_method(:magnitude,original)
          end
          expect(calls).to include(-9)
          expect(refined_step(7)).to eq(6)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","dispatch_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      scopes = doc.dig("runtime","events").filter_map { |e| e["eval_scope"] }
      assert_equal %w[proved unknown proved proved proved unknown unknown],scopes.map { |s| s["status"] },scopes.inspect
      assert_equal %w[matched changed_dispatch matched matched matched changed_dispatch changed_dispatch],scopes.map { |s| s["runtime_comparison"] }
      assert_equal "changed_dispatch",scopes[1]["reason"]
    end
  end

  def test_observed_division_methods
    src = <<~'RUBY'
      def divide(x,d)
        eval("x += 3; x = x.div(d); x += 5; x = x.modulo(d - 1)")
      end
      module OtherDiv
        refine Integer do
          def div(other)
            raise ZeroDivisionError
          end
        end
      end
      using OtherDiv
      def imitate(x,d)
        eval("x += 3; x = x.div(d)")
      end
      RSpec.describe "division methods" do
        it do
          expect { divide(-10,0) }.to raise_error(ZeroDivisionError)
          expect { divide(-10,1) }.to raise_error(ZeroDivisionError)
          expect(divide(-10,3)).to eq(0)
          expect { imitate(-10,0) }.to raise_error(ZeroDivisionError)
        end
      end
    RUBY
    check_division_outcomes(src,'"opt_send_without_block" "modulo"','"opt_send_without_block" "div"')
  end

  def test_observed_division_outcomes
    src = <<~'RUBY'
      def calculate(x,d)
        eval("x += 3; x /= d; x += 5; x %= d - 1")
      end
      module FakeDivision
        refine Integer do
          def /(other)
            raise ZeroDivisionError
          end
        end
      end
      using FakeDivision
      def imitation(x,d)
        eval("x += 3; x /= d")
      end
      RSpec.describe "observed faults" do
        it do
          expect { calculate(-10,0) }.to raise_error(ZeroDivisionError)
          expect { calculate(-10,1) }.to raise_error(ZeroDivisionError)
          expect(calculate(-10,3)).to eq(0)
          expect { imitation(-10,0) }.to raise_error(ZeroDivisionError)
        end
      end
    RUBY
    check_division_outcomes(src,'"opt_mod" "%"','"opt_div" "/"')
  end

  def check_division_outcomes(src,original,replacement)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","fault_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      rows = runtime["events"].filter_map { |e| e["eval_scope"] }
      imitation = rows.pop
      assert_equal "unknown",imitation["status"]
      assert_equal "changed_dispatch",imitation["exception_comparison"]
      assert_equal ["matched","matched",nil],rows.map { |r| r["exception_comparison"] }
      assert_equal ["floorDiv","floorMod",nil],rows.map { |r| r["fault_operation"] }
      assert_equal ["unknown"]*3,rows.map { |r| r["status"] }
      assert_equal "matched",rows.last["runtime_comparison"]
      assert_equal ["proved"]*3,rows.map { |r| r.dig("outcome_certificate","status") }
      files = rows.map { |r| r.dig("outcome_certificate","file") }.uniq
      assert_equal 1,files.size
      proof = File.read(File.join(out,files.first),encoding:"UTF-8")
      assert_includes proof,"theorem decodedEvalAgreement"
      [[0,".zeroDivisionError",-7],[1,".zeroDivisionError",-2],[3,".returned 0",0]].each do |d,result,x|
        proof << "\nexample : evalBody (-10) #{d} = some (#{result},[[],[some (#{x}),some #{d}]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"observed.lean",proof)["status"]
      bad = proof.sub(original,replacement)
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"altered.lean",bad)["status"]
    end
  end

  def test_observed_raw_body
    evidence = RailsFormal::GenEvalHandlerEvidence
    raw = [["getlocal_WC_1",3],["putobject_INT2FIX_1_"],["opt_plus",{"mid"=>"+","flag"=>16,"orig_argc"=>1}],["leave"]]
    assert_nil evidence.render_body(nil)
    assert_nil evidence.render_body([["leave",nil]])
    assert_nil evidence.render_body([["getlocal",3,-1]])
    assert_nil evidence.render_body([["opt_plus",{"mid"=>"+","flag"=>"16","orig_argc"=>1}]])
    assert_nil evidence.render_body([["leave\nend EvalScope"]])
    good = evidence.render_body(raw)
    refute_nil good
    raw[2] = ["opt_minus",{"mid"=>"-","flag"=>16,"orig_argc"=>1}]
    changed = evidence.render_body(raw)
    refute_nil changed
    cls = RailsFormal::GenEvalScope
    payload = {"inner"=>cls.layout([]),"integer"=>[true],"code"=>[["outer_read",3],["push",1],["add"],["leave"]]}
    Dir.mktmpdir do |dir|
      cache = {}
      [good,changed].zip(%w[proved unknown]).each do |body,status|
        assert_equal status,cls.new.validate([[:x]],"x + 1",payload,dir,cache,raw_body:body)["status"]
      end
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
      results.select { |r| r["status"] == "proved" }.each do |r|
        assert_match(/\A[0-9a-f]{64}\z/,r.fetch("raw_instruction_sha256"))
        assert_includes File.read(File.join(out,r.fetch("file"))),"theorem decodedEvalAgreement"
      end
      assert events.none? { |e| e.key?("scope_input") }
      assert_includes doc.fetch("eval_frame_candidates").map { |row| row["raw_instruction_comparison"] },"matched"
      assert_includes File.read(File.join(out,results.first["file"])),"theorem evalScope"
    end
  end
end
