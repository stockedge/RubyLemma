require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_spec_bridge"

class YarvSpecBridgeTest < Minitest::Test
  B = RailsFormal::YarvSpecBridge
  SOURCE = <<~'SPEC'
    RSpec::Matchers.define :within_square do |center, limit|
      match do |actual|
        delta = actual - center
        delta *= delta
        delta <= limit
      end
    end

    RSpec::Matchers.define :positive_int do
      match { |actual| actual > 0 }
    end

    RSpec.describe "integer checks" do
      context "boundary" do
        it "includes equality" do
          expect(-3).to within_square(-1, 4)
          expect(-3).not_to within_square(-1, 3)
        end
        it "checks signs" do
          expect(0).to_not positive_int
          expect(4).to positive_int
        end
      end
    end
  SPEC

  def test_integer_equality_methods
    source = <<~SPEC
      RSpec::Matchers.define :same_number do |target|
        match { |x| x.eql?(target) && target === x }
      end
      RSpec.describe "integer equality" do
        it "checks both comparisons" do
          expect(-4).to same_number(-4)
          expect(6).not_to same_number(-4)
          expect(6 === 6 ? 3 : 4).to same_number(3.eql?(4) ? 4 : 3)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      laws = {"same_number"=>"x == target && target == x"}
      ["x.eql?(1.0)", "x.eql?(true)", "x.eql?(target, target)", "x&.eql?(target)"].each do |call|
        invalid = source.sub("x.eql?(target)",call)
        assert_equal "unknown",B.analyze(source:invalid,dir:dir,candidates:laws)["status"]
      end
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub('("eql?",16,1)','("eql?",16,0)')
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_arity.lean",bad)["status"]
      wrong = {"same_number"=>"x != target && target == x"}
      assert_equal "unknown",B.analyze(source:source,dir:dir,candidates:wrong)["status"]
    end
  end

  def test_integer_division_law
    source = <<~SPEC
      RSpec::Matchers.define :small_quotient do
        match { |x| x.div(3) < x.modulo(3) }
      end
      RSpec.describe "division" do
        it "uses floor division" do
          expect(-4).to small_quotient
          expect(6).not_to small_quotient
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:{"small_quotient"=>"x / 3 < x % 3"})
      assert_equal "proved",result["status"],result.inspect
      wrong = B.analyze(source:source,dir:dir,candidates:{"small_quotient"=>"x / 3 > x % 3"})
      assert_equal "unknown",wrong["status"]
    end
  end

  def test_integer_predicate_law
    source = <<~SPEC
      RSpec::Matchers.define :odd_distance do |origin|
        match { |actual| (actual - origin).odd? }
      end
      RSpec.describe "distance" do
        it "checks both directions" do
          expect(-6).to odd_distance(1)
          expect(7).not_to odd_distance(1)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      laws = {"odd_distance"=>"(actual - origin) % 2 == 1"}
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.inspect
      wrong = {"odd_distance"=>"(actual - origin) % 2 == 0"}
      assert_equal "unknown",B.analyze(source:source,dir:dir,candidates:wrong)["status"]
    end
  end

  def test_integer_method_inputs
    source = <<~SPEC
      RSpec::Matchers.define :between_limits do |low, high|
        match { |x| x > low && x < high }
      end
      RSpec.describe "integer arguments" do
        it "evaluates both sides" do
          n = -7
          expect(n.div(3)).to between_limits(n.modulo(-5) - 2, n.odd? ? n.modulo(3) : 0)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      laws = {"between_limits"=>"x > low && x < high"}
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      row = result.fetch("expectations").first
      assert_equal [-4,2,-3],row["arguments"]+[row["actual"]]
      %w[div modulo].each do |op|
        invalid = source.sub("n.div(3)", "n.#{op}(0)")
        assert_equal "unknown",B.analyze(source:invalid,dir:dir,candidates:laws)["status"]
      end
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/def originalBlock .*modulo.*$/) { |line| line.sub('("modulo",16,1)','("div",16,1)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_operand.lean",bad)["status"]
    end
  end

  def test_standard_integer_method_inputs
    source = <<~SPEC
      RSpec.describe "integer operations" do
        it "checks both argument segments and local stores" do
          n = -7
          expect(n.div(3)).to eq(-3)
          expect(-2).to eq(n.modulo(-5))
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
    end
  end

  def test_unary_matcher_inputs
    source = <<~SPEC
      RSpec::Matchers.define :between_limits do |low, high|
        match { |x| x > low && x < high }
      end
      RSpec.describe "integer arguments" do
        it "evaluates both sides" do
          n = 5
          expect((~n).succ).to between_limits((-n).pred, n > 0 ? (+n).next : 0)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      laws = {"between_limits"=>"x > low && x < high"}
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      row = result.fetch("expectations").first
      assert_equal [-6,6,-5],row["arguments"]+[row["actual"]]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/def originalBlock .*pred.*$/) { |line| line.sub('("pred",16,0)','("next",16,0)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_operand.lean",bad)["status"]
    end
  end

  def test_custom_inputs_bind_the_generalization_to_local_writes
    source = <<~SPEC
      RSpec::Matchers.define :above_quotient do |d, limit|
        match do |n|
          d != 0 && n / d > limit
        end
      end
      RSpec.describe "bindings" do
        it "binds ordered inputs" do
          n = 15
          d = n > 0 ? 3 : 1 / 0
          bound = 3
          expect(n).to above_quotient(d, bound + 1)
          n -= d
          expect(n).to eq(12)
          expect(n).not_to above_quotient(d, bound + 1)
        end
      end
      class AboveLimit
        def initialize(limit)
          @limit = limit
        end
        def matches?(x)
          x > @limit
        end
      end
      RSpec.describe "class inputs" do
        it "uses a constructor" do
          limit = 3
          actual = limit * 2
          expect(actual).to AboveLimit.new(limit)
        end
      end
      RSpec.describe "computed" do
        it { expect(3 * 5).to above_quotient(1 + 2, 3 < 4 ? 4 : 1 / 0) }
      end
    SPEC
    laws = {"above_quotient"=>"d != 0 && n / d > limit","AboveLimit"=>"x > limit"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations").select { |row| row["input_namespace"] }
      assert_equal [[3,4,15],[3,4,12],[3,6],[3,4,15]],rows.map { |r| r["arguments"]+[r["actual"]] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      # Both 15 and 16 satisfy the matcher. Only 15 comes from this example.
      changed = proof.sub("[(3), (4), (15)]","[(3), (4), (16)]")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_input.lean",changed)["status"]
      [source.sub("n -= d","n += d"),source.sub("bound = 3","bound = eval('3')"),
       source.sub("d = n > 0","d = n < 0"),source.sub("AboveLimit.new(limit)","AboveLimit.new(actual)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_local_writes_with_control_flow
    source = <<~SPEC
      RSpec.describe "transitions" do
        it "takes only selected branches" do
          n = 6
          limit = n > 3 ? n + 1 : 1 / 0
          flag = limit > n || 1 / 0 > n
          expect(flag).to be(true)
          n = flag ? limit * 2 : 3
          expect(n).to eq(14)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(/^def store1 .*$/) { |line| line.sub(/\.jump \d+/,".jump 9999") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_store_jump.lean",changed)["status"]
      [source.sub("n > 3","n < 3"),source.sub("limit > n","limit < n"),
       source.sub("flag ?","n ?")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_example_locals_follow_bytecode_stores
    source = <<~SPEC
      RSpec.describe "bindings" do
        it "tracks state" do
          x = 4
          y = x * 3
          x += 1
          expect(x < y ? y - x : x / 0).to eq(x + 2)
          y -= x
          expect(y).to eq(7)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [3,4],result["expectations"].map { |r| r.fetch("assignments").size }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(".setlocal_WC_0 4",".setlocal_WC_0 3")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_store.lean",changed)["status"]
      [source.sub("eq(7)","eq(12)"),source.sub("x = 4","unused = 2 / 0; x = 4"),
       source.sub("x = 4","x = x + 1"),source.sub("x = 4","x = eval('4')"),
       source.sub("eq(7)","eq(7); y = 9")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_argument_branches_stop_at_dispatch
    source = <<~SPEC
      RSpec.describe "paths" do
        it "checks both arguments" do
          expect(1 < 2 ? 7 : 1 / 0).to eq(2 > 3 ? 1 / 0 : 7)
          expect(2 < 1 && 5 / 0 > 1).to be_falsey
          expect(2 > 1 || 5 / 0 > 1).to eq(1 == 1 || 3 / 0 < 4)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(/^def expectedCode .*$/) { |line| line.sub(/\.branchunless \d+/,".branchunless 9999") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_target.lean",changed)["status"]
      [source.sub("1 < 2","1 > 2"),source.sub("2 > 3","2 < 3").sub(".to eq",".not_to eq"),
       source.sub("2 < 1","2 > 1")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_standard_unary_values_and_stores
    source = <<~SPEC
      RSpec.describe "integer operations" do
        it "checks both argument segments and local stores" do
          n = 5
          m = n.succ
          expect((~n).succ).to eq(-m.pred)
          expect(m > 0 ? (+m).next : n.pred).to be > n.succ
          expect(-n).not_to eql(n.pred)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/def originalBlock .*pred.*$/) { |line| line.sub('("pred",16,0)','("next",16,0)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_unary.lean",bad)["status"]
      [source.sub("eq(-m.pred)","eq(-m.succ)"),source.sub("n.succ","true.succ")].each do |invalid|
        assert_equal "unknown",B.analyze(source:invalid,dir:dir)["status"]
      end
    end
  end

  def test_closed_value_arguments_and_matcher_polarity
    source = <<~SPEC
      RSpec.describe "values" do
        it "checks expressions" do
          expect(2 + 3 * 4).to eq(14)
          expect(-7 / 2).not_to eql(-3)
          expect(2 < 3).to be(true)
          expect(1 + 1).to be >= 2
          expect(0).to be_truthy
          expect(1 == 2).to be_falsey
        end
      end
    SPEC
    source = source.sub("eq(14)","eq(7 + 7); expect(false).to_not eq(true)")
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal 7,result["expectations"].map { |row| row.fetch("node_id") }.uniq.size
      assert_equal "7 + 7",result["expectations"].first["expected"]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"theorem expectedDecoded"
      changed = proof.sub(/^def expectedCode .*$/) { |line| line.sub("opt_plus","opt_minus") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_value.lean",changed)["status"]
      ["expect(1).to eq(2)","expect(1 / 0).not_to eq(2)","expect(0).to be_falsey",
       "expect(2).not_to eq(2 / 0)"].each do |expr|
        spec = "RSpec.describe('value') { it { #{expr} } }"
        assert_equal "unknown",B.analyze(source:spec,dir:dir)["status"],expr
      end
      ["expect(1).to be(1)","expect(2).not_to be > 1","expect(2).to eq(2,3)",
       "expect(foo).to eq(2)","expect(1).to eq(eval('unsafe'))"].each do |expr|
        spec = "RSpec.describe('unsupported') { it { #{expr} } }"
        assert_equal "unknown",B.analyze(source:spec,dir:dir)["status"],expr
      end
    end
  end

  def test_exception_unary_calls_preserve_handler_state
    source = <<~SPEC
      RSpec.describe "integer exceptions" do
        it "tracks faults and cleanup" do
          x = 1
          expect { (-x).next / x.pred }.to raise_error(ZeroDivisionError)
          expect do
            while x < 3
              x = x.succ
            end
            x % (x.pred - 2)
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(3)
          expect do
            begin
              x / (x.succ - 4)
            ensure
              x = (~x).succ
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(-3)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/namespace Segment_cleanupRaw.*?end Segment_cleanupRaw/m) do |segment|
        segment.sub(/^def originalBlock .*$/) { |line| line.sub('("~",16,0)','("-@",16,0)') }
      end
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_cleanup.lean",bad)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("x.pred }","x.succ }"),dir:dir)["status"]
    end
  end

  def test_exception_unary_rescue_rethrows
    source = <<~SPEC
      RSpec.describe "recovery" do
        it "keeps the rescue write before the next fault" do
          x = -1
          expect do
            x /= x.succ
          rescue ZeroDivisionError
            x = x.next
            1 / -x
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(0)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/namespace Segment_recoveryRaw.*?end Segment_recoveryRaw/m) do |segment|
        segment.sub(/^def originalBlock .*$/) { |line| line.sub('("next",16,0)','("pred",16,0)') }
      end
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_rescue.lean",bad)["status"]
    end
  end

  def test_exception_block_reads_the_current_example_frame
    source = <<~SPEC
      RSpec.describe "captured" do
        it "uses the current denominator" do
          total = -7
          d = total % 3
          expect(d).to eq(2)
          d -= 2
          expect { x = total + 2; x % d }.to raise_error(ZeroDivisionError)
          d += 1
          expect(total / d).to eq(-7)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      block = result.fetch("expectations").fetch(1)
      assert_equal %w[total d],block["captures"]
      assert_equal ["total = -7","d = total % 3","d -= 2"],block["assignments"]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(".getlocal_WC_1 3",".getlocal_WC_1 4")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_parent.lean",changed)["status"]
      writable = source.sub("x = total + 2; x % d","d = 0; total % d")
      assert_equal "proved",B.analyze(source:writable,dir:dir)["status"]
      [source.sub("d -= 2","d -= 1"),writable.sub("d = 0;","d = 1;"),
       source.sub("total = -7","unread = 1 / 0; total = -7")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_closed_expressions_use_the_original_expect_blocks
    source = <<~SPEC
      RSpec.describe "closed expressions" do
        it "checks integer faults" do
          expect { 7 / 0 }.to raise_error(ZeroDivisionError)
          expect { d = 2 - 2; 1 / d }.to raise_error(ZeroDivisionError)
          expect { (1 / 2) == 0 ? 7 / (2 - 2) : 6 }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    source = source.gsub(")\n    expect","); expect")
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations")
      assert_equal 3,rows.map { |r| r.fetch("node_id") }.uniq.size
      assert_equal 1,rows.map { |r| r.fetch("line") }.uniq.size
      assert_equal 1,rows.map { |r| r.fetch("iseq_sha256") }.uniq.size
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      wrong = proof.sub(/^def rawBlock .*$/) { |line| line.sub(".putobject_INT2FIX_0_",".putobject_INT2FIX_1_") }
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong.lean",wrong)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("7 / 0","7 / 1"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source,dir:dir,candidates:{})["status"]
      ["foo() / 0","1 / false","eval('raise')","1 / 0; 2"].each do |bad|
        assert_equal "unknown",B.analyze(source:source.sub("7 / 0",bad),dir:dir)["status"]
      end
    end
  end

  def test_eval_binding_rejects_malformed_call_sequences
    raw = [[:putself],[:putchilledstring,"x += 1"],[:putself],
           [:opt_send_without_block,{mid: :binding,flag: 28,orig_argc: 0}],
           [:opt_send_without_block,{mid: :eval,flag: 20,orig_argc: 2}]]
    sites = []
    RailsFormal::YarvLiteralEval.expand(raw,[:x],sites,[])
    assert_equal [[2,28]],sites.map { |s| [s.arity,s.flag] }
    [raw.dup.insert(3,:label_3),raw.drop(1),raw.take(2)+raw.drop(3),
     raw.take(3)+[[:opt_send_without_block,{mid: :binding,flag: 16,orig_argc: 0}],raw.last],
     raw.take(4)+[[:opt_send_without_block,{mid: :eval,flag: 20,orig_argc: 2.0}]]].each do |bad|
      assert_raises(ArgumentError) { RailsFormal::YarvLiteralEval.expand(bad,[:x],[],[]) }
    end
  end

  def test_saved_binding_private_locals_survive_faults_without_aliasing
    source = <<~SPEC
      RSpec.describe "shared eval frame" do
        it "keeps each binding separate" do
          x = 2
          y = 3
          expect do
            ctx = binding
            other = binding()
            begin
              eval("tmp = x + y; x /= 0", ctx)
            rescue ZeroDivisionError
              eval("tmp = y * 3", other)
              eval("tmp += 1; x += tmp", ctx)
            ensure
              eval("y += tmp", other)
              eval("y += tmp", ctx)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(8)
          expect(y).to eq(18)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      wrong = proof.sub(/def cleanupRaw .*$/) { |line| line.sub(".getlocal_WC_0 3", ".getlocal_WC_0 4") }
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"cross_frame.lean",wrong)["status"]
      [source.sub("eq(18)","eq(15)"),source.sub("x /= 0","x /= 1"),
       source.sub("tmp = x + y; x /= 0","x /= 0; tmp = x + y").sub("y += tmp","y /= 0"),
       source.sub("tmp = x + y; x /= 0","x /= 0; tmp = x + y"),
       source.sub("tmp = x + y; x /= 0","tmp = x / 0")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_saved_binding_requires_matching_entry_and_stable_slot
    bridge = RailsFormal::YarvLiteralEval
    prefix = Prism.parse("frame = binding").value.statements.body
    raw = [[:putself],[:opt_send_without_block,{mid: :binding,flag: 28,orig_argc: 0}],[:setlocal_WC_0,4]]
    names,slots,ops = bridge.captures(prefix,[:frame,:other],raw)
    assert_equal({frame:4},names)
    assert_equal({4=>28},slots)
    assert_empty ops
    [raw.dup.insert(1,:label_3),raw.take(2)+[[:setlocal_WC_0,3]]].each do |changed|
      assert_raises(ArgumentError) { bridge.captures(prefix,[:frame,:other],changed) }
    end
    assert_raises(ArgumentError) { bridge.expand([[:setlocal_WC_0,4]],[:x],[],[],slots) }
    assert_raises(ArgumentError) { bridge.expand([[:getlocal_WC_0,4]],[:x],[],[],slots) }
  end

  def test_eval_script_operands_reuse_gen_text_and_track_lexical_slots
    source = <<~SPEC
      RSpec.describe "stored fragments" do
        it "resolves frozen and deduplicated literals across scopes" do
          x = 2
          y = 3
          lhs = "x".freeze
          first = lhs + " += " + "y"
          expect do
            rhs = -"y"
            second = rhs + (" += " + lhs)
            begin
              x /= 0
            rescue ZeroDivisionError
              eval(first)
              eval(second)
            ensure
              eval(lhs + (" += " + rhs), binding)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(13)
          expect(y).to eq(8)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      [source.sub(".freeze",".reverse"),source.sub("eq(13)","eq(5)"),
       source.sub("first = lhs","lhs = lhs")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_script_store_rejects_same_bytes_from_a_different_local
    bridge = RailsFormal::YarvLiteralEval
    env = {a:"x",b:"x"}
    node = Prism.parse("a",scopes:[env.keys]).value.statements.body.first
    plan = bridge.script_plan(node,env)
    assert_equal [[:getlocal_WC_0,4],[:setlocal_WC_0,3]],
      bridge.script_store(plan,[[:getlocal_WC_0,4]],0,3,env.keys,[],env)
    assert_raises(ArgumentError) { bridge.script_store(plan,[[:getlocal_WC_0,3]],0,3,env.keys,[],env) }
  end

  def test_eval_script_addition_checks_tree_order_and_bytes
    source = <<~SPEC
      RSpec.describe "script addition" do
        it "preserves both associations" do
          x = 2
          y = 3
          first = "x" + " += " + "y"
          expect do
            second = "y" + (" += " + "x")
            begin
              x /= 0
            rescue ZeroDivisionError
              eval(first)
              eval(second)
            ensure
              eval("x" + (" += " + "y"), binding)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(13)
          expect(y).to eq(8)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def cleanupScript0Code .*$/) { |line| line.sub("some [120]","some [121]") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_bytes.lean",altered)["status"]
      [source.sub('"x" +','"x" -'),source.sub(' + "y"',' + y'),source.sub("eq(13)","eq(5)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_eval_script_local_checks_bytes_and_slot_before_expansion
    check_stored_script(stored_script_example)
  end

  def test_eval_script_parent_and_child_are_distinct_even_for_equal_bytes
    source = stored_script_example.sub("    expect do\n      first = \"x += y\"",
                                       "    first = \"x += y\"\n    expect do")
    refute_equal stored_script_example,source
    check_stored_script(source)
  end

  def stored_script_example
    <<~SPEC
      RSpec.describe "stored source" do
        it "selects the intended local even for identical source strings" do
          x = 2
          y = 3
          expect do
            first = "x += y"
            second = "x += y"
            begin
              x /= 0
            rescue ZeroDivisionError
              eval(first)
            ensure
              eval(second, binding)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(8)
        end
      end
    SPEC
  end

  def check_stored_script(source)
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub("cleanupScriptSlots : List Nat := [3]","cleanupScriptSlots : List Nat := [4]")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"script_swap.lean",altered)["status"]
      [source.sub("x += y","x -= y"),source.sub("second =","first ="),
       source.sub("eval(first)",'eval("second = 1")'),source.sub("eq(8)","eq(5)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_saved_binding_interleaved_stores_keep_execution_order
    source = <<~SPEC
      RSpec.describe "mixed stores" do
        it "captures live locals between arithmetic stores" do
          x = 2
          y = 3
          expect do
            tmp = 10
            ctx = binding
            tmp += 2
            copy = ctx
            x += 2
            last = copy
            begin
              x /= 0
            ensure
              eval("tmp += y; x += tmp", last)
              y += tmp
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(19)
          expect(y).to eq(18)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      fault = source.sub("tmp += 2","tmp /= 0").sub("eq(19)","eq(2)").sub("eq(18)","eq(3)")
      [source,fault].each do |example|
        result = B.analyze(source:example,dir:dir)
        assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      end
      [source.sub("eq(19)","eq(17)"),source.sub("last = copy","last = 1"),
       source.sub("tmp += 2","ctx = 2"),fault.sub("eq(2)","eq(4)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_saved_binding_alias_chain_shares_private_state
    source = <<~SPEC
      RSpec.describe "alias identity" do
        it "shares private writes in both directions" do
          x = 2
          y = 3
          expect do
            ctx = binding
            copy = ctx
            last = copy
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("tmp = x + y", last)
              eval("tmp += 1", ctx)
            ensure
              eval("x += tmp", copy)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(8)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def bindingCopies .*$/) { |line| line.sub("(4,5)","(4,3)") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_alias.lean",altered)["status"]
      [source.sub("copy = ctx","copy = binding"),source.sub("last = copy","copy = ctx"),
       source.sub("eq(8)","eq(7)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_saved_binding_tracks_live_parent_and_rejects_reassignment
    check_saved_binding(saved_binding_example)
  end

  def test_eval_current_frame_updates_block_locals_beside_private_slots
    source = <<~SPEC
      RSpec.describe "current frame" do
        it "shares the lexical local even with a binding captured before assignment" do
          x = 2
          y = 3
          expect do
            ctx = binding
            tmp = 10
            begin
              x /= 0
            ensure
              eval("delta = y; tmp += delta; x += tmp", ctx)
              y += tmp
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(15)
          expect(y).to eq(16)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def cleanupRaw .*$/) { |line| line.sub(".setlocal_WC_0 4",".setlocal_WC_0 3") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_lexical_slot.lean",altered)["status"]
      [source.sub("eq(16)","eq(13)"),source.sub("tmp += delta","ctx = delta")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_outer_binding_private_name_is_independent_of_block_local
    source = <<~SPEC
      RSpec.describe "binding shadowing" do
        it "reads the saved value and leaves the block local intact" do
          x = 2
          y = 3
          ctx = binding
          expect do
            begin
              x /= 0
            ensure
              eval("tmp = y", ctx)
            end
          end.to raise_error(ZeroDivisionError)
          expect do
            tmp = 100
            begin
              x /= 0
            ensure
              eval("tmp += 1; x += tmp", ctx)
              y += tmp
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(6)
          expect(y).to eq(103)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      [source.sub("tmp = y","other = y"),
       source.sub("eq(6)","eq(103)"),source.sub("eq(103)","eq(7)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_cross_scope_binding_alias_uses_the_original_lexical_frame
    source = <<~SPEC
      RSpec.describe "cross-scope binding" do
        it "retains private stores across local alias chains" do
          x = 2
          y = 3
          ctx = binding
          copy = ctx
          expect do
            local = copy
            tmp = 100
            begin
              x /= 0
            ensure
              eval("tmp = x + y", local)
            end
          end.to raise_error(ZeroDivisionError)
          expect do
            ref = ctx
            indirect = ref
            tmp = 200
            begin
              x /= 0
            ensure
              eval("x += tmp", indirect)
              y += tmp
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(7)
          expect(y).to eq(203)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def bindingCopies .*$/) { |line| line.sub("(4,5)","(4,3)") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"cross_scope.lean",altered)["status"]
      [source.sub("copy = ctx","copy = binding"),source.sub("eq(7)","eq(202)"),
       source.sub("tmp = x + y","tmp += y")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_outer_binding_aliases_survive_replay_without_merging_distinct_bindings
    source = <<~SPEC
      RSpec.describe "example aliases" do
        it "preserves identity across blocks" do
          x = 2
          y = 3
          ctx = binding
          other = binding
          copy = ctx
          last = copy
          expect do
            begin
              x /= 0
            ensure
              eval("tmp = x + y", last)
              eval("tmp = y", other)
            end
          end.to raise_error(ZeroDivisionError)
          expect do
            begin
              x /= 0
            ensure
              eval("tmp += 1", ctx)
              eval("x += tmp", copy)
              eval("y += tmp", other)
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(8)
          expect(y).to eq(6)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def bindingCopies .*$/) { |line| line.sub("(4,6)","(4,5)") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_owner.lean",altered)["status"]
      [source.sub("copy = ctx","copy = other"),source.sub("last = copy","copy = other"),
       source.sub("eq(8)","eq(6)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_outer_binding_carries_private_writes_across_exception_blocks
    source = <<~SPEC
      RSpec.describe "binding lifetime" do
        it "keeps completed stores when the next store faults" do
          x = 2
          y = 3
          ctx = binding
          other = binding
          expect do
            local = binding()
            begin
              x /= 0
            ensure
              eval("tmp = x + y; tmp /= 0", ctx)
            end
          end.to raise_error(ZeroDivisionError)
          expect do
            begin
              x /= 0
            ensure
              eval("x += tmp", ctx)
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(7)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def restored0 .*$/) { |line| line.sub("Expression0.env 5","Expression0.env 4") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_restore.lean",altered)["status"]
      [source.sub('x += tmp", ctx','x += tmp", other'),
       source.sub("tmp = x + y; tmp /= 0","x /= 0; tmp = y"),
       source.sub("eq(7)","eq(2)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_outer_binding_and_block_binding_have_distinct_slots
    source = saved_binding_example.sub("      ctx = binding\n","")
                                  .sub("    expect do","    ctx = binding\n    expect do")
    check_saved_binding(source)
  end

  def saved_binding_example
    source = <<~SPEC
      RSpec.describe "saved binding" do
        it "uses the captured frame after writes" do
          x = 2
          y = 3
          expect do
            ctx = binding
            other = binding()
            x += 2
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("tmp = y * 2; x += tmp", ctx)
            ensure
              eval("y += x", other)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(10)
          expect(y).to eq(13)
        end
      end
    SPEC
  end

  def check_saved_binding(source)
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def cleanupSlots .*$/) { |line| line.sub("some 3","some 4") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_binding_slot.lean",altered)["status"]
      [source.sub("ctx = binding","ctx = TOPLEVEL_BINDING"),source.sub("x += 2","ctx = 1"),
       source.sub("ctx = binding","ctx = 1"),source.sub("eq(10)","eq(8)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_eval_current_binding_matches_the_source_call_and_both_cleanup_paths
    source = <<~SPEC
      RSpec.describe "eval current binding" do
        it "updates the current outer locals" do
          x = 2
          y = 3
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("x += y", binding())
            else
              eval("x += y * 2")
            ensure
              eval("y += x", binding)
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(5)
          expect(y).to eq(8)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def cleanupCalls .*$/) { |line| line.sub("(2,some 28)","(1,none)") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_binding.lean",altered)["status"]
      normal = source.sub("x /= 0","x /= 1").sub("eq(8)","eq(11)").sub("eq(5)","eq(8)")
      assert_equal "proved",B.analyze(source:normal,dir:dir)["status"]
      ["TOPLEVEL_BINDING","other","self.binding","binding(1)","binding, 'file'"].each do |arg|
        assert_equal "unknown",B.analyze(source:source.sub("binding()",arg),dir:dir)["status"]
      end
    end
  end

  def test_ensure_eval_matches_both_copies_and_stops_on_failure
    source = <<~SPEC
      RSpec.describe "eval cleanup" do
        it "preserves only completed writes" do
          x = 2
          y = 3
          expect do
            begin
              x /= 0
            ensure
              eval("tmp = y * 2; x += tmp")
              y += x
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(8)
          expect(y).to eq(11)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub("def cleanupBytes : List (List Nat) := [[116,", "def cleanupBytes : List (List Nat) := [[117,")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_cleanup_literal.lean",altered)["status"]
      inline = proof.sub("def evalBytes : List (List Nat) := [[116,", "def evalBytes : List (List Nat) := [[117,")
      refute_equal proof,inline
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_inline_literal.lean",inline)["status"]
      failed = source.sub("x += tmp","x += tmp; tmp / (y - 3)").sub("eq(11)","eq(3)")
      assert_equal "proved",B.analyze(source:failed,dir:dir)["status"]
      assert_equal "proved",B.analyze(source:failed.sub("x /= 0","x /= 1"),dir:dir)["status"]
      assert_equal "proved",B.analyze(source:failed.sub("x /= 0",'raise "pending"'),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:failed.sub("eq(3)","eq(11)"),dir:dir)["status"]
    end
  end

  def test_eval_prefixes_run_in_order_and_stop_on_fault
    source = <<~SPEC
      RSpec.describe "eval prefixes" do
        it "runs the selected sequence" do
          x = 1
          y = 2
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("tmp = y * 2; x += tmp")
              eval("tmp = x + y; y += tmp")
              x += y
            else
              eval("x += y; x / (y - y)")
              y += 100
            ensure
              y += 2
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(14)
          expect(y).to eq(11)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      fault = source.sub("x /= 0","x /= 1").sub("eq(14)","eq(3)").sub("eq(11)","eq(4)")
      stored = source.sub('eval("tmp = y', 'y = eval("tmp = y').sub("eq(14)","eq(20)").sub("eq(11)","eq(17)")
      assert_equal "proved",B.analyze(source:stored,dir:dir)["status"]
      assert_equal "proved",B.analyze(source:fault,dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:fault.sub("eq(4)","eq(104)"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("tmp = x + y; ",""),dir:dir)["status"]
    end
  end

  def test_eval_final_expression_returns_or_faults_before_outer_store
    source = <<~SPEC
      RSpec.describe "eval result" do
        it "assigns returned values only on success" do
          x = 3
          y = 4
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              y = eval("tmp = y * 2; x += tmp; x + tmp")
            else
              y = eval("tmp = x - y; x += tmp; tmp / (y - y)")
            ensure
              x += 2
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(13)
          expect(y).to eq(19)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      fault = source.sub("x /= 0","x /= 1").sub("eq(13)","eq(4)").sub("eq(19)","eq(4)")
      assert_equal "proved",B.analyze(source:fault,dir:dir)["status"]
      discarded = source.gsub("y = eval","eval").sub("eq(19)","eq(4)")
      assert_equal "proved",B.analyze(source:discarded,dir:dir)["status"]
      stored = source.sub("x += tmp; x + tmp","x += tmp").sub("eq(19)","eq(11)")
      assert_equal "proved",B.analyze(source:stored,dir:dir)["status"]
      failed = fault.sub("tmp / (y - y)","tmp /= (y - y)")
      assert_equal "proved",B.analyze(source:failed,dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:stored.sub("eq(11)","eq(13)"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(19)","eq(4)"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("x + tmp","tmp.abs"),dir:dir)["status"]
    end
  end

  def test_eval_temporaries_are_private_and_definitely_assigned
    source = <<~SPEC
      RSpec.describe "eval private frame" do
        it "keeps caller writes across faults" do
          x = 3
          y = 4
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("tmp = y * 2; delta = tmp + 1; x += delta")
            else
              eval("tmp = x - y; x += tmp; tmp /= 0")
            ensure
              y += 2
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(12)
          expect(y).to eq(6)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal %w[x y],result["expectations"].first.fetch("parent_writes").sort
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/def recoveryRaw .*$/) { |line| line.sub(".setlocal_WC_0", ".setlocal_WC_1") }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"escaped_slot.lean",altered)["status"]
      local = source.sub("      begin","      saved = 5\n      begin").sub("y += 2","y += saved").sub("eq(6)","eq(9)")
      assert_equal "proved",B.analyze(source:local,dir:dir)["status"]
      fault = source.sub("x /= 0","x /= 1").sub("eq(12)","eq(2)")
      assert_equal "proved",B.analyze(source:fault,dir:dir)["status"]
      [source.sub("tmp = x - y","tmp += x - y"),source.sub("tmp = x - y","tmp = delta"),
       source.sub("tmp = y * 2","tmp = tmp + 2"),source.sub("eq(12)","eq(9)")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_eval_reads_captured_variables_and_sequential_writes
    source = <<~SPEC
      RSpec.describe "eval reads" do
        it "shares locals across assignments" do
          x = 3
          y = 4
          z = 2
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("x += y * z; y *= x")
            else
              eval("y = (x - y) * z; x += y")
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(11)
          expect(y).to eq(44)
          expect(z).to eq(2)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      normal = source.sub("x /= 0","x /= 1").sub("eq(11)","eq(1)").sub("eq(44)","eq(-2)")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      wrong = proof.sub(/def recoveryRaw .*$/) { |line| line.sub(".getlocal_WC_1 3", ".getlocal_WC_1 4") }
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_slot.lean",wrong)["status"]
      assert_equal "proved",B.analyze(source:normal,dir:dir)["status"]
      fault = source.sub("y *= x","y /= (x - 11)").sub("eq(44)","eq(4)")
      assert_equal "proved",B.analyze(source:fault,dir:dir)["status"]
      [source.sub("eq(44)","eq(12)"),source.sub("x - y","x - missing"),
       source.sub("x - y","x - y.abs"),source.sub("x - y","x - y()")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_literal_eval_matches_compiled_writes_in_both_arms
    source = <<~SPEC
      RSpec.describe "eval arms" do
        it "uses the caller frame" do
          x = 4
          y = 2
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              eval("x *= 3; y += 4")
            else
              eval("x += 8")
            ensure
              x += 2
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(14)
          expect(y).to eq(6)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("def evalBytes : List (List Nat) := [[120,", "def evalBytes : List (List Nat) := [[121,")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_eval.lean",changed)["status"]
      normal = source.sub("x /= 0","x /= 1").sub("eq(6)","eq(2)")
      assert_equal "proved",B.analyze(source:normal,dir:dir)["status"]
      fault = source.sub("y += 4","y /= 0").sub("eq(6)","eq(2)")
      assert_equal "proved",B.analyze(source:fault,dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:fault.sub("eq(14)","eq(6)"),dir:dir)["status"]
      [source.sub("y += 4","y += 5"),source.sub("x += 8","puts 42"),
       source.sub("x += 8","z += 1"),source.sub("x += 8","x += 8; exit")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_literal_raise_requires_an_unbroken_call_sequence
    raw = [[:putself],[:putchilledstring,"oops"],[:opt_send_without_block,{mid: :raise,flag: 20,orig_argc: 1}]]
    bridge = RailsFormal::YarvSourceBridge
    assert_equal [".raiseLiteral [111, 111, 112, 115]"],bridge.check_block_segment(raw,branches:true)
    [raw.dup.insert(1,:label_3),raw.drop(1),raw.take(2) + [[:opt_send_without_block,{mid: :raise,flag: 16,orig_argc: 1}]]].each do |bad|
      error = assert_raises(KeyError) { bridge.check_block_segment(bad,branches:true) }
      assert_equal bad.first.first,error.key
    end
  end

  def test_literal_raise_in_unselected_rescue_and_else
    source = <<~SPEC
      RSpec.describe "literal exceptions" do
        it "skips only the unselected arm" do
          x = 1
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              x += 1
            else
              raise "wrong path"
            ensure
              x *= 2
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(4)
          expect do
            begin
              x /= 1
            rescue ZeroDivisionError
              raise "caught"
            else
              x += 1
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(5)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(".raiseLiteral [119,", ".raiseLiteral [120,")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed_literal.lean",altered)["status"]
      [source.sub("x /= 0","x /= 1"),source.sub("x /= 1","x /= 0"),
       source.sub("raise ","warn "),source.sub("raise ","self.raise ")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_rescue_else_only_runs_after_success_and_its_fault_escapes
    source = <<~SPEC
      RSpec.describe "rescue else" do
        it "distinguishes the protected range from the continuation" do
          x = 1
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              x += 1
            else
              x += 7
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(2)
          expect do
            begin
              x /= 1
            rescue ZeroDivisionError
              x += 1
            else
              x += 2
              x /= 0
            ensure
              x *= 3
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(12)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("some recoveryEntry.resume","some recoveryEntry.stop")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_resume.lean",changed)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(12)","eq(15)"),dir:dir)["status"]
      normal = source.sub("x /= 0","x /= 1").sub("eq(2)","eq(8)").sub("eq(12)","eq(30)")
      assert_equal "proved",B.analyze(source:normal,dir:dir)["status"]
    end
  end

  def test_empty_rescue_returns_nil_and_preserves_writes
    source = <<~SPEC
      RSpec.describe "empty rescue" do
        it "resumes after a caught fault and after normal completion" do
          x = 1
          expect do
            begin
              x += 4
              x /= 0
            rescue ZeroDivisionError
            end
            x += 2
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(7)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      [source,source.sub("x /= 0","x /= 1")].each do |spec|
        result = B.analyze(source:spec,dir:dir)
        assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      end
      assert_equal "unknown",B.analyze(source:source.sub("eq(7)","eq(5)"),dir:dir)["status"]
    end
  end

  def test_rescue_without_ensure_resumes_or_propagates_once
    source = <<~SPEC
      RSpec.describe "bare rescue paths" do
        it "keeps writes across both exits" do
          x = 1
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              x += 2
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(3)
          expect do
            x /= 0
          rescue ZeroDivisionError
            x *= 4
            1 / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(12)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal ["ZeroDivisionError"] * 2,result["expectations"].filter_map { |r| r["rescue_handler"] }
      refute result["expectations"].any? { |r| r["ensure_handler"] }
      assert_equal "unknown",B.analyze(source:source.sub("eq(12)","eq(3)"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("x / 0","x / 1"),dir:dir)["status"]
    end
  end

  def test_rescue_rejoins_before_ensure_and_second_fault_escapes
    source = <<~SPEC
      RSpec.describe "rescue paths" do
        it "runs the handler once and always cleans up" do
          x = 1
          expect do
            begin
              x /= 0
            rescue ZeroDivisionError
              x += 2
            ensure
              x *= 3
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(9)
          expect do
            begin
              x += 1
              1 / 0
            rescue ZeroDivisionError
              x += 2
              1 / 0
            ensure
              x += 3
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(15)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal ["ZeroDivisionError"] * 2,result["expectations"].filter_map { |r| r["rescue_handler"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("def recoveryRaw : List ProcInsn := [","def recoveryRaw : List ProcInsn := [.pop, ")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_recovery.lean",changed)["status"]
      shifted = proof.sub("some recoveryEntry.stop","some (recoveryEntry.stop + 1)")
      refute_equal proof,shifted
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_resume.lean",shifted)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("rescue ZeroDivisionError","rescue ArgumentError"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(15)","eq(12)"),dir:dir)["status"]
    end
  end

  def test_implicit_ensure_rejects_missing_expected_exception_after_rescue
    source = <<~SPEC
      RSpec.describe "implicit ensure" do
        it "executes cleanup on the terminal expression" do
          parent = 0
          expect do
            1 / 0
          ensure
            parent += 1
          end.to raise_error(ZeroDivisionError)
          expect(parent).to eq(1)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rescued = source.sub("    ensure\n","    rescue ZeroDivisionError\n      parent += 5\n    ensure\n")
      refute_equal source,rescued
      assert_equal "unknown",B.analyze(source:rescued,dir:dir)["status"]
    end
  end

  def test_plain_ensure_checks_prefix_range_and_saved_stack_value
    source = <<~SPEC
      RSpec.describe "plain ensure" do
        it "retains the cleanup writes across exceptions" do
          a = 1
          b = 2
          c = 3
          expect do
            a = 10
            b = 20
            begin
              a += 1 / 0
              c = 30
            ensure
              a = 40
              b = 50
            end
            c = 60
            70
          end.to raise_error(ZeroDivisionError)
          expect(a).to eq(40)
          expect(b).to eq(50)
          expect(c).to eq(3)
          expect do
            begin
              a /= 0
            ensure
              a += c
            end
          end.to raise_error(ZeroDivisionError)
          expect(a).to eq(43)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub("ending.depth = 1","ending.depth = 0")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_depth.lean",altered)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(43)","eq(40)"),dir:dir)["status"]
    end
  end

  def test_ensure_runs_exactly_once_and_rethrows_with_updated_parent_slots
    source = <<~SPEC
      RSpec.describe "ensure paths" do
        it "uses the exception handler only inside the protected range" do
          i = 0
          total = 0
          cleaned = 0
          expect do
            begin
              i += 1
              total += 1 / (2 - i)
            ensure
              cleaned += 1
            end while i < 3
          end.to raise_error(ZeroDivisionError)
          expect(i).to eq(2)
          expect(total).to eq(1)
          expect(cleaned).to eq(2)
          expect do
            begin
              total += 3
            ensure
              cleaned += 1
              total /= 0
              cleaned += 100
            end until total > 3
          end.to raise_error(ZeroDivisionError)
          expect(total).to eq(4)
          expect(cleaned).to eq(3)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal 2,result["expectations"].count { |row| row["ensure_handler"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      wrong = proof.sub("def cleanupRaw : List ProcInsn := [","def cleanupRaw : List ProcInsn := [.pop, ")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_cleanup.lean",wrong)["status"]
      shifted = proof.sub("some entry.stop","some (entry.stop + 1)")
      refute_equal proof,shifted
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_range.lean",shifted)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(3)","eq(4)"),dir:dir)["status"]
    end
  end

  def test_post_test_loop_runs_before_guard_and_preserves_fault_state
    source = <<~SPEC
      RSpec.describe "post-test loops" do
        it "checks the guard after the first body" do
          x = 0
          total = 0
          expect do
            begin
              x += 1
              next if x == 1
              total += x
              break if x == 2
            end until x >= 3
            total / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(2)
          expect(total).to eq(2)
          expect do
            begin
              total += 1
            end while (1 / 0) == 0
          end.to raise_error(ZeroDivisionError)
          expect(total).to eq(3)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("(.loop true false","(.loop false false")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_entry.lean",changed)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(3)","eq(2)"),dir:dir)["status"]
      with_ensure = source.sub("total += 1","total += 1\n      ensure\n        total += 1")
      assert_equal "unknown",B.analyze(source:with_ensure,dir:dir)["status"]
    end
  end

  def test_redo_restarts_the_innermost_body_without_testing_the_guard
    source = <<~SPEC
      RSpec.describe "nested redo" do
        it "restarts only the inner loop" do
          total = 0
          outer = 0
          expect do
            while outer < 2
              inner = 0
              while inner < 1
                inner += 1
                redo if inner == 1
                total += inner
              end
              outer += 1
            end
            total / 0
          end.to raise_error(ZeroDivisionError)
          expect(total).to eq(4)
          expect(outer).to eq(2)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("(.restart .done)","(.control false none .done)")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_redo.lean",changed)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("redo if","next if"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("redo if inner == 1","redo"),dir:dir)["status"]
    end
  end

  def test_loop_resume_keeps_the_source_step_boundary
    # Each pass takes a guard, a store and the end of the body.
    # The last guard and the division consume the remaining two steps.
    source = <<~SPEC
      RSpec.describe "loop budget" do
        it "reaches the fault on the last available step" do
          x = 0
          expect do
            while x < 42
              x += 1
            end
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(42)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      assert_equal "proved",B.analyze(source:source,dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.gsub("42","43"),dir:dir)["status"]
    end
  end

  def test_loop_controls_unwind_only_the_active_inner_loop
    source = <<~SPEC
      RSpec.describe "loop controls" do
        it "resumes the correct loop and evaluates the jump argument first" do
          outer = 0
          total = 0
          expect do
            while outer < 3
              inner = 0
              while inner < 4
                inner += 1
                next if inner == 2
                break if inner == 4
                total += outer + inner
              end
              outer += 1
            end
            total / 0
          end.to raise_error(ZeroDivisionError)
          expect(total).to eq(18)
          expect(outer).to eq(3)
          expect do
            until outer == 6
              outer += 1
              next total / (outer - 5) if outer == 5
              total += 1
            end
          end.to raise_error(ZeroDivisionError)
          expect(outer).to eq(5)
          expect(total).to eq(19)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("(.control false none","(.control true none")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_control.lean",changed)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(19)","eq(20)"),dir:dir)["status"]
    end
  end

  def test_loop_branches_use_current_state_and_stop_on_failed_store
    source = <<~SPEC
      RSpec.describe "branching loop" do
        it "takes both paths and keeps only completed writes" do
          i = 0
          total = 0
          expect do
            while i < 4
              if i % 2 == 0
                total += i
              else
                total -= i
              end
              i += 1
            end
            total / 0
          end.to raise_error(ZeroDivisionError)
          expect(total).to eq(-2)
          expect do
            until i == 7
              i += 1
              total += i unless i == 6
              total /= 0 if i == 7
              total += 10
            end
          end.to raise_error(ZeroDivisionError)
          expect(i).to eq(7)
          expect(total).to eq(30)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"LoopPlan.raised_more 128"
      wrong = proof.sub("(.branch (.atom (.atom (.eq","(.branch (.atom (.atom (.neq")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_loop_guard.lean",wrong)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(30)","eq(40)"),dir:dir)["status"]
    end
  end

  def test_loop_outcomes_match_back_edges_and_the_exception_frame
    source = <<~SPEC
      RSpec.describe "loop state" do
        it "distinguishes normal exit and failure inside a loop" do
          x = 0
          y = 7
          expect do
            until x >= 3
              x += 1
            end
            x % 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(3)
          expect do
            while x > 1
              x -= 1
              y = y / (x - 1)
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(1)
          expect(y).to eq(7)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [128,128],result["expectations"].filter_map { |r| r["source_step_limit"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(/\.branchunless \d+, \.jump (\d+), \.mark/) { ".branchunless #{$1}, .jump #{$1}, .mark" }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_back_edge.lean",changed)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("x += 1","x += 0"),dir:dir)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("eq(7)","eq(0)"),dir:dir)["status"]
      exhausted = proof.sub("LoopPlan.run 128","LoopPlan.run 1")
      refute_equal proof,exhausted
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"exhausted.lean",exhausted)["status"]
    end
  end

  def test_shared_path_requires_initialization_on_both_arms
    source = <<~SPEC
      RSpec.describe "merged local" do
        it "reads the value after the join" do
          x = 3
          expect do
            if x > 0
              temp = x + 1
            else
              temp = x - 1
            end
            x += temp if temp > 0
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(7)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      assert_equal "proved",B.analyze(source:source,dir:dir)["status"]
      missing = source.sub("temp = x - 1","x -= 1")
      assert_equal "unknown",B.analyze(source:missing,dir:dir)["status"]
    end
  end

  def test_sequential_guards_share_their_continuation_proofs
    count = 12
    assignments = count.times.map { |i| "x = #{i+1} if x == #{i}" }
    source = <<~SPEC
      RSpec.describe "shared path proofs" do
        it "reuses each suffix" do
          x = 0
          expect do
            #{assignments.join("\n      ")}
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(#{count})
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      paths = proof.split("theorem emittedMatches").last.split("theorem rawBranchOutcome").first
      assert_equal count,paths.scan("OutcomesAt.choose").size
      assert_equal count,paths.scan(/theorem join\d+Path/).size
      assert_equal 1,paths.scan("OutcomesAt.leaf").size
      bad = proof.sub("OutcomesAt.weaken join0Path","OutcomesAt.weaken join1Path")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"stale_suffix.lean",bad)["status"]
    end
  end

  def test_joined_statement_paths_preserve_the_shared_continuation
    source = <<~SPEC
      RSpec.describe "shared continuation" do
        it "takes and skips stores" do
          x = 7
          flag = 0
          expect do
            x = 99 if flag == 1
            x += 3 if x > 0
            x / 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(10)
          expect do
            if x % 2 == 0
              x -= 1
              x *= 2
            else
              x += 1
            end
            x += 2
            x % 0
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(20)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"prefixPlan.thenPlan terminalPlan"
      assert_includes proof,"(OutcomesAt.forward (target :="
      changed = proof.sub(/(\.setlocal_WC_1 \d+, \.jump )\d+/) { "#{$1}0" }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_join.lean",changed)["status"]
      assert_equal "unknown",B.analyze(source:source.sub("flag = 0","flag = 1"),dir:dir)["status"]
    end
  end

  def test_parent_writes_follow_only_the_selected_arithmetic_branch
    source = <<~SPEC
      RSpec.describe "integer mutation before zero division" do
        it "keeps the incremented value when division raises" do
          x = 3
          expect do
            if x > 0
              x += 2
              x / 0
            else
              x -= 2
              x % 0
            end
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(5)
        end
      end
      RSpec.describe "integer parent variable writes in an else branch" do
        it "keeps the successful write when a later assignment divides by zero" do
          parent = 0
          condition = 0

          expect do
            if condition > 0
              parent = 20 / 2
            else
              parent = 9 / 2
              parent = 1 / 0
            end
          end.to raise_error(ZeroDivisionError)

          expect(parent).to eq(4)
        end
      end
      RSpec.describe "nested if/else tail expressions" do
        it "records the taken branch before division by zero" do
          parent = 0

          expect {
            if parent == 0
              parent = 1
              if parent > 1
                parent = 2
                1 / 0
              else
                parent = 3
                1 / 0
              end
            else
              parent = 4
              1 / 0
            end
          }.to raise_error(ZeroDivisionError)

          expect(parent).to eq(3)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [%w[x],%w[parent],%w[parent]],result.fetch("expectations").filter_map { |r| r["parent_writes"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"OutcomesAt.choose"
      trace = <<~LEAN
        open Rails.CrubyYarvSemantics
        example : Expression0.sourcePlan.committed Expression0.closedEnv = [0] := by rfl
        example : Expression2.sourcePlan.committed Expression2.closedEnv = [0] := by rfl
        example : Expression4.sourcePlan.committed Expression4.closedEnv = [0, 0] := by rfl
      LEAN
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"committed.lean",proof+"\n"+trace)["status"]
      wrong = source.sub("if parent > 1","if parent > 0")
      refute_equal source,wrong
      assert_equal "unknown",B.analyze(source:wrong,dir:dir)["status"]
    end
  end

  def test_final_store_is_skipped_when_the_rhs_raises
    source = <<~SPEC
      RSpec.describe "last assignment" do
        it "does not commit a faulting compound assignment" do
          x = 15
          expect { x += 2; x /= 0 }.to raise_error(ZeroDivisionError)
          expect(x).to eq(17)
          expect { x = 1 % 0 }.to raise_error(ZeroDivisionError)
          expect(x).to eq(17)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"OutcomesAt.storeReturn"
      assert_equal "unknown",B.analyze(source:source.sub("x /= 0","x /= 2"),dir:dir)["status"]
    end
  end

  def test_arithmetic_fault_preserves_only_completed_parent_writes
    source = <<~SPEC
      RSpec::Matchers.define(:above) { |limit| match { |n| n > limit } }
      RSpec.describe "escaping arithmetic writes" do
        it "keeps the prefix and discards block locals" do
          x = 10
          d = 4
          expect do
            t = x % d
            x += t
            d -= 4
            x / d
          end.to raise_error(ZeroDivisionError)
          expect(x).to eq(12)
          expect(d).to eq(0)
          expect do
            x += 1
            x = x / d
            x += 100
            x
          end.to raise_error(ZeroDivisionError)
          expect(x).to above(12)
          expect(x).to eq(13)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:{"above"=>"n > limit"})
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations")
      assert_equal [%w[x d],%w[x]],rows.filter_map { |r| r["parent_writes"] }
      assert_equal 13,rows.fetch(4).fetch("actual")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("def env := sourcePlan.finalEnv closedEnv","def env := closedEnv")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"stale_fault.lean",changed)["status"]
      bad = proof.sub(".setlocal_WC_1 4",".setlocal_WC_1 3")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_fault_store.lean",bad)["status"]
      [source.sub("eq(13)","eq(113)"),source.sub("d -= 4","d -= 3")].each do |wrong|
        assert_equal "unknown",B.analyze(source:wrong,dir:dir)["status"]
      end
    end
  end

  def test_parent_writes_survive_two_matcher_exceptions
    source = <<~SPEC
      RSpec::Matchers.define :ratio_above do |divisor, limit|
        match { |x| x / divisor > limit }
      end
      RSpec.describe "surviving writes" do
        it "keeps writes made before an exception" do
          n = 15
          d = 3
          expect do
            tmp = n % d
            d = tmp
            n += 1
            ratio_above(d, 1).matches?(n)
          end.to raise_error(ZeroDivisionError)
          expect(d).to eq(0)
          expect(n).to eq(16)
          d += 2
          expect(n).to ratio_above(d, 7)
          expect do
            tmp = d + 3
            n += tmp
            d -= 2
            expect(n).to ratio_above(d, tmp)
          end.to raise_error(ZeroDivisionError)
          expect(n).to eq(21)
          expect(d).to eq(0)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:{"ratio_above"=>"x / divisor > limit"})
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations")
      assert_equal [%w[d n],%w[n d]],rows.filter_map { |r| r["parent_writes"] }
      assert_equal [[0,1,16],[2,7,16],[0,5,21]],rows.filter_map { |r| r["arguments"] && r["arguments"]+[r["actual"]] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(/^def store3 .*$/) { |s| s.sub(".setlocal_WC_1 3",".setlocal_WC_1 4") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_parent_write.lean",changed)["status"]
      stale = proof.sub("projectParent 2 Bound0.env","projectParent 2 Bound0.state2")
      refute_equal proof,stale
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"stale_parent.lean",stale)["status"]
      [source.sub("eq(16)","eq(15)"),source.sub("eq(21)","eq(16)"),
       source.sub("n += tmp","n += 1 / 0; n += tmp")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_exception_matcher_locals_are_private_to_each_block
    source = <<~SPEC
      RSpec::Matchers.define :ratio_above do |divisor, limit|
        match { |x| x / divisor > limit }
      end
      RSpec.describe "inner locals" do
        it "recreates each frame" do
          n = 15
          d = 3
          expect do
            delta = n % d
            test = n + 2
            ratio_above(delta, d).matches?(test)
          end.to raise_error(ZeroDivisionError)
          expect do
            delta = d
            delta -= 3
            expect(n - d).to ratio_above(delta, n)
          end.to raise_error(ZeroDivisionError)
          expect(d).to eq(3)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:{"ratio_above"=>"x / divisor > limit"})
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations")
      assert_equal [[0,3,17],[0,15,12]],rows.take(2).map { |r| r["arguments"]+[r["actual"]] }
      assert_equal ["delta = d","delta -= 3"],rows[1]["block_assignments"]
      assert_equal ["n = 15","d = 3"],rows[2]["assignments"]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(/^def store2 .*$/) { |line| line.sub(".setlocal_WC_0 4",".setlocal_WC_0 3") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_inner.lean",changed)["status"]
      [source.sub("delta -= 3","delta -= 2"),source.sub("delta = d","d = 0; delta = d"),
       source.sub("delta = n % d","unused = 1 / 0; delta = n % d")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_exception_matcher_inputs_use_the_current_parent_frame
    source = <<~SPEC
      RSpec::Matchers.define :above_ratio do |d, limit|
        match { |x| x / d > limit }
        match_when_negated { |x| x / d <= limit }
      end
      RSpec.describe "captured inputs" do
        it "uses values at each call" do
          x = 15
          d = 3
          expect(x).to above_ratio(d, 4)
          d -= 3
          expect { above_ratio(d, 3).matches?(x) }.to raise_error(ZeroDivisionError)
          x += 1
          expect { expect(x).not_to above_ratio(d, x - 12) }.to raise_error(ZeroDivisionError)
          d += 4
          expect(x).not_to above_ratio(d, 4)
        end
      end
      class AboveRatio
        def initialize(n, d)
          @threshold = n / d
        end
        def matches?(x)
          x > @threshold
        end
      end
      RSpec.describe "constructor order" do
        it "fails before matching" do
          d = 0
          n = 4
          expect { AboveRatio.new(n, d) }.to raise_error(ZeroDivisionError)
          expect { AboveRatio.new(n, d).matches?(n / d) }.to raise_error(ZeroDivisionError)
          expect { expect(n).to AboveRatio.new(n - 3, d) }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    laws = {"above_ratio"=>"x / d > limit","above_ratio#match_when_negated"=>"x / d <= limit",
            "AboveRatio"=>"x > (n / d)"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws,constructor_outcomes:true)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations")
      assert_equal [[0,3,15],[0,4,16]],rows[1,2].map { |r| r["arguments"]+[r["actual"]] }
      assert_equal %w[x d],rows[2]["captures"]
      assert_equal [[4,0],[4,0],[1,0]],rows.last(3).map { |r| r.fetch("arguments") }
      assert_equal [nil,nil,4],rows.last(3).map { |r| r["pre_constructor_actual"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      [[".getlocal_WC_1 3",".getlocal_WC_1 4"],["[(0), (4), (16)]","[(0), (4), (15)]"]].each_with_index do |(from,to),i|
        changed = proof.sub(from,to)
        refute_equal proof,changed
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_frame#{i}.lean",changed)["status"]
      end
      [source.sub("d -= 3","d -= 2").sub("d += 4","d += 3"),
       source.sub("matches?(x)","matches?(x / d)"),source.sub("x - 12","x / d")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir,constructor_outcomes:true)["status"]
      end
    end
  end

  def test_exception_inputs_are_checked_before_the_predicate
    source = <<~SPEC
      RSpec::Matchers.define :above_ratio do |d, limit|
        match { |x| x / d > limit }
        match_when_negated { |x| x / d <= limit }
      end
      RSpec.describe "exception inputs" do
        it "binds arguments before fault" do
          expect { expect(3 + 4).to above_ratio(2 - 2, 3) }.to raise_error(ZeroDivisionError)
          expect { above_ratio(0, 1 + 2).does_not_match?(8) }.to raise_error(ZeroDivisionError)
          expect { above_ratio(0, 3).matches?(7) }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    laws = {"above_ratio"=>"x / d > limit","above_ratio#match_when_negated"=>"x / d <= limit"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [7,8,7],result.fetch("expectations").map { |row| row["actual"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub("[(0), (3), (8)]","[(0), (3), (9)]")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_fault_input.lean",changed)["status"]
      [source.sub("3 + 4","3 / 0"),source.sub("1 + 2","1 / 0"),
       source.sub("2 - 2","2 - 1"),source.sub("matches?(7)","matches?(eval('7'))")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
    end
  end

  def test_exception_rows_recheck_the_outcome_and_law
    source = <<~SPEC
      RSpec::Matchers.define :quotient_above do |divisor, limit|
        match do |actual|
          divisor != 0 && actual / divisor > limit
        end
        match_when_negated do |actual|
          q = actual / divisor
          q <= limit
        end
      end
      RSpec.describe "faults" do
        it "preserves negative predicate faults" do
          expect(8).to quotient_above(2,3)
          expect { quotient_above(0,3).does_not_match?(7) }.to raise_error(ZeroDivisionError)
          expect { expect(1).not_to quotient_above(0,4) }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    laws = {"quotient_above"=>"divisor != 0 && actual / divisor > limit",
            "quotient_above#match_when_negated"=>"actual / divisor <= limit"}
    Dir.mktmpdir do |dir|
      assert_equal "proved",B.analyze(source:source,dir:dir)["status"]
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [nil,"ZeroDivisionError","ZeroDivisionError"],result["expectations"].map { |r| r["expected_exception"] }
      refute result["expectations"].last.key?("expected_truth")
      assert_includes File.read(File.join(dir,"spec_yarv.lean")),"Matcher1.exceptionConsequence"
      normal = source.sub("does_not_match?","matches?")
      assert_equal "unknown",B.analyze(source:normal,dir:dir,candidates:laws)["status"]
      ["raise_error(ArgumentError)","raise_error","raise_error(ZeroDivisionError, /zero/)",
       "other.raise_error(ZeroDivisionError)"].each do |error|
        assert_raises(ArgumentError) { B.prepare(source.sub("raise_error(ZeroDivisionError)",error)) }
      end
      ["raise; ","eval('bad'); ","|x| "].each do |extra|
        assert_raises(ArgumentError) { B.prepare(source.sub("expect { ","expect { #{extra}")) }
      end
    end
  end

  def test_constructor_failure_respects_argument_order
    source = <<~SPEC
      class AboveRatio
        def initialize(n, d)
          @threshold = n / d
        end
        def matches?(x)
          x > @threshold
        end
      end
      RSpec.describe "constructor order" do
        it "fails before matching" do
          expect { AboveRatio.new(2 + 2, 1 - 1) }.to raise_error(ZeroDivisionError)
          expect { AboveRatio.new(1, 0).matches?(1 / 0) }.to raise_error(ZeroDivisionError)
          expect { expect(3 + 1).to AboveRatio.new(1, 0) }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,constructor_outcomes:true)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      rows = result.fetch("expectations")
      assert_equal [[4,0],[1,0],[1,0]],rows.map { |r| r.fetch("arguments") }
      assert_equal [nil,nil,4],rows.map { |r| r["pre_constructor_actual"] }
      assert rows.all? { |r| r["constructor_only"] && !r.key?("actual") }
      result = B.analyze(source:source,dir:dir,constructor_outcomes:true,
        candidates:{"AboveRatio"=>"x > (n / d)"})
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"∀ x : Int, Matcher0.prediction"
      assert_includes proof,"case1 laws"
      ["[(4), (0)]","[(1), (0), (4)]"].each_with_index do |from,i|
        changed = proof.sub(from,from.sub("(4)","(5)"))
        refute_equal proof,changed
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"constructor_input#{i}.lean",changed)["status"]
      end
      [source.sub("3 + 1","3 / 0"),source.sub("2 + 2","2 / 0"),
       source.sub("1, 0).matches?", "1, 1).matches?")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir,constructor_outcomes:true)["status"]
      end
    end
  end

  def test_constructor_and_method_exceptions
    source = <<~SPEC
      class AboveRatio
        def initialize(n, d)
          @threshold = n / d
        end
        def matches?(x)
          x > @threshold
        end
      end
      class ConditionalRatio
        def initialize(n,d)
          if d == 0 || n / d > 1
            @limit = n
          else
            @limit = n / (d + 1)
          end
        end
        def matches?(x)
          x > @limit
        end
      end
      RSpec.describe "initialization" do
        it "raises during construction" do
          expect { AboveRatio.new(4,0) }.to raise_error(ZeroDivisionError)
          expect { ConditionalRatio.new(1,-1) }.to raise_error(ZeroDivisionError)
          expect { ConditionalRatio.new(1,-1).matches?(2) }.to raise_error(ZeroDivisionError)
          expect { AboveRatio.new(1,0).matches?(3) }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,constructor_outcomes:true)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      # The straight-line initializer also raises before matches? is entered.
      assert_equal [true,true,true,true],result["expectations"].map { |r| r["constructor_only"] }
      assert result["expectations"].all? { |r| r["input_namespace"] && !r.key?("actual") }
      normal = source.sub("ConditionalRatio.new(1,-1)","ConditionalRatio.new(1,0)")
      assert_equal "unknown",B.analyze(source:normal,dir:dir,constructor_outcomes:true)["status"]
    end
  end

  def test_two_definitions_and_both_polarities
    Dir.mktmpdir do |dir|
      r = B.analyze(source:SOURCE,dir:dir)
      assert_equal "proved",r["status"],r.dig("certificate","diagnostic")
      assert_equal %w[within_square positive_int],r["definitions"].keys
      assert_equal %w[Matcher0 Matcher0 Matcher1 Matcher1],r["expectations"].map { |e| e["definition"] }
      assert_equal [true,false,false,true],r["expectations"].map { |e| e["positive"] }
      assert_equal [-1,4],r["expectations"].first["arguments"]
      assert_equal Digest::SHA256.hexdigest(SOURCE),r["source_sha256"]
      proof = File.read(File.join(dir,"spec_yarv.lean"))
      assert_includes proof,"theorem allExpectations : check0 /\\ check1 /\\ check2 /\\ check3"
      assert_equal Digest::SHA256.file(File.join(dir,"spec_yarv.lean")).hexdigest,r["certificate"]["sha256"]
    end
  end

  def test_false_claims_are_rechecked
    Dir.mktmpdir do |dir|
      [SOURCE.sub("(-1, 4)","(-1, 3)"),SOURCE.sub(".to_not",".to"),
       SOURCE.sub("delta <= limit","delta < limit")].each do |source|
        r = B.analyze(source:source,dir:dir)
        assert_equal "unknown",r["status"]
        assert_equal "unknown",r.dig("certificate","status")
      end
    end
  end

  def test_unsupported_or_ambiguous_rows_cannot_disappear
    Dir.mktmpdir do |dir|
      [SOURCE.gsub("positive_int","expect"),SOURCE.sub(":positive_int",":within_square"),SOURCE.sub("expect(4)","expect(x)"),
       SOURCE.sub("expect(4)","expect(raise 'bad')"),SOURCE.sub("(-1, 4)","(4)"),
       SOURCE.sub("expect(4).to positive_int","expect(4).to missing"),
       SOURCE.sub("it \"checks", "xit \"checks"),SOURCE.sub("context","before"),
       SOURCE.sub("expect(4)","other.expect(4)"),SOURCE.sub(".to positive_int","&.to positive_int"),
       SOURCE.split("RSpec.describe").first,""].each do |source|
        assert_equal "unknown",B.analyze(source:source,dir:dir)["status"],source
      end
      assert_empty Dir.children(dir)
    end
  end
end
