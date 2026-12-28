require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenMatcherLocalsTest < Minitest::Test
  SRC = <<~RUBY
    RSpec::Matchers.define(:within_delta) do |target,limit|
      match do |x|
        offset = x-target
        distance = offset.abs
        distance <= limit
      end
    end
    RSpec::Matchers.define(:above_scaled) do |base,multiplier|
      match { |value| threshold=base*multiplier; value > threshold }
    end
    def within?(x,target,limit); d=x-target; d.abs <= limit; end
  RUBY
  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"match.rb") }
  end

  def test_predicate_bridge
    require_relative "../lib/rails_formal/gen_predicate_bridge"
    require_relative "../lib/rails_formal/gen_auto_matcher"

    source = <<~'RUBY'
      RSpec::Matchers.define(:below_shifted) do |n,limit|
        match do |x|
          -(x - n) <= limit
        end
      end
    RUBY

    audit = scan(source)
    entry = audit.proofs.first.first

    call = Prism.parse(source).value.statements.body.first
    loc = call.block.body.body.first.block.location
    location = [loc.start_line,loc.start_column,loc.end_line,loc.end_column]
    args = [2,1]
    extracted = RailsFormal::GenAutoMatcher.decode(call,:below_shifted,args,location)
    assert_equal "le",extracted.fetch("op")

    theorem = RailsFormal::GenPredicateBridge.theorem(entry,extracted,args)
    refute_nil theorem

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      proof = File.read(File.join(dir,"translation0.lean"), encoding: "UTF-8")
      result = RailsFormal::GenAudit.verify(dir,"bridge.lean",proof + "\n" + theorem + "\n")
      assert_equal "proved", result["status"], result.inspect

      mutated = Marshal.load(Marshal.dump(extracted))
      mutated["op"] = "lt"
      mutated_theorem = RailsFormal::GenPredicateBridge.theorem(entry,mutated,args)
      refute_nil mutated_theorem
      mutated_result = RailsFormal::GenAudit.verify(dir,"bridge_mutated.lean",proof + "\n" + mutated_theorem + "\n")
      assert_equal "unknown", mutated_result["status"], mutated_result.inspect
    end

    malformed = Marshal.load(Marshal.dump(extracted))
    malformed["var"] = "x); sorry --"
    assert_nil RailsFormal::GenPredicateBridge.theorem(entry,malformed,args)

    invalid_captures = RailsFormal::GenAutoMatcher.decode(call,:below_shifted,[2],location)
    assert_nil RailsFormal::GenPredicateBridge.theorem(entry,invalid_captures,[2])
  end

  def test_magnitude_predicate
    source = <<~RUBY
      RSpec::Matchers.define(:near_value) do |center,limit|
        match { |x| (x-center).abs <= limit }
      end
      RSpec::Matchers.define(:scaled_distance) do |n|
        match { |x| (x * 2 - n).abs > 3 }
      end
    RUBY

    audit = scan(source)
    entry, tree = audit.proofs.first
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenAudit.source_proof(audit, dir)
      assert_equal "proved", entry["magnitude_check"], report.inspect
      assert_equal "proved", audit.proofs.fetch(1).first["magnitude_check"], report.inspect
      mutated = Marshal.load(Marshal.dump(tree))
      mutated[1] = "lt"
      _, statement = RailsFormal::GenMagnitudePredicate.theorem(entry, mutated)
      refute_nil statement
      base = File.read(File.join(dir, "translation0.lean"), encoding: "UTF-8")
      result = RailsFormal::GenAudit.verify(dir, "strict.lean", base + "\n" + statement + "\n")
      assert_equal "unknown", result["status"]
      mutated[3] = ["bound", entry.fetch("arity")]
      assert_nil RailsFormal::GenMagnitudePredicate.theorem(entry, mutated)
    end

    matcher_class = Class.new do
      include RSpec::Matchers
    end
    matcher_class.class_eval(source)
    matcher = matcher_class.new

    (-5..5).each do |x|
      (-2..2).each do |center|
        (-1..4).each do |limit|
          expected = x >= center - limit && x <= center + limit
          assert_equal expected, matcher.near_value(center, limit).matches?(x),
            "x=#{x}, center=#{center}, limit=#{limit}"
        end
      end
    end
  end

  def test_negated_integer_expression
    source = <<~'RUBY'
      RSpec::Matchers.define(:below_shifted) do |n,limit|
        match do |x|
          -(x - n) <= limit
        end
      end
    RUBY
    audit = scan(source)
    assert_equal 1,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",audit.proofs.first.first["status"]
    end

    matcher_class = Class.new do
      include RSpec::Matchers
      class_eval(source)
    end
    obj = matcher_class.new
    (-8..8).to_a.product((-3..3).to_a,(-4..4).to_a).each do |x,n,limit|
      expected = n-x <= limit
      assert_equal expected,obj.below_shifted(n,limit).matches?(x)
    end

    require_relative "../lib/rails_formal/gen_auto_matcher"
    call = Prism.parse(source).value.statements.body.first
    loc = call.block.body.body.first.block.location
    location = [loc.start_line,loc.start_column,loc.end_line,loc.end_column]
    args = [2,1]
    extracted = RailsFormal::GenAutoMatcher.decode(call,:below_shifted,args,location)
    assert_equal "le",extracted.fetch("op")
    assert_equal "sub",extracted.fetch("args").first.fetch("op")

    boolean_source = source.sub("-(x - n) <= limit","-(x > n)")
    boolean_call = Prism.parse(boolean_source).value.statements.body.first
    boolean_loc = boolean_call.block.body.body.first.block.location
    boolean_location = [boolean_loc.start_line,boolean_loc.start_column,boolean_loc.end_line,boolean_loc.end_column]
    assert_nil RailsFormal::GenAutoMatcher.decode(boolean_call,:below_shifted,args,boolean_location)
  end

  def test_frame_widths_and_reversed_capture_order
    widths = [0,1,2,5]
    source = widths.map do |width|
      names = Array.new(width) { |i| "arg#{i}" }
      params = names.empty? ? "" : "|#{names.join(',')}|"
      <<~RUBY
        RSpec::Matchers.define(:slot_gate_#{width}) do #{params}
          match do |x|
            d = x+1
            #{names.reverse.map { |name| "d = d*2 - #{name}" }.join("; ")}
            d >= 0
          end
        end
      RUBY
    end.join
    audit = scan(source)
    assert_equal widths.map { |w| [2,w] },audit.proofs.map { |_,tree,_| tree[5].take(2) }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*widths.size,audit.proofs.map { |row,*| row["status"] }
    end
    obj = Class.new { include RSpec::Matchers; class_eval(source) }.new
    widths.product([-2,1,3]).each do |w,seed|
      args = Array.new(w) { |j| seed+j }
      threshold = args.each_with_index.sum { |v,j| v * 2**j }
      (-8..8).each do |x|
        expected = (x+1) * 2**w >= threshold
        assert_equal expected,obj.public_send("slot_gate_#{w}",*args).matches?(x)
      end
    end
  end

  def test_frame_operands
    audit = scan(SRC)
    actual = audit.proofs.first[1].fetch(5)
    assert_equal [3,2],actual.take(2)
    assert_equal [[:getlocal_WC_0,5],[:getlocal_WC_1,4],[:setlocal_WC_0,4],
                  [:getlocal_WC_0,4],[:setlocal_WC_0,3],[:getlocal_WC_0,3],[:getlocal_WC_1,3]],
                 actual.last.select { |ins| Symbol === ins.first }
    assert_equal [4,0],audit.proofs.last[1].fetch(5).take(2)
  end

  def test_frame_tampering
    [
      [:getlocal_WC_1,[:getlocal_WC_0,4]],
      [:getlocal_WC_1,[:getlocal_WC_1,3]],
      [:getlocal_WC_0,[:getlocal_WC_0,2]],
      [:setlocal_WC_0,[:setlocal_WC_0,3]]
    ].each do |kind,bad|
      audit = scan(SRC.lines.take(7).join)
      row,tree,ops = audit.proofs.first
      before = Marshal.dump([ops,tree[4]])
      tree.fetch(5).last.find { |op| op.first == kind }.replace(bad)
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(audit,dir)
        assert_equal "unknown",row["status"],bad.inspect
        assert_equal before,Marshal.dump([ops,tree[4]])
      end
    end
  end

  def test_nested_slots
    audit = scan(SRC)
    assert_equal 3,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*3,audit.proofs.map { |row| row.first["status"] }
      proof = File.read(File.join(dir,"translation0.lean"),encoding:"UTF-8")
      assert_equal 3,proof.scan(/^theorem frameTranslation/).size
      assert_equal 3,proof.scan(/^theorem booleanResult\d+/).size
    end
    assert_equal %w[x target limit],audit.proofs.first.first["parameters"]
    assert_equal "unknown",audit.proofs.first.first["dispatch"]
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    (-4..5).to_a.product([-2,0,3],[-1,0,2]).each do |x,t,d|
      expected = (t-d..t+d).cover?(x)
      assert_equal expected,obj.within_delta(t,d).matches?(x)
      assert_equal expected,obj.within?(x,t,d)
      assert_equal x>t*d,obj.above_scaled(t,d).matches?(x)
    end
  end

  EARLY = <<~RUBY
    RSpec::Matchers.define(:shifted_gate) do |n|
      match do |x|
        d = x - n
        next false if d < 0
        d = d + 1
        next true unless d > 3
        d == 6
      end
    end
  RUBY

  def test_early_exit_with_reassignment
    audit = scan(EARLY)
    assert_equal 1,audit.proofs.size
    row,_,ops = audit.proofs.first
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",row["status"],row.inspect
      proof = File.read(File.join(dir,"translation0.lean"))
      assert_includes proof,"theorem booleanResult0"
      assert_includes proof,"theorem rawTranslation0"
    end
    obj = Class.new { include RSpec::Matchers; class_eval(EARLY) }.new
    (-9..9).to_a.product([-2,0,3]).each do |x,n|
      assert_equal [0,1,2,5].include?(x-n),obj.shifted_gate(n).matches?(x)
    end
    ops.find { |op| op.first == "branch" }[2] += 1
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
    end
  end

  def test_compound_assignment_translation
    source = <<~'RUBY'
      RSpec::Matchers.define(:shifted_total) do |base, factor|
        match { |x| d = x; d -= base; d *= factor; d += x; d > 1 }
      end
    RUBY
    audit = scan(source)
    assert_equal 1, audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved", audit.proofs.first.first["status"]
      assert_includes File.read(File.join(dir,"translation0.lean")), "theorem rawTranslation0"
    end
    obj = Class.new { include RSpec::Matchers; class_eval(source) }.new
    (-4..4).to_a.product([-2,0,3],[-3,0,2]).each do |x,base,factor|
      assert_equal (x-base)*factor+x > 1, obj.shifted_total(base,factor).matches?(x)
    end
  end

  def test_parallel_assignment_translation
    source = "RSpec::Matchers.define(:above) { |limit| match { |v| a,b = limit,v; a,b = b,a; a > b } }"
    audit = scan(source)
    assert_equal 1, audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      assert_equal "proved", audit.proofs.first.first["status"]
      assert_includes File.read(File.join(dir,"translation0.lean")), "theorem rawTranslation0"
    end
  end

  def test_nested_assignment_joint
    matcher = COMPUTED.sub("d = x - n", "a,(b,c) = x,[n,limit]; d = a - b")
                      .sub("d * d <= limit", "d * d <= c")
    check_computed_joint(matcher)
  end

  def test_parallel_assignment_joint
    matcher = COMPUTED.sub("d = x - n", "a,b = n,x; a,b = b,a; d = a - b")
    check_computed_joint(matcher)
  end

  def test_computed_joint_with_compound_assignment
    matcher = COMPUTED.sub("d = x - n", "d = x; d -= n").sub("d = d + 1", "d += 1")
                      .sub("d == 6", "d *= 2; d == 12")
    check_computed_joint(matcher)
  end

  def test_computed_joint
    check_computed_joint(COMPUTED)
  end

  def test_short_joint
    check_computed_joint(SHORT)
  end

  def check_computed_joint(matcher)
    require_relative "../lib/rails_formal/gen_app"
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"computed_spec.rb"),matcher + <<~'RUBY')
        class Shift
          def self.twice(n) = n + n
        end
        RSpec.describe Shift do
          it { expect(Shift.twice(0)).not_to computed_gate(3,4) }
          it { expect(Shift.twice(1)).to computed_gate(3,4) }
          it { expect(Shift.twice(2)).not_to computed_gate(3,4) }
          it { expect(Shift.twice(2)).to computed_gate(2,4) }
          it { expect(Shift.twice(3)).not_to computed_gate(3,4) }
          it { expect(Shift.twice(4)).to computed_gate(3,4) }
        end
      RUBY
      x = {"op"=>"var","name"=>"x"}
      rule = {"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"add","args"=>[x,x]}}
      report = RailsFormal::GenApp.analyze(dir,{"Shift.twice"=>rule},nil,runtime:true,semantics:true)
      assert_equal "proved",report["status"],report["issues"].inspect
      assert_equal 6,report.dig("counts","proved_assertions")
      assert_equal "proved",report.dig("joint","status")
    end
  end

  def test_early_exit_joint
    require_relative "../lib/rails_formal/gen_app"
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"early_spec.rb"),EARLY + <<~'RUBY')
        class Shift
          def self.twice(n) = n + n
        end
        RSpec.describe Shift do
          it { expect(Shift.twice(1)).not_to shifted_gate(3) }
          it { expect(Shift.twice(2)).to shifted_gate(3) }
          it { expect(Shift.twice(3)).not_to shifted_gate(3) }
          it { expect(Shift.twice(4)).to shifted_gate(3) }
        end
      RUBY
      x = {"op"=>"var","name"=>"x"}
      rule = {"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"add","args"=>[x,x]}}
      report = RailsFormal::GenApp.analyze(dir,{"Shift.twice"=>rule},nil,runtime:true,semantics:true)
      assert_equal "proved",report["status"],report["issues"].inspect
      assert_equal 4,report.dig("counts","proved_assertions")
      assert_equal "proved",report.dig("joint","status")
    end
  end

  def test_unsupported_early_values
    ["next 7 if d < 0","next false if external(d)","break false if d < 0"].each do |bad|
      assert_empty scan(EARLY.sub("next false if d < 0",bad)).proofs
    end
  end

  COMPUTED = <<~RUBY
    RSpec::Matchers.define(:computed_gate) do |n,limit|
      match do |x|
        d = x - n
        next d * d <= limit if d < 0
        d = d + 1
        next d * 2 > limit unless d > 3
        d == 6
      end
    end
  RUBY

  SHORT = COMPUTED.sub("if d < 0","if d < 0 && (x > limit || n >= 2)")
                  .sub("unless d > 3","unless d > 3 || x == n && limit < 2")
  def test_chained_short_circuit
    src = EARLY.sub("if d < 0","if (d < 0 && x < n && n > 0)")
    audit = scan(src)
    assert_equal 1,audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",audit.proofs.first.first["status"]
    end
    obj = Class.new { include RSpec::Matchers; class_eval(src) }.new
    (-6..6).to_a.product([-3,0,2]).each do |x,n|
      expected = !(x<n && n.positive?) && (x<=n+2 || x==n+5)
      assert_equal expected,obj.shifted_gate(n).matches?(x)
    end
  end

  def test_raw_guard_polarity_and_stack
    [
      ->(raw) { raw[raw.index(["dup"])+1][1] = false },
      ->(raw) { raw[raw.index(["pop"])] = ["dup"] }
    ].each do |mutate|
      audit = scan(SHORT)
      row,tree,_ = audit.proofs.first
      mutate.call(tree.fetch(3))
      Dir.mktmpdir do |dir|
        RailsFormal::GenAudit.source_proof(audit,dir)
        assert_equal "unknown",row["status"]
      end
    end
  end

  def test_matcher_label_identity
    tree = scan(SHORT).proofs.fetch(0)[1]
    expected = []
    RubyVM::InstructionSequence.compile(SHORT).each_child do |dsl|
      dsl.each_child do |matcher|
        matcher.to_a[13].each do |ins|
          if Symbol === ins && ins.to_s.start_with?("label_")
            expected << ["mark",ins]
          elsif Array === ins && [:branchif,:branchunless].include?(ins.first)
            expected << ["branchBool",ins.first == :branchif,ins.last]
          end
        end
      end
    end
    refute_empty expected
    assert_equal expected,tree.fetch(4).select { |op| %w[mark branchBool].include?(op.first) }
  end

  def test_raw_guard_replay
    audit = scan(SHORT)
    row,tree,ops = audit.proofs.fetch(0)
    raw = tree.fetch(3)
    assert_includes raw,["dup"]
    assert_includes raw,["pop"]
    before = Marshal.dump(ops)
    branch = raw.each_cons(2).find { |a,b| a == ["dup"] && b.first == "branchBool" }.last
    branch[2] += 1
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
      assert_equal before,Marshal.dump(ops)
    end
  end

  def test_short_circuit
    audit = scan(SHORT)
    assert_equal 1,audit.proofs.size
    row,_,ops = audit.proofs.first
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",row["status"]
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SHORT) }.new
    (-9..9).to_a.product([-2,0,3],[-1,2,4,9]).each do |x,n,l|
      d = x-n
      expected = if x<n && (l<x || 1<n)
                   (n-x)**2 <= l
                 elsif d<=2 && (d!=0 || l>=2)
                   2*d+2 > l
                 else
                   d==5
                 end
      assert_equal expected,obj.computed_gate(n,l).matches?(x)
    end
    ops.find { |op| op.first == "branch" }[2] += 1
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
    end
    assert_empty scan(SHORT.sub("x > limit","external(x)")).proofs
  end

  def test_computed_exit
    audit = scan(COMPUTED)
    assert_equal 1,audit.proofs.size
    row,_,ops = audit.proofs.first
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",row["status"],row.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(COMPUTED) }.new
    (-9..9).to_a.product([-2,0,3],[-1,2,4,9]).each do |x,n,limit|
      delta = x-n
      expected = if delta.negative?
                   delta**2 <= limit
                 elsif delta <= 2
                   2*delta+2 > limit
                 else
                   delta == 5
                 end
      assert_equal expected,obj.computed_gate(n,limit).matches?(x)
    end
    ops.find { |op| op.first == "exitCompare" }[1] = "gt"
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
    end
  end

  def test_bad_capture_and_effects
    ["e+=1; x>e","y=y+1; y>x","y=unknown(x); y<e","z=x+1; z"].each do |body|
      assert_empty scan("RSpec::Matchers.define(:m) { |e| match { |x| #{body} } }").proofs
    end
    audit = scan(SRC.lines.take(7).join)
    row,_,ops = audit.proofs.first
    load = ops.find { |ins| ins == ["load",1] }
    refute_nil load
    load[1] = 2
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
    end
  end
end
