# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_conditional_arguments"

class GenConditionalArgumentsTest < Minitest::Test
  def test_short_circuit_and_changed_jump
    src = <<~SPEC
      RSpec.describe "guards" do
        it { x=0; expect(x).to probe(x==0 || 6/x>0 ? 1 : 2) }
        it { x=0; expect(x).to probe(x>0 && 6/x>0 ? 1 : 2) }
        it { x=2; expect(x).to probe((x<0 || x>=2) && 6/x>1 ? x : 0) }
      end
        it { x=0; expect(x).to probe((x>0 && 6/x>1) || x==0 ? 1 : 0) }
    SPEC
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      text = File.binread(File.join(dir,proof["file"]))
      altered = text.sub(/(def actualOps0 .*?)[.]brTrue/,'\1.brFalse')
      refute_equal text,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed_jump.lean",altered)["status"]
    end
  end

  def test_all_four_comparison_guard_trees
    trees = lambda do |leaves|
      next leaves if leaves.one?
      (1...leaves.size).flat_map do |i|
        left = trees.call(leaves.take(i))
        right = trees.call(leaves.drop(i))
        left.product(right,["&&","||"]).map { |a,b,op| "(#{a} #{op} #{b})" }
      end
    end
    guards = trees.call(["x<0","x==0","x>=2","x>5"])
    assert_equal 40,guards.uniq.size
    examples = guards.map { |g| "it { x=2; expect(x).to probe(#{g} ? 3 : 7) }" }
    Dir.mktmpdir do |dir|
      src = "RSpec.describe('trees') { #{examples.join('; ')} }"
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      assert_equal 40,proof["examples"]
    end
  end

  def test_chained_short_circuit_joins
    guards = ["(((x==0 || 6/x>1) && x<4) || x>8) && x>=0",
              "((x>0 && 6/x>1) || x<0) && x<5"]
    cases = [-2,0,2,4,9].product(guards).map { |x,g| "x=#{x}; y=#{g} ? 1 : 0; y" }
    values = cases.map { |s| RubyVM::InstructionSequence.compile(s).eval }
    assert_equal [0,1,1,0,1,1,0,0,1,0],values
    src = "RSpec.describe('chain') { it { x=0; expect(x).to probe(#{guards.map { |g| "#{g} ? 1 : 0" }.join(', ')}) } }"
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      replay = RailsFormal::GenBranchInput.check(cases,dir,expected:values)
      assert_equal "proved",replay["status"],replay.inspect
    end
    ops = [[:opt_lt],[:dup],[:branchif,5],[:pop],[:opt_ge],[:dup],[:branchunless,5],[:pop]]
    assert_throws(:unsupported) { RailsFormal::GenBranchInput.normalize_guards(ops) }
  end

  def test_subjectless_case_short_circuit
    first = "when x==0, 6/x>2 then 11;"
    second = "when x>=-2 && x<4 then 22;"
    expr = "case; #{first} #{second} else 33; end"
    cases = [-5,-2,0,1,2,3,4].map { |x| "x=#{x}; y=#{expr}; y" }
    expected = [33,22,11,11,11,22,33]
    assert_equal expected,cases.map { |s| RubyVM::InstructionSequence.compile(s).eval }
    src = "RSpec.describe('case') { it { x=0; expect(x).to probe((#{expr})) } }"
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      replay = RailsFormal::GenBranchInput.check(cases,dir,expected:expected)
      assert_equal "proved",replay["status"],replay.inspect
      swapped = RubyVM::InstructionSequence.compile(cases[2].sub("#{first} #{second}","#{second} #{first}"))
      assert_equal 22,swapped.eval
      assert_equal "unknown",RailsFormal::GenBranchInput.check([cases[2]],dir,compiled:[swapped])["status"]
      [expr.sub("case;","case x;"),expr.sub("else 33;",""),expr.sub("11;","x=2; 11;")].each do |bad|
        assert_equal "unknown",RailsFormal::GenConditionalArguments.check(src.sub(expr,bad),dir)["status"]
      end
    end
  end

  def test_short_circuit_unless_and_elsif
    a = "unless x==0 || 6/x<1 then 12/x else 9 end"
    b = "if x==0 then 7 elsif x<0 && 6/x<0 then -x elsif 6/x>1 then 3 else 4 end"
    cases = [-2,0,2,8].product([a,b]).map { |x,expr| "x=#{x}; y=#{expr}; y" }
    expected = [9,2,9,7,6,3,9,4]
    assert_equal expected,cases.map { |src| RubyVM::InstructionSequence.compile(src).eval }
    src = "RSpec.describe('guards') { it { x=0; expect(x).to probe((#{a}), (#{b})) } }"
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",result["status"],result.inspect
      proof = RailsFormal::GenBranchInput.check(cases,dir,expected:expected)
      assert_equal "proved",proof["status"],proof.inspect
      swapped = RubyVM::InstructionSequence.compile(cases.first.sub("unless","if"))
      assert_equal "unknown",RailsFormal::GenBranchInput.check([cases.first],dir,compiled:[swapped])["status"]
      [a.sub(" else 9",""),b.sub(" else 4",""),a.sub("12/x","x=2; 12/x")].each do |bad|
        assert_equal "unknown",RailsFormal::GenConditionalArguments.check(src.sub(a,bad),dir)["status"]
      end
    end
  end

  def test_utf8_crlf_source_offsets
    src = "RSpec.describe('root') do\r\n  it('\u65e5\u672c') { x=2;\r\n    expect(x).to probe(x>0 && x<5 ? x : 1) }\r\nend"
    first = src.b.index("{")
    last = src.b.index("}") + 1
    refute_equal src.index("{"),first
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      assert_equal Digest::SHA256.hexdigest(src.b),proof["sha256_source"]
      text = File.binread(File.join(dir,proof["file"]))
      key = "byteSpan lineWidths #{first} #{last}"
      assert text.include?(key)
      assert_includes text,"theorem offsetPreservation0"
      [text.gsub(key,"byteSpan lineWidths #{src.index('{')} #{last}"),
       text.gsub(key,"byteSpan lineWidths #{first} #{last-1}"),
       text.sub("lineWidths : List Nat := [26,","lineWidths : List Nat := [25,")].each_with_index do |changed,i|
        refute_equal text,changed
        bad = RailsFormal::GenAudit.verify(dir,"offset#{i}.lean",changed)
        assert_equal "unknown",bad["status"]
        assert_includes bad["diagnostic"],"is false"
      end
    end
  end

  def test_same_line_block_selection
    src = "RSpec.describe('root') { context('nested') { it { x=3; expect(x).to probe(x>1 && x<5 ? -x : 0) }; it { x=4; expect(x).not_to probe(x>1 && x<5 ? x : 1) } } }"
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      assert_equal 2,proof["examples"]
      text = File.binread(File.join(dir,proof["file"]))
      assert text.include?("theorem sitePreservation1")
      rows = text.lines.select { |l| l.include?("BlockEntry.mk") && l.include?("some (") }
      assert_equal 2,rows.size
      first,second = rows
      assert_includes first,"[1, #{src.index('{ x=3;')}, 1,"
      [text.sub(first,""), text.sub(first,first+first),
       text.sub(first,first.sub(/some .*/,second[/some .*/]))].each_with_index do |changed,j|
        refute_equal text,changed
        bad = RailsFormal::GenAudit.verify(dir,"wrong_site#{j}.lean",changed)
        assert_equal "unknown",bad["status"]
        assert_includes bad["diagnostic"],"is false"
      end
    end
  end

  def test_short_circuit_frame_boundaries
    src = "RSpec.describe('frame') { it { x=3; expect(x).not_to probe(x>1 && x<5 ? -x : 0) } }"
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      text = File.binread(File.join(dir,proof["file"]))
      assert text.include?("theorem framePreservation0")
      line = text.lines.find { |l| l.start_with?("def frameOps0 ") }
      [[".send #{'expect'.bytes} 20 1, .receiver",".send #{'expect'.bytes} 20 1, .other"],
       [".send #{'probe'.bytes} 20 1",".send #{'probe'.bytes} 20 2"],
       [".send #{'not_to'.bytes} 16 1",".send #{'to'.bytes} 16 1"],
       [".leave]",".other, .leave]"]].each_with_index do |(from,to),i|
        changed = line.sub(from,to)
        refute_equal line,changed
        bad = RailsFormal::GenAudit.verify(dir,"boundary#{i}.lean",text.sub(line,changed))
        assert_equal "unknown",bad["status"]
        assert_includes bad["diagnostic"],"is false"
      end
    end
  end

  def test_cruby_operands
    args = "x>0 && y>=1 ? x+9 : -y"
    src = "RSpec.describe('slots') { it { x=3; y=7; expect(x).to probe(#{args}) } }"
    assert_equal 12,RubyVM::InstructionSequence.compile("x=3; y=7; #{args}").eval
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      text = File.binread(File.join(dir,proof["file"]))
      assert text.include?("theorem operandPreservation0")
      line = text.lines.find { |l| l.start_with?("def operands0 ") }
      [[".getlocal_WC_0 4",".getlocal_WC_0 3"],
       [".getlocal_WC_0 4",".getlocal_WC_0 5"],
       [".putobject (9)",".putobject (8)"],
       ['.opt_plus [43] 16 1','.opt_plus [45] 16 1'],
       ['.opt_ge [62, 61] 16 1','.opt_ge [62, 61] 16 0']].each_with_index do |(from,to),i|
        changed = line.sub(from,to)
        refute_equal line,changed
        bad = RailsFormal::GenAudit.verify(dir,"operand#{i}.lean",text.sub(line,changed))
        assert_equal "unknown",bad["status"]
        assert_includes bad["diagnostic"],"is false"
      end
    end
  end

  def test_two_raw_joins_and_changed_pop
    args = "(x<0 || x>=2) && 6/x>1 ? x : 0, (x>0 && 6/x>1) || x==0 ? 1 : 0"
    src = "RSpec.describe('joins') { it { x=2; expect(x).to probe(#{args}) } }"
    assert_equal [2,1],RubyVM::InstructionSequence.compile("x=2; [#{args}]").eval
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      text = File.binread(File.join(dir,proof["file"]))
      assert text.include?("theorem rawArgumentPreservation0")
      assert text.include?("theorem labeledArgumentPreservation0")
      labels = text.lines.find { |l| l.start_with?("def labeledOps0 ") }
      marks = labels.scan(/[.]mark [0-9]+/)
      assert_operator marks.size,:>=,2
      [labels.sub(marks.first,marks[1]),
       labels.sub(marks.first,".mark 999999"),
       labels.gsub(/#{marks.first}\b|#{marks[1]}\b/) { |m| m == marks.first ? marks[1] : marks.first }].each_with_index do |altered,j|
        refute_equal labels,altered
        bad = RailsFormal::GenAudit.verify(dir,"bad_label#{j}.lean",text.sub(labels,altered))
        assert_equal "unknown",bad["status"]
        assert_includes bad["diagnostic"],"is false"
      end
      line = text.lines.find { |l| l.start_with?("def rawOps0 ") }
      assert_equal 2,line.scan(".pop").size
      changed = text.sub(line,line.sub(".pop",".dup"))
      bad = RailsFormal::GenAudit.verify(dir,"changed_pop.lean",changed)
      assert_equal "unknown",bad["status"]
      assert_includes bad["diagnostic"],"is false"
      shifted = line.sub(/\.brTrue (\d+)/) { ".brTrue #{Regexp.last_match(1).to_i+1}" }
      refute_equal line,shifted
      bad = RailsFormal::GenAudit.verify(dir,"shifted.lean",text.sub(line,shifted))
      assert_equal "unknown",bad["status"]
      assert_includes bad["diagnostic"],"is false"
    end
  end

  def test_fused_targets_match_raw_stack_semantics
    model = RailsFormal::GenAudit.base("GenGuardFusion")
    branches = {branchif: "true", branchunless: "false"}
    claims = branches.keys.repeated_permutation(2).with_index.map do |(first,join),i|
      ops = [[:opt_lt],[:dup],[first,5],[:pop],[:opt_ge],[join,8],
             [:putobject,1],[:jump,9],[:putobject,2]]
      compact = RailsFormal::GenBranchInput.normalize_guards(ops)
      name,target = compact.fetch(1)
      # Independent numbering after deleting two slots: RHS 2, join 3,
      # fallthrough 4, destination 6, end 7.
      assert_equal [[join,6],[:putobject,1],[:jump,7],[:putobject,2]],compact.drop(3)
      <<~LEAN
        theorem fusedTarget#{i} (s : List GuardFusion.Operand) :
            GuardFusion.raw #{branches[first]} #{branches[join]} 2 6 4 s =
            GuardFusion.branch #{branches.fetch(name)} #{target} 2 s := by
          rw [GuardFusion.fusion]
          rfl
      LEAN
    end.join
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenAudit.verify(dir,"fusion.lean",model + claims)
      assert_equal "proved",proof["status"],proof.inspect
      changed = claims.sub("branch true 6 2","branch true 4 2")
      refute_equal claims,changed
      failed = RailsFormal::GenAudit.verify(dir,"wrong_join.lean",model + changed)
      assert_equal "unknown",failed["status"]
      assert_includes failed["diagnostic"],"rfl"
    end
  end

  def test_reject_invalid_short_circuit_edges
    ops = [[:opt_lt],[:dup],[:branchif,5],[:pop],[:opt_ge],[:branchunless,6]]
    assert_equal [[:opt_lt],[:branchif,4],[:opt_ge],[:branchunless,4]],
      RailsFormal::GenBranchInput.normalize_guards(ops)
    [2,3].each do |target|
      assert_throws(:unsupported) do
        RailsFormal::GenBranchInput.normalize_guards(ops + [[:jump,target]])
      end
    end
    assert_throws(:unsupported) { RailsFormal::GenBranchInput.normalize_guards(ops.take(5)) }
  end

  def test_short_circuit_runtime
    cases = [-2,0,2,9].product(["x==0 || 6/x>0","(x<0 || x>0) && 6/x>0"]).map do |x,guard|
      "x=#{x}; y=#{guard} ? 3 : 7; y"
    end
    Dir.mktmpdir do |dir|
      values = cases.map { |src| RubyVM::InstructionSequence.compile(src).eval }
      assert_equal [7,7,3,7,3,3,7,7],values
      proof = RailsFormal::GenBranchInput.check(cases,dir,expected:values)
      assert_equal "proved",proof["status"],proof.inspect
      bad = "x=0; y=x==0 && 6/x>0 ? 1 : 2; y"
      assert_raises(ZeroDivisionError) { RubyVM::InstructionSequence.compile(bad).eval }
      assert_equal "unknown",RailsFormal::GenBranchInput.check([bad],dir)["status"]
    end
  end

  def test_nested_branch_and_unselected_zero_division
    src = <<~SPEC
      RSpec.describe "conditional" do
        it { x=4; expect(x).to probe(x>0 ? (x<5 ? x+1 : 99) : 7/0, x-1) }
        it { x=2; expect(x).to probe(3*(if x==2 then x else -x end)) }
      end
    SPEC
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenConditionalArguments.check(src,dir)
      assert_equal "proved",proof["status"],proof.inspect
      text = File.binread(File.join(dir,proof["file"]))
      changed = text.sub(".push (99)",".push (98)")
      refute_equal text,changed
      result = RailsFormal::GenAudit.verify(dir,"changed.lean",changed)
      assert_equal "unknown",result["status"]
      assert_includes result["diagnostic"],"is false"
    end
  end
end
