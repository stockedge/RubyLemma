# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenBranchTest < Minitest::Test
  CASES = [
    ["if x < 0 || x > 10; 0; else; x; end", ->(x) { (0..10).cover?(x) ? x : 0 }],
    ["x >= 0 && x < 5 ? x : 4", ->(x) { (0...5).cover?(x) ? x : 4 }],
    ["case x; when 1, 2; x + 1; when -4; -x; else; 9; end", ->(x) { {1=>2,2=>3,-4=>4}.fetch(x,9) }],
    ["x == 0 ? 1 : x / 2", ->(x) { x.zero? ? 1 : x.div(2) }],
    ["x > 0 ? x / 2 : 1", ->(x) { x.positive? ? x.div(2) : 1 }],
    ["x <= 0 ? x / 3 : x", ->(x) { x.positive? ? x : x.div(3) }],
    ["x % 3 == 0 ? true : false", ->(x) { x.remainder(3).zero? }],
    ["x < 0 ? -x : x", ->(x) { x.abs }],
    ["x.abs < 10 ? 1 : 0", ->(x) { (-9..9).cover?(x) ? 1 : 0 }],
    ["x.odd? ? 1 : 0", ->(x) { x % 2 }],
    ["x.between?(-3,4) ? x : 0", ->(x) { (-3..4).cover?(x) ? x : 0 }],
    ["x == 0 ? :zero : :other", ->(x) { x.zero? ? :zero : :other }],
    ["unless x > 0; 0; else; x; end", ->(x) { [x,0].max }],
    ["x < 0 ? 0 : x * 2", ->(x) { [0,x*2].max }],
    ["x <= 5 ? 1 : 2", ->(x) { x > 5 ? 2 : 1 }],
    ["x >= -3 ? x : -3", ->(x) { [x,-3].max }],
    ["x + 1 > 3 ? x - 2 : 0", ->(x) { [0,x-2].max }],
    ["x == 0 ? 7 : x", ->(x) { x.zero? ? 7 : x }],
    ["if x < 1; 4; elsif x == 3; 2; else; 8; end", ->(x) { x <= 0 ? 4 : {3=>2}.fetch(x,8) }]
  ].freeze

  def test_source_vs_compiled_and_mutation
    scan = RailsFormal::GenSourceAudit.new
    klass = Class.new
    CASES.each_with_index do |(expr, expected), i|
      src = "def self.f#{i}(x); #{expr}; end"
      scan.scan(src,"case#{i}.rb")
      # Only the handwritten cases above are executed.
      klass.class_eval(src)
      [-2**72,*(-6..7),2**72].each do |x|
        assert_equal expected.call(x), klass.public_send("f#{i}",x)
      end
    end
    assert_equal CASES.size, scan.proofs.size
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "proved", proof["certificates"].first["status"], proof.inspect
      scan.proofs.first.last[2] = "ge"
      proof = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown", proof["certificates"].first["status"]
    end
  end

  def test_multiple_arguments_and_operand_order
    cases = ["def self.larger(x,y) = x > y ? x : y",
             "def self.nonlinear(a,b,c) = (b - a) * c"]
    scan = RailsFormal::GenSourceAudit.new
    klass = Class.new
    cases.each do |src|
      scan.scan(src,"multi.rb")
      klass.class_eval(src)
    end
    [-6,0,8].repeated_permutation(3) do |a,b,c|
      assert_equal [a,b].max,klass.larger(a,b)
      assert_equal b*c - a*c,klass.nonlinear(a,b,c)
    end
    assert_equal [2,3],scan.proofs.map { |entry,| entry["arity"] }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved","proved"],scan.proofs.map { |entry,| entry["status"] }
      scan.proofs.last.last[0,2] = scan.proofs.last.last[0,2].reverse
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown", scan.proofs.last.first["status"]
    end
  end

  def test_mutated_case_dispatch_fallback_is_rejected
    iseq = RubyVM::InstructionSequence.compile("def f(x); case x; when 3; 8; else; 0; end; end")
    RailsFormal::GenSourceAudit.sequences(iseq.to_a) do |seq|
      next unless seq[9] == :method
      refute_nil RailsFormal::GenBranch.bytecode(seq)
      jump = seq[13].find { |inst| Array === inst && inst.first == :branchif }
      jump[1] = :label_bad
      assert_nil RailsFormal::GenBranch.bytecode(seq)
    end
  end

  def test_reject_unsupported_branches
    ["x.nil? ? 0 : x", "x > 2 ? puts(x) : 1", "x > 0 ? @state : x",
     "x == 0 ? 1 : x / 0", "x > 0 ? x / x : 1", "x % -2 == 0 ? 1 : 2", "if x > 0; x; end"].each do |expr|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def f(x); #{expr}; end","unsupported.rb")
      assert_empty scan.proofs
      assert_equal "unknown",scan.units.first["methods"].first["status"]
    end
  end
end
