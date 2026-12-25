# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"
require_relative "../lib/rails_formal/gen_joint"
require_relative "../lib/rails_formal/gen_bytecode"

class GenSemanticsTest < Minitest::Test
  ROOT = File.expand_path("fixtures/gen_extended/semantics", __dir__)
  APP = RailsFormal::GenApp
  X = {"op"=>"var","name"=>"x"}.freeze

  def rule(body = {"op"=>"add","args"=>[X,X]})
    {"pre"=>{"op"=>"const","value"=>true},"body"=>body}
  end

  def test_automatic_matcher_dynamic_dispatch_and_fork
    mapping = %w[double twice total].to_h { |name| ["Operations.#{name}", rule] }
    extra = {"Operations.twice"=>rule({"op"=>"mul","args"=>[X,{"op"=>"const","value"=>2}]})}
    report = APP.analyze(ROOT, mapping, nil, runtime: true, semantics: true, additional: [extra])
    joint = report.fetch("joint")
    assert_equal "proved", report["status"], [report["issues"],joint["diagnostic"]].inspect
    assert_equal 7, report.dig("counts","proved_assertions")
    assert_equal 4, joint["contracts"]
    assert_equal "proved", joint["status"]
    assert_equal "unknown", report["implementation_equivalence"]
    assert_includes joint["lean_source"], "theorem joint_realization"
    assert_includes joint["lean_source"], "theorem join_unique"
    rows = report["groups"].flat_map { |g| g["expectations"] }
    assert_equal 1, rows.count { |r| r["relation"] == "predicate" }
    assert_equal 5, rows.count { |r| r.dig("implementation","kind") == "block" }
    assert_equal 2, rows.count { |r| r.dig("implementation","expression",0) == "fork" }
    assert_equal "unknown", RailsFormal::GenJoint.verify(report,[{"typo"=>rule}])["status"]
    rows.first["actual"] += 1
    refute_equal "proved", RailsFormal::GenJoint.verify(report)["status"]
    rows.first["actual"] -= 1
    rows.each { |r| r["implementation"]["instructions"] = [["arg"],["arg"]] }
    changed = RailsFormal::GenJoint.verify(report)
    assert_equal "unknown", changed["status"]
    assert_includes changed.fetch("diagnostic"), "error"
  end

  def test_joint_revalidates_current_expectations_and_candidate
    mapping = %w[double twice total].to_h { |name| ["Operations.#{name}", rule] }
    report = APP.analyze(ROOT,mapping,nil,runtime:true,semantics:true)
    assert_equal "proved",report.dig("joint","status")
    saved = JSON.generate(report)
    assert_equal "proved",RailsFormal::GenJoint.verify(JSON.parse(saved))["status"]
    changes = [
      ->(g,row) { row["predicate"] = {"op"=>"const","value"=>false} },
      ->(g,row) { row["predicate"] = {"op"=>"const","value"=>true} },
      ->(g,row) { row["positive"] = !row.fetch("positive") },
      ->(g,row) { g["candidate"]["body"] = X },
      ->(g,row) { g["lean_source"] << "\n-- stale"; g["lean_sha256"] = Digest::SHA256.hexdigest(g["lean_source"]) },
      ->(g,row) { g["lean_sha256"] = "0"*64 },
      ->(g,row) { g["target"] = "Other.target" }
    ]
    changes.each_with_index do |change,i|
      altered = JSON.parse(saved)
      group = altered["groups"].find { |g| g["expectations"].any? { |r| r["relation"] == "predicate" } }
      row = group["expectations"].find { |r| r["relation"] == "predicate" }
      change.call(group,row)
      assert_equal "unknown",RailsFormal::GenJoint.verify(altered)["status"],"mutation #{i}"
    end
  end

  def test_agreement_on_examples_does_not_prove_implementation
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"cost_spec.rb"), <<~SPEC)
        class Cost
          def self.compute(n) = n + n
        end
        RSpec.describe Cost do
          it { expect(Cost.compute(0)).to eq(0) }
          it { expect(Cost.compute(2)).to eq(4) }
        end
      SPEC
      # x*x also passes both examples but differs from x+x at x=1.
      square = rule({"op"=>"mul","args"=>[X,X]})
      report = APP.analyze(dir, {"Cost.compute"=>rule}, nil, runtime: true, semantics: true,
                           additional: [{"Cost.compute"=>square}])
      assert_equal "proved", report["groups"].first["status"]
      assert_equal "partial", report["status"]
      assert_equal "unknown", report.dig("joint","status")
      assert_includes report.dig("joint","diagnostic"), "error"
    end
  end

  def test_reject_side_effects_and_dynamic_predicate
    Dir.mktmpdir do |dir|
      path = File.join(dir,"unsupported_spec.rb")
      File.binwrite(path, <<~SPEC)
        class Meter
          def self.read(n)
            a = Thread.new { @state = n }
            b = Thread.new { n }
            a.value + b.value
          end
        end
        RSpec::Matchers.define :external do |n|
          match { |v| v == n.to_s.to_i }
        end
        RSpec.describe Meter do
          it { expect(Meter.read(2)).to eq(4) }
          it { expect(Meter.read(1)).to external(2) }
        end
      SPEC
      rows, issues, stats = RailsFormal::GenRuntime.collect(dir, RailsFormal::Gen01Inventory.scan(dir), semantics: true)
      assert_equal 2, stats["passed"]
      assert_equal 1, rows.size
      refute rows.first.key?("implementation")
      refute_empty issues
    end
    assert_nil RailsFormal::GenBytecode.arithmetic([[:opt_plus, {mid: :+,orig_argc: 1}]], :getlocal_WC_0, 3)
    assert_nil RailsFormal::GenBytecode.arithmetic([[:getlocal_WC_1,3]], :getlocal_WC_0, 3)
  end

  def test_requires_explicit_execution
    assert_raises(ArgumentError) { APP.analyze(ROOT, {}, nil, semantics: true) }
    assert_raises(ArgumentError) { APP.analyze(ROOT, {}, nil, additional: [{}]) }
  end
end
