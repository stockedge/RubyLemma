require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDynamicBuilderTest < Minitest::Test
  def scan(src)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(src,"builders.rb") }
  end

  def test_dormant_templates
    audit = scan(<<~'RUBY')
      def dormant(flag)
        if flag
          name = "gain"
          n = 3
        else
          name = "loss"
          n = -4
        end
        pieces = ["def", name + "(x)", "=", "x", "+", n]
        eval(pieces.join(" "))
      end
      def percent
        args = ["residue", 7]
        class_eval("def %s(x) = x %% %d" % args)
      end
      def fmt
        module_eval(format("def %s(x) = x * %d", "scaled", 8))
      end
    RUBY
    assert_equal %w[gain loss residue scaled],audit.proofs.map { |row| row.first["name"] }
    assert_equal ["unknown"]*3,audit.units.first["dynamic"].map { |r| r["status"] }
    assert_equal ["def gain(x) = x + 3","def loss(x) = x + -4","def residue(x) = x % 7","def scaled(x) = x * 8"].map { |s| Digest::SHA256.hexdigest(s) },
                 audit.units.drop(1).map { |u| u["sha256"] }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal ["proved"]*4,audit.proofs.map { |r| r.first["status"] }
    end
  end

  def test_observed_and_dormant_candidates_are_separate
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","build_spec.rb"),<<~'RUBY')
        def install(flag)
          name = flag ? "first" : "second"
          eval(sprintf("def %s(x) = x * %d", name, 3))
        end
        RSpec.describe "builders" do
          it { install(false); expect(second(4)).to eq(12) }
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      site = report["units"].first["dynamic"].first
      assert_equal [1,2],site["candidates"]
      assert_equal [2],site["observed_candidates"]
      assert_equal "unknown",site["status"]
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_bounds_and_mutation
    long = "a"*33_000
    ['parts=["1"]; parts << "2"; eval(parts.join)',
     'parts=["1"]; eval(parts)', 'eval(["1"].join("a","b"))',
     "eval(['#{long}','#{long}'].join)",
     "eval(format('%s%s','#{long}','#{long}'))"].each do |src|
      assert_equal 1,scan(src).units.size
    end
  end

  def test_no_speculative_execution

    ['format("%09d", 3)','"%d" % "3"','format("%s", "a", "b")','"%s%s" % ["a"]',
     '["a", mystery].join','["a", *rest].join','["a"].join { danger }','["a"].join(1)',
     'format("%s", run!)','obj.format("%s","code")','["a"]&.join','["a"].join(*args)',
     'format("%s", ["a"])','"%x" % 4','"%" % 1'].each do |expr|
      a = scan("eval(#{expr})")
      assert_equal 1,a.units.size,expr
      assert_equal "compiled",a.units.first["status"],expr
    end
  end
end
