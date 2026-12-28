require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenMatcherDslTest < Minitest::Test
  SOURCE = <<~'RUBY'
    RSpec::Matchers.define :within_margin do |target, tolerance|
      description { "close to #{target}" }
      match { diff = _1 - target; diff.abs <= tolerance }
      failure_message { |actual| "too far: #{actual}" }
      match_when_negated { |a; distance| distance = a - target; distance.abs > tolerance }
      failure_message_when_negated { "too close" }
    end
    RSpec::Matchers.define :above_limit do |limit|
      match { _1 > limit }
      description { "above #{limit}" }
    end
    RSpec.describe "matcher frames" do
      it { expect(-3).to within_margin(-1,2) }
      it { expect(7).not_to within_margin(3,2) }
      it { expect(0).to above_limit(-2) }
      it { expect(0).not_to above_limit(0) }
    end
  RUBY

  def test_nested_helper_entry_evidence
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","helper_spec.rb"), <<~'SPEC')
        RSpec::Matchers.define :near_bound do |n|
          def delta(x,y)
            x - y
          end
          def inside(x,y)
            delta(x,y) > 0
          end
          def unused(x)
            x + 3
          end
          match { inside(_1,n) }
        end
        RSpec.describe "calls" do
          it { expect(4).to near_bound(2) }
        end
      SPEC
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_helper_call" }
      assert_equal %w[inside delta], events.map { |e| e["method"] }
      assert_equal [11,6], events.map { |e| e["caller_line"] }
      events.each do |e|
        assert_equal "near_bound", e["matcher_name"]
        assert_equal "unknown", e["semantics"]
        assert_equal [4,2], e["arguments"]
        assert_equal doc["units"].first["sha256"], e["sha256"]
        row = doc["units"].first["methods"].find { |m| m["name"] == e["method"] }
        assert_equal row.fetch("iseq_digest"), e.fetch("iseq_digest")
        assert_equal row.fetch("location"), e.fetch("location")
      end
    end
  end

  def test_numbered_locals_hooks_and_negative_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","matcher_spec.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      rows = doc["units"].first["methods"].select { |m| m["kind"] == "matcher_block" }
      assert_equal ["proved"]*3,rows.map { |r| r["status"] },rows.inspect
      assert_equal %w[_1 target tolerance],rows.first["parameters"]
      assert_equal %w[description failure_message failure_message_when_negated],rows.first["unmodeled_hooks"]
      events = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal [0,1,2,2],events.map { |e| e["proof_index"] }.sort
      assert_equal ["proved"]*4,events.map { |e| e["instance_check"] }
      assert_equal ["unknown"]*4,events.map { |e| e["semantics"] }
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_terminal_next_is_modeled
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "matcher_spec.rb"), <<~'RUBY')
        RSpec::Matchers.define :near_limit do |limit|
          match { next _1 > limit }
          match_when_negated { |actual| next actual <= limit }
        end
        RSpec.describe "terminal next" do
          it { expect(3).to near_limit(2) }
          it { expect(2).not_to near_limit(2) }
        end
      RUBY
      out = File.join(dir, "out")
      capture_io { assert_equal 0, RailsFormal::GenAudit.run(["--app", dir, "--runtime", "--out", out]) }
      doc = JSON.parse(File.binread(File.join(out, "audit.json")))
      assert_equal 0, doc.dig("runtime", "exit_code")

      rows = doc["units"].first["methods"].select { |m| m["kind"] == "matcher_block" }
      assert_equal ["proved"] * 2, rows.map { |r| r["status"] }, rows.inspect

      events = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal 2, events.length
      assert_equal ["proved"] * 2, events.map { |e| e["instance_check"] }
      assert_equal ["unknown"] * 2, events.map { |e| e["semantics"] }
      assert_equal "unknown", doc["whole_program"]
    end
  end
  def test_terminal_next_joint
    require_relative "../lib/rails_formal/gen_app"
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"rule_spec.rb"), <<~'SPEC')
        class Scale
          def self.adjust(x) = x + 4
        end
        RSpec::Matchers.define :above do |limit|
          match { next _1 > limit }
        end
        RSpec.describe Scale do
          it { expect(Scale.adjust(-3)).to above(0) }
          it { expect(Scale.adjust(2)).not_to above(6) }
        end
      SPEC
      x = {"op"=>"var","name"=>"x"}
      rule = {"pre"=>{"op"=>"const","value"=>true},
              "body"=>{"op"=>"add","args"=>[x,{"op"=>"const","value"=>4}]}}
      report = RailsFormal::GenApp.analyze(dir,{"Scale.adjust"=>rule},nil,runtime:true,semantics:true)
      assert_equal "proved", report["status"], report["issues"].inspect
      assert_equal 2, report.dig("counts","proved_assertions")
      assert_equal "proved", report.dig("joint","status")
      assert_equal "unknown", report["implementation_equivalence"]
    end
  end

  def test_terminal_next_after_local_assignment
    source = "RSpec::Matchers.define(:sample) { |limit| match { |x| diff = x - limit; next diff <= 0 } }"
    block = Prism.parse(source).value.statements.body.first.block.body.body.first.block
    result = RailsFormal::GenMatcherDsl.terminal_value(block.body)
    assert_equal "diff <= 0", result.slice
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source, "m.rb")
    assert_equal "unknown", scan.units.first.fetch("methods").first.fetch("status")
  end

  def test_terminal_next_boundaries
    ["next", "next x, 1", "next *[x]", "break x", "return x", "next puts(x)", "next x; x > 0"].each do |body|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("RSpec::Matchers.define(:sample) { match { |x| #{body} } }", "m.rb")
      assert_empty scan.proofs, body
    end
  end

  def test_ambiguous_parameters_and_dsl_extensions
    ["match { _2 > 0 }", "match { it > 0 }","match { _1 > 0 }; match { _1 < 1 }",
     "chain(:limit) { |x| @n=x }; match { _1 > 0 }",
     "description { 'a' }; description { 'b' }; match { _1 > 0 }",
     "match { |x; y| y > x }"].each do |body|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("RSpec::Matchers.define(:sample) { #{body} }","m.rb")
      assert_empty scan.proofs,body
    end
  end
  def test_joint_generalization_uses_numbered_predicate
    require_relative "../lib/rails_formal/gen_app"
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"rule_spec.rb"),<<~'RUBY')
        class Scale
          def self.twice(n)
            n + n
          end
        end
        RSpec::Matchers.define :above_limit do |limit|
          match { _1 > limit }
          description { "above #{limit}" }
        end
        RSpec::Matchers.define :inside_band do |center,width|
          match do |actual; offset|
            offset = actual - center
            low = 0 - width
            offset >= low && offset <= width
          end
          failure_message { "outside" }
        end
        RSpec.describe Scale do
          it { expect(Scale.twice(3)).to inside_band(4,2) }
          it { expect(Scale.twice(-2)).not_to inside_band(0,3) }
          it { expect(Scale.twice(3)).to above_limit(4) }
          it { expect(Scale.twice(-2)).not_to above_limit(0) }
        end
      RUBY
      x = {"op"=>"var","name"=>"x"}
      rule = {"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"add","args"=>[x,x]}}
      report = RailsFormal::GenApp.analyze(dir,{"Scale.twice"=>rule},nil,runtime:true,semantics:true)
      assert_equal "proved",report["status"],report["issues"].inspect
      assert_equal 4,report.dig("counts","proved_assertions")
      assert_equal "proved",report.dig("joint","status")
      assert_equal "unknown",report["implementation_equivalence"]
    end
  end
  def test_next_guards_reach_joint_proof
    require_relative "../lib/rails_formal/gen_app"
    Dir.mktmpdir do |dir|
      source = <<~'RUBY'
        class Scale
          def self.twice(n) = n + n
        end
        RSpec::Matchers.define :accepted do |floor,ceiling|
          match do |actual|
            next false if actual < floor
            next true unless actual > ceiling
            actual == 12
          end
        end
        RSpec.describe Scale do
          it { expect(Scale.twice(1)).not_to accepted(3,8) }
          it { expect(Scale.twice(3)).to accepted(3,8) }
          it { expect(Scale.twice(5)).not_to accepted(3,8) }
          it { expect(Scale.twice(6)).to accepted(3,8) }
        end
      RUBY
      File.write(File.join(dir,"guard_spec.rb"),source)
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(source,"guard_spec.rb")
      matcher = scan.proofs.find { |row,*| row["method"] == "matches?" }
      refute_nil matcher
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "proved",matcher.first["status"],matcher.first.inspect
      x = {"op"=>"var","name"=>"x"}
      rule = {"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"add","args"=>[x,x]}}
      report = RailsFormal::GenApp.analyze(dir,{"Scale.twice"=>rule},nil,runtime:true,semantics:true)
      assert_equal "proved",report["status"],report["issues"].inspect
      assert_equal 4,report.dig("counts","proved_assertions")
      assert_equal "proved",report.dig("joint","status")
    end
  end

  def test_mismatched_early_exit_bytecode
    src = 'RSpec::Matchers.define(:guarded) { |n| match { |x| next false if x < n; x > 0 } }'
    altered = src.sub("x < n","x > n")
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"guard.rb",compiled:RubyVM::InstructionSequence.compile(altered))
    refute_empty scan.proofs
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown",scan.proofs.first.first["status"]
    end
  end

  def test_local_substitution_rejects_mutations_and_expansion
    require_relative "../lib/rails_formal/gen_auto_matcher"
    ["n = 2; x > n","x = x + 1; x > n","@tmp = x; x > n",
     "d = external(x); d > n","d = x; " + "d = d + d; "*12 + "d > n"].each do |src|
      node = Prism.parse("RSpec::Matchers.define(:probe) { |n| match { |x| #{src} } }").value.statements.body.first
      loc = node.block.body.body.first.block.location
      assert_nil RailsFormal::GenAutoMatcher.decode(node,:probe,[1],
        [loc.start_line,loc.start_column,loc.end_line,loc.end_column]),src
    end
  end
end
