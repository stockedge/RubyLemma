# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_nested_matcher_app"

class GenNestedMatcherTest < Minitest::Test
  SOURCE = <<~RUBY
    RSpec::Matchers.define(:example_probe) do |low, high|
      match do |x|
        a, (b, c) = x, [low, high]
        a - b >= c * 2
      end
    end
  RUBY

  def check_source(source = SOURCE, compiled: nil, **options)
    Dir.mktmpdir do |dir|
      RailsFormal::GenNestedMatcher.check(source, dir, compiled: compiled, **options)
    end
  end

  def test_literal_boolean_arms_and_changed_instructions
    source="RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then false elsif v==-309 then true elsif v==991 then a>=n+75 else a>=n end } }"
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [-1000,0,1000].each do |n|
      refute receiver.probe(n).matches?(215)
      assert receiver.probe(n).matches?(-309)
      assert_equal 920 >= n,receiver.probe(n).matches?(991)
      assert_equal 4 >= n,receiver.probe(n).matches?(0)
    end
    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect[0,400]
    ["true ","0    ","1    "].each do |replacement|
      compiled = RubyVM::InstructionSequence.compile(source.sub("false",replacement))
      bad = check_source(source,compiled:compiled)
      assert_equal "unknown",bad["status"]
      assert_includes bad.fetch("diagnostic"),"error"
    end
  end

  def test_literal_boolean_without_assignments
    ["true","false","if v>=n then true else false end","v<n ? false : v>n"].each_with_index do |body,index|
      source = "RSpec::Matchers.define(:plain_flag) { |n| match { |v| #{body} } }"
      result = check_source(source)
      assert_equal "proved",result["status"],[body,result].inspect[0,350]
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1,0,1].each do |x|
        expected = [true,false,x>=0,x>0]
        assert_equal expected.fetch(index),receiver.plain_flag(0).matches?(x)
      end
    end
  end

  def test_saved_literal_booleans_in_dormant_eval
    Dir.mktmpdir do |root|
      marker = File.join(root,"executed")
      code = "RSpec::Matchers.define(:hidden_flag) { |n| match { |v| flag=true ; flag && v>=n } }"
      File.binwrite(File.join(root,"rules.rb"),"File.write(#{marker.dump},'bad'); eval(#{code.dump})")
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |rows|
        assert rows.all? { |(x,n),b| b == (x>=n) }
        [0,1,-1]
      end
      refute File.exist?(marker)
      row = report.fetch("matchers").fetch(0)
      assert_equal "proved",report["status"],row.inspect[0,450]
      assert_equal "proved",row.dig("model_law","status")
      assert_equal "unknown",row["execution"]
      assert_equal "unknown",report["whole_program"]
      refute row.key?("samples")
      refute row.key?("observation_check")
    end
  end

  def test_saved_literal_boolean_runtime_and_mutation
    ["flag=true ; flag && v>=n","flag=false; flag || v>=n",
     "a=v+2; flag=true ; a=a-2; flag && a>=n"].each do |body|
      source = "RSpec::Matchers.define(:saved_flag) { |n| match { |v| #{body} } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1,0,1].product([-1,0,1]).each do |v,n|
        assert_equal v>=n,receiver.saved_flag(n).matches?(v)
      end
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect[0,400]
      other = source.sub(/true |false/) { |b| b=="true " ? "false" : "true " }
      assert_equal "unknown",check_source(source,compiled:RubyVM::InstructionSequence.compile(other))["status"]
    end
  end

  def test_saved_boolean_controls_terminal_literal_arms
    cases = {
      "flag=true ; if flag then v>=n else false end" => ->(v,n) { v>=n },
      "a=v+2; flag=a>=n; a=a-3; if flag then true  else a>n end" => ->(v,n) { v+2>=n },
      "flag=false; if flag then true elsif v<n then false else v==n end" => ->(v,n) { v==n }
    }
    cases.each do |body,expected|
      source = "RSpec::Matchers.define(:flag_choice) { |n| match { |v| #{body} } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      (-3..3).to_a.product([-1,0,1]).each do |v,n|
        assert_equal expected.call(v,n),receiver.flag_choice(n).matches?(v)
      end
      proof = check_source(source)
      assert_equal "proved",proof["status"],[body,proof].inspect[0,650]
      changed = source.sub(/true |false/) { |b| b=="true " ? "false" : "true " }
      refute_equal source,changed
      bad = check_source(source,compiled:RubyVM::InstructionSequence.compile(changed))
      assert_equal "unknown",bad["status"]
      assert_includes bad.fetch("diagnostic"),"error"
    end
  end

  def test_boolean_constants_are_typed
    [true,false].each do |b|
      node = {"op"=>"const","value"=>b}
      assert_equal b.to_s,RailsFormal::GenPredicateBridge.render(node,:bool,[1])
      assert_nil RailsFormal::GenPredicateBridge.render(node,:int,[1])
      [0,1,nil,b.to_s].each do |value|
        assert_nil RailsFormal::GenPredicateBridge.render(node.merge("value"=>value),:bool,[1])
      end
    end
  end

  def test_real_rspec_grid
    result = check_source
    assert_equal "proved",result["status"],result.inspect
    assert_equal "unknown",result["whole_program"]
    obj = Class.new { include RSpec::Matchers; class_eval(SOURCE) }.new
    (-6..6).to_a.product([-2,0,3],[-3,0,2]).each do |x,l,h|
      assert_equal x >= l + 2*h, obj.example_probe(l,h).matches?(x)
    end
  end

  def test_changed_bytecode
    [SOURCE.sub("[low, high]", "[high, low]"),SOURCE.sub(">=", "<=")].each do |other|
      result = check_source(compiled: RubyVM::InstructionSequence.compile(other))
      assert_equal "unknown",result["status"]
      assert_includes result.fetch("diagnostic"), "error"
    end
  end

  def test_source_expectations_nested_context_overrides_match_real_rspec
    Dir.mktmpdir do |root|
      spec = File.join(root,"rule_spec.rb")
      source = SOURCE + <<~RUBY
        RSpec.describe "outer rule" do
          let(:value) { 7 }
          let(:low) { 1 }
          let(:high) { 3 }
          subject { value }

          context "inner override" do
            let(:value) { 6 }
            let(:high) { 2 }

            it { is_expected.to example_probe(low,high) }
            it { expect(value).not_to example_probe(low,3) }
          end
          it { is_expected.to example_probe(low,high) }
        end
      RUBY
      File.binwrite(spec,source)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true,infer_models:true,expectations:true) { [0,1,-1,-2] }
      assert_equal "proved",report["status"],report.inspect
      assert_equal "proved",report.dig("source_expectations","status"),report.inspect
      sites = report.dig("source_expectations","sites")
      assert_equal [true,false,true],sites.map { |site| site["expected"] }
      assert_equal [[6,1,2],[6,1,3],[7,1,3]],sites.map { |site| site["inputs"] }
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_source_expectations_scanner_rejects_cyclic_and_missing_inner_bindings
    require_relative "../lib/rails_formal/gen_source_expectations"
    [
      <<~RUBY,
        RSpec.describe "cyclic" do
          let(:value) { other }
          let(:other) { value }
          subject { value }
          it { is_expected.to example_probe(1,3) }
        end
      RUBY
      <<~RUBY
        RSpec.describe "missing inner" do
          let(:value) { 7 }
          subject { value }
          context "override" do
            let(:value) { missing_value }
            it { is_expected.to example_probe(1,3) }
          end
        end
      RUBY
    ].each do |text|
      scan = RailsFormal::GenSourceExpectations.new
      scan.scan(Prism.parse(text).value,"sample_spec.rb",text)
      result = scan.check([{"name"=>"example_probe","captures"=>[],"status"=>"proved",
                            "law"=>{"status"=>"proved"}}],{},".")
      assert_equal "unknown",result["status"]
      assert_equal "unsupported_expectation",result.dig("sites",0,"reason")
      assert_empty result["proofs"]
    end
  end

  def test_source_expectations_signed_arithmetic_grid
    require_relative "../lib/rails_formal/gen_source_expectations"
    (-5..5).to_a.product((-3..3).to_a).each do |x,y|
      text = "expect((#{x}) / (#{y})).to probe((#{x}) % (#{y}))"
      scan = RailsFormal::GenSourceExpectations.new
      scan.scan(Prism.parse(text).value, "grid_spec.rb", text)
      site = scan.sites.fetch(0)
      if y.zero?
        assert_equal "unsupported_expectation", site["reason"], text
      else
        assert_equal x.divmod(y), site["inputs"], text
      end
    end
    ["(1; 2)", "1.abs", "1 % 0", "1&.+(2)", "2 * " * 100 + "1"].each do |expr|
      text = "expect(#{expr}).to probe(0)"
      scan = RailsFormal::GenSourceExpectations.new
      scan.scan(Prism.parse(text).value, "invalid_spec.rb", text)
      assert_equal "unsupported_expectation", scan.sites.fetch(0)["reason"], text
    end
  end

  def test_source_expectations_arithmetic_certificate
    require_relative "../lib/rails_formal/gen_source_arithmetic"
    arithmetic = RailsFormal::GenSourceArithmetic
    claims = (-5..5).to_a.product([-3,-2,-1,1,2,3]).each_with_index.map do |(x,y),i|
      nodes = Prism.parse("(#{x}) / (#{y}); (#{x}) % (#{y})").value.statements.body
      arithmetic.claim(i,nodes,{},x.divmod(y))
    end
    Dir.mktmpdir do |dir|
      verify = lambda do |text|
        RailsFormal::GenAudit.verify(dir,"arithmetic.lean",arithmetic::PRELUDE + text)
      end
      proof = verify.call(claims.join("\n"))
      assert_equal "proved",proof["status"],proof.inspect
      ["7 / -3", "7 / 0", "7 % 0"].each do |expr|
        nodes = Prism.parse(expr).value.statements.body
        forged = arithmetic.claim(0,nodes,{},[expr == "7 / -3" ? -2 : 0])
        assert_equal "unknown",verify.call(forged)["status"],expr
      end
    end
  end

  def test_source_expectations_replay_scoped_inputs
    require_relative "../lib/rails_formal/gen_source_expectations"
    text = <<~RUBY
      RSpec.describe "signed" do
        let(:n) { 7 }
        subject { -(n * 2 - 1) }
        context "override" do
          let(:n) { 4 }
          it { is_expected.to example_probe(+n / -3, n % -3) }
        end
      end
    RUBY
    scan = RailsFormal::GenSourceExpectations.new
    scan.scan(Prism.parse(text).value,"signed_spec.rb",text)
    assert_equal [-7,-2,-2],scan.sites.first["inputs"]
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenAudit.verify(dir,"signed.lean",scan.arithmetic_source)
      assert_equal "proved",proof["status"],proof.inspect
      scan.sites.first["inputs"][1] = -1
      forged = RailsFormal::GenAudit.verify(dir,"forged.lean",scan.arithmetic_source)
      assert_equal "unknown",forged["status"]
    end
    bad = "expect(1 / 0).to example_probe(2,3)"
    scan.scan(Prism.parse(bad).value,"invalid_spec.rb",bad)
    assert_nil scan.arithmetic_source
  end

  def test_source_expectations_math
    require_relative "../lib/rails_formal/gen_source_expectations"

    cases = [
      ["nested let arithmetic", <<~RUBY, [8,8]],
        RSpec.describe "nested arithmetic" do
          let(:base) { 8 }
          let(:factor) { (base + 4) * 2 }
          subject { factor / 3 }
          it { is_expected.to example_probe(8) }
        end
      RUBY
      ["unary signs and modulo", <<~RUBY, [3,3]],
        RSpec.describe "unary and modulo" do
          let(:value) { -(-11) }
          subject { +(value % 4) - (1 - 1) }
          it { is_expected.to example_probe(3) }
        end
      RUBY
      ["negative floor division", <<~RUBY, [-3,-3]],
        RSpec.describe "negative floor division" do
          let(:numerator) { -7 }
          let(:denominator) { 3 }
          subject { numerator / denominator }
          it { is_expected.to example_probe(-3) }
        end
      RUBY
      ["divide by zero", <<~RUBY, nil],
        RSpec.describe "divide by zero" do
          let(:denominator) { 0 }
          subject { 7 / denominator }
          it { is_expected.to example_probe(1) }
        end
      RUBY
      ["unsupported operator", <<~RUBY, nil],
        RSpec.describe "unsupported operator" do
          let(:value) { 2 ** 3 }
          subject { value }
          it { is_expected.to example_probe(8) }
        end
      RUBY
    ]

    cases.each do |name, text, expected|
      scan = RailsFormal::GenSourceExpectations.new
      scan.scan(Prism.parse(text).value, "sample_spec.rb", text)
      assert_equal 1, scan.sites.size, name
      site = scan.sites.first
      if expected
        assert_equal expected, site["inputs"], name
      else
        assert_equal "unsupported_expectation", site["reason"], name
        assert_equal "unknown", site["status"], name
      end
    end
  end

  def test_source_expectations
    Dir.mktmpdir do |root|
      spec = File.join(root,"rule_spec.rb")
      source = SOURCE + <<~RUBY
        RSpec.describe "rule" do
          it { expect(7).to example_probe(1,3) }
          it { expect(6).not_to example_probe(1,3) }
          it { expect(-3).to_not example_probe(1,0) }
        end
      RUBY
      File.binwrite(spec,source)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true,expectations:true) { [0,1,-1,-2] }
      assert_equal "proved",report["status"],report.inspect
      evidence = report.fetch("source_expectations")
      assert_equal "proved",evidence["status"]
      assert_equal [true,false,false],evidence["sites"].map { |s| s["expected"] }
      assert_equal [7,1,3],evidence["sites"].first["inputs"]
      assert_equal Digest::SHA256.hexdigest(source),evidence["sites"].first["sha256_source"]
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_source_expectations_reject_unresolved
    require_relative "../lib/rails_formal/gen_source_expectations"
    scan = RailsFormal::GenSourceExpectations.new
    text = "expect(1).to probe; expect(x).to probe(1); expect(2).not_to missing(1)"
    scan.scan(Prism.parse(text).value,"sample.rb",text)
    result = scan.check([{"name"=>"probe"},{"name"=>"probe"}],{},".")
    assert_equal "unknown",result["status"]
    assert_equal %w[missing_or_ambiguous_matcher unsupported_expectation missing_or_ambiguous_matcher],
      result["sites"].map { |row| row["reason"] }
    assert_equal [1],result["sites"].first["inputs"]
    assert_empty result["proofs"]
    assert_equal "unknown",RailsFormal::GenSourceExpectations.new.check([],{},".")["status"]
  end

  def test_source_expectations_require_recomputed_inputs
    require_relative "../lib/rails_formal/gen_source_expectations"
    Dir.mktmpdir do |dir|
      text = "expect(7 / -3).to probe(5 + 1)"
      model = <<~LEAN
        def nestedModel (x y : Int) : Option Bool := some (decide (x < y))
        theorem inferredUniversal (x y : Int) :
            nestedModel x y = some (decide (x < y)) := by rfl
      LEAN
      File.binwrite(File.join(dir,"law.lean"),model)
      law = {"status"=>"proved","file"=>"law.lean","sha256"=>Digest::SHA256.hexdigest(model)}
      rows = [{"name"=>"probe","captures"=>["y"],"status"=>"proved","law"=>law}]
      scan = RailsFormal::GenSourceExpectations.new
      scan.scan(Prism.parse(text).value,"test.rb",text)
      verify = -> { scan.check(rows,{0=>model},dir) }
      assert_equal "proved",verify.call["status"]
      scan.sites.first["inputs"][0] = -2
      assert_equal "unknown",verify.call["status"]
      scan.sites.first["inputs"] = [-3,7]
      assert_equal "unknown",verify.call["status"]
      scan.sites.first["inputs"] = [-3,6]
      assert_equal "proved",verify.call["status"]
      scan.sites.first["inputs"] = nil
      assert_equal "unknown",verify.call["status"]
    end
  end

  def test_source_expectations_changed_law
    require_relative "../lib/rails_formal/gen_source_expectations"
    Dir.mktmpdir do |dir|
      text = "expect(1).to probe"
      law = {"status"=>"proved","file"=>"law.lean","sha256"=>Digest::SHA256.hexdigest("original")}
      rows = [{"name"=>"probe","captures"=>[],"status"=>"proved","law"=>law}]
      %w[law_artifact_unavailable law_source_mismatch].each do |reason|
        scan = RailsFormal::GenSourceExpectations.new
        scan.scan(Prism.parse(text).value,"test.rb",text)
        result = scan.check(rows,{0=>"original"},dir)
        assert_equal "unknown",result["status"]
        assert_equal reason,result["proofs"].first["reason"]
        File.binwrite(File.join(dir,"law.lean"),"original changed")
      end
    end
  end

  def test_source_expectations_caught_failure
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root,"rule_spec.rb"),SOURCE + <<~RUBY)
        RSpec.describe "rescued" do
          it do
            expect(6).to example_probe(1,3)
          rescue RSpec::Expectations::ExpectationNotMetError
            nil
          end
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true,infer_models:true,expectations:true) { [0,1,-1,-2] }
      assert_equal 0,report.dig("runtime","exit_code")
      assert_equal "proved",report["matchers"].first.dig("law","status")
      assert_equal "unknown",report.dig("source_expectations","status")
      assert_equal "unknown",report["status"]
    end
  end

  def test_suspended_eval_call_is_not_a_complete_observation
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:bounded) { |n| match { |v| a=v+1; a>=n } }"
      File.binwrite(File.join(root,"suspended_spec.rb"),<<~RUBY)
        eval(#{source.dump})
        RSpec.describe "suspended matcher" do
          it do
            pending = Object.new
            def pending.+(value)
              Fiber.yield(:waiting)
              value
            end
            fiber = Fiber.new { bounded(10).matches?(pending) }
            expect(fiber.resume).to eq(:waiting)
            expect(9).to bounded(10)
            expect(fiber.alive?).to be(true)
          end
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true,infer_models:true) do
        flunk "a suspended call must not yield an inference candidate"
      end
      assert_equal 0,report.dig("runtime","exit_code")
      assert_equal "unknown",report.dig("generalization","status")
      row = report.fetch("matchers").fetch(0)
      assert_equal "incomplete_returns",row.dig("observation_check","reason")
      refute row.key?("samples")
    end
  end

  def test_incomplete_calls_prevent_model_fallback_for_files_and_eval
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:bounded) { |n| match { |v| a=v+1; a>=n } }"
      File.binwrite(File.join(root,"defs.rb"),source.sub("bounded","file_bound"))
      File.binwrite(File.join(root,"mixed_spec.rb"),<<~RUBY)
        require_relative "defs"
        eval(#{source.dump})
        RSpec.describe "partial observations" do
          it do
            expect(8).not_to bounded(10)
            expect(9).to bounded(10)
            expect { bounded(10).matches?(nil) }.to raise_error(NoMethodError)
            expect { file_bound(10).matches?(nil) }.to raise_error(NoMethodError)
            expect(9).to file_bound(10)
          end
        end
      RUBY
      proposals = 0
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true,infer_models:true) do
        proposals += 1
        [1,1,-1]
      end
      assert_equal 0,report.dig("runtime","exit_code")
      assert_equal %w[bounded file_bound],report.fetch("matchers").map { |row| row.fetch("name") }.sort
      assert_equal 0,proposals
      assert_equal "unknown",report["status"]
      assert_equal "unknown",report.dig("generalization","status")
      assert_equal 0,report.dig("generalization","model_only")
      assert_equal 0,report.dig("generalization","observed")
      report["matchers"].each do |row|
        assert_equal "proved",row["status"]
        assert_equal "unknown",row["execution"]
        assert_equal "incomplete_returns",row.dig("observation_check","reason")
        assert_empty row.keys & %w[samples returns model_samples law model_law]
      end
    end
  end

  def test_file_matcher_incomplete_calls_do_not_prove_a_subset
    Dir.mktmpdir do |root|
      definition = "RSpec::Matchers.define(:bounded) { |n| match { |v| a=v+1; a>=n } }"
      File.binwrite(File.join(root,"defs.rb"),[definition,definition.sub("bounded","raises_only"),
        definition.sub("bounded","never_called")].join("\n"))
      File.binwrite(File.join(root,"calls_spec.rb"),<<~RUBY)
        require_relative "defs"
        RSpec.describe "partial returns" do
          it do
            expect(9).to bounded(10)
            expect { bounded(10).matches?(nil) }.to raise_error(NoMethodError)
            expect { raises_only(10).matches?(nil) }.to raise_error(NoMethodError)
          end
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      assert_equal 0,report.dig("runtime","exit_code")
      mixed,failed,unused = report.fetch("matchers")
      assert_equal "unknown",report["status"]
      [mixed,failed].each do |row|
        assert_equal "proved",row["status"]
        assert_equal "unknown",row["execution"]
        assert_equal "unknown",row.dig("observation_check","status")
        assert_equal "incomplete_returns",row.dig("observation_check","reason")
        refute row.key?("samples")
      end
      assert_equal "compiled_only",unused["execution"]
      refute unused.key?("observation_check")
    end
  end

  def test_file_matcher_and_identical_eval_keep_separate_returns
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:bounded) { |n| match { |v| ((n>2 ? n<12 : v>1) && (v<9 ? v>0 : n<5)) && ((v>3 ? v<11 : n>0) && (n<4 ? v<2 : v>5)) } }\n"
      File.binwrite(File.join(root,"defs.rb"),source)
      File.binwrite(File.join(root,"dual_spec.rb"),<<~RUBY)
        require_relative "defs"
        RSpec.describe "separate definitions" do
          it do
            expect(8).to bounded(10)
            eval(#{source.dump},binding,File.expand_path("defs.rb",__dir__),1)
            expect(9).not_to bounded(10)
          end
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      assert_equal 0,report.dig("runtime","exit_code")
      file,dynamic = report.fetch("matchers")
      assert_equal file.fetch("sha256_source"),dynamic.fetch("sha256_source")
      assert_equal [[[8,10],true]],file.fetch("samples")
      assert_equal [[[9,10],false]],dynamic.fetch("samples")
      [file,dynamic].each { |row| assert_equal "proved",row.dig("observation_check","status") }
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_file_matcher_execution
    Dir.mktmpdir do |root|
      bytes = SOURCE.gsub("\n","\r\n")
      %w[active.rb copy.rb].each { |file| File.binwrite(File.join(root,file),bytes) }
      File.binwrite(File.join(root,"file_spec.rb"), <<~RUBY)
        require_relative "active"
        RSpec.describe "file" do
          it { expect(7).to example_probe(1,3) }
          it { expect(6).not_to example_probe(1,3) }
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      active,copy = report.fetch("matchers")
      assert_equal 0,report.dig("runtime","exit_code"),report.inspect
      assert_equal "returned",active["execution"],report.inspect
      assert_equal Digest::SHA256.hexdigest(bytes),active["sha256_source"]
      assert_equal [[[6,1,3],false],[[7,1,3],true]],active.fetch("samples").sort
      assert_equal "proved",active.dig("observation_check","status")
      assert_equal "unknown",copy["execution"]
      refute copy.key?("samples")
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_file_matcher_rejects_changed_bytes_and_eval_filename
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root,"target.rb"),SOURCE)
      File.binwrite(File.join(root,"changed_spec.rb"), <<~'RUBY')
        path = File.expand_path("target.rb",__dir__)
        original = File.binread(path)
        eval(original,binding,path,1)
        File.open(path,"ab") { |f| f.write("# changed\n") }
        require_relative "target"
        RSpec.describe "changed" do
          it { expect(7).to example_probe(1,3) }
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      assert_equal 0,report.dig("runtime","exit_code"),report.inspect
      row = report.fetch("matchers").find { |r| r["path"]=="target.rb" }
      assert_equal "unknown",row["execution"],row.inspect
      refute row.key?("samples")
      refute row.key?("observation_check")
    end
  end

  def test_wide_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { match { |x| i=0; a=0; while i<x; i+=1; a+=3; end; a==1500 } }"
      File.binwrite(File.join(root,"rules.rb"),source)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples,[[499],false]
        assert_includes samples,[[500],true]
        assert_includes samples,[[501],false]
        assert samples.all? { |(x),b| b == (x==500) }
        {"eq"=>[[1,0],[-500]]}
      end
      assert_equal "proved",report["status"],report.inspect
    end
  end

  def test_wide_threshold_scan_windows
    require_relative "../lib/rails_formal/gen_model_samples"
    generator = RailsFormal::GenModelSamples
    [[0,2000,997],[-100000,100000,0],[0,100000,99997],[-100000,0,-99997]].each do |lo,hi,target|
      model = "def nestedModel (x : Int) : Option Bool := some (decide (x = (#{target})))"
      rows = [[[lo],false],[[hi],false]]
      expected = (target-1..target+1).map { |x| [[x],x==target] }
      assert_equal expected,generator.boundary_samples(model,rows,interior:true)
    end
    partial = "def nestedModel (x : Int) : Option Bool := if x = 0 then none else some false"
    assert_nil generator.boundary_samples(partial,[[[-5000],false],[[5000],false]],interior:true)
  end

  def test_isolated_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { match { |x| i=0; a=0; while i<x; i+=1; a+=7; end; a==147 } }"
      File.binwrite(File.join(root,"rules.rb"),source)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples,[[20],false]
        assert_includes samples,[[21],true]
        assert_includes samples,[[22],false]
        assert samples.all? { |(x),b| b == (x==21) }
        {"eq"=>[[1,0],[-21]]}
      end
      assert_equal "proved",report["status"],report.inspect
    end
  end

  def test_isolated_threshold_negative
    require_relative "../lib/rails_formal/gen_model_samples"
    model = "def nestedModel (x y : Int) : Option Bool := some (decide (Or (x-y < 10) (x-y > 14)))"
    rows = [[[2,-40],true],[[2,0],true]]
    edges = RailsFormal::GenModelSamples.boundary_samples(model,rows)
    assert_equal [-13,-12,-8,-7].map { |y| [[2,y],!y.between?(-12,-8)] },edges
  end

  def test_isolated_threshold_limits
    require_relative "../lib/rails_formal/gen_model_samples"
    model = "def nestedModel (x : Int) : Option Bool := some (decide (x = 997))"
    generator = RailsFormal::GenModelSamples
    assert_equal [[[996],false],[[997],true],[[998],false]],
      generator.boundary_samples(model,[[[0],false],[[1000],false]])
    assert_nil generator.boundary_samples(model,[[[0],false],[[997],false]])
    assert_empty generator.boundary_samples(model,[[[0],false],[[2000],false]])
  end

  def test_dynamic_loop_threshold_probes
    require_relative "../lib/rails_formal/gen_model_samples"
    generator = RailsFormal::GenModelSamples
    model = "def nestedModel (x y : Int) : Option Bool := some (decide (x - y >= 17))"
    samples = [[[-2,-100],true],[[-2,0],false]]
    assert_equal [[[-2,-19],true],[[-2,-18],false]],generator.boundary_samples(model,samples)
    assert_nil generator.boundary_samples(model,[[[-2,-100],false],[[-2,0],true]])
    assert_empty generator.boundary_samples(model,[[[-2,-100],true],[[1,0],false]])
    assert_empty generator.boundary_samples(model,Array.new(48,samples).flatten(1))
  end

  def test_dynamic_loop_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { match { |x| i=0; a=0; while i<x; i+=1; a+=7; end; a>=147 } }"
      File.binwrite(File.join(root,"rules.rb"),source)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples,[[20],false]
        assert_includes samples,[[21],true]
        assert samples.all? { |(x),b| b == (x>=21) }
        [-21,1]
      end
      assert_equal "proved",report["status"],report.inspect
    end
  end

  def test_loop_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { match { |x| k=0; i=0; while i<5; k+=2500; i+=1; end; x>=k } }"
      File.binwrite(File.join(root,"unused.rb"),"raise 'unused'; eval(#{source.dump})")
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples,[[12499],false]
        assert_includes samples,[[12500],true]
        assert samples.all? { |(x),b| b == (x>=12500) }
        [-12500,1]
      end
      assert_equal "proved",report["status"],report.inspect
    end
  end

  def test_loop_threshold_differential
    require_relative "../lib/rails_formal/gen_model_samples"
    generator = RailsFormal::GenModelSamples
    ["while i<5","until i>=5","while i<=4","until i==5"].each do |guard|
      [0,3,5,6].each do |start|
        next if start>5 && guard=="until i==5"
        predicate = eval("proc { |x| i=#{start}; k=20; #{guard}; k+=i*107; i+=1; end; x>=k }")
        seq = RubyVM::InstructionSequence.of(predicate).to_a
        root = 20 + (start...5).sum { |i| i*107 }
        assert_includes generator.axis_boundaries(seq,0,0),root
        refute predicate.call(root-1)
        assert predicate.call(root)
      end
    end
    stuck = RubyVM::InstructionSequence.of(proc { |x| i=0; while i<1; i+=0; end; x>=42 }).to_a
    assert_empty generator.axis_boundaries(stuck,0,0)
  end

  def test_branch_threshold_short_circuit
    require_relative "../lib/rails_formal/gen_model_samples"
    random = Random.new(416)
    32.times do
      a,b = random.rand(11..99),random.rand(12..98)
      predicate = eval("proc { |x| x < 0-#{a}*101 || x >= #{b}*103 }")
      body = RubyVM::InstructionSequence.of(predicate).to_a
      roots = RailsFormal::GenModelSamples.axis_boundaries(body,0,0)
      assert_equal [-a*101,b*103],roots.sort
      roots.each { |r| refute_equal predicate.call(r-1),predicate.call(r+1) }
    end
  end

  def test_branch_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { match { |x| if x>=0; k=125*100; else; k=0-77*100; end; x>=k } }"
      File.binwrite(File.join(root,"rules.rb"),source)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples,[[12499],false]
        assert_includes samples,[[12500],true]
        assert_includes samples,[[-7701],false]
        assert_includes samples,[[-7700],true]
        assert samples.all? { |(x),b| b == (x>=12500 || x.between?(-7700,-1)) }
        {"or"=>[[-12500,1],{"and"=>[[7700,1],[-1,-1]]}]}
      end
      assert_equal "proved",report["status"],report.inspect
    end
  end

  def test_computed_threshold_differential
    require_relative "../lib/rails_formal/gen_model_samples"
    random = Random.new(415)
    40.times do
      a,b,c = Array.new(3) { random.rand(1..15) }
      body = "proc { |n,m| proc { |x| k=#{b}*123; k-=#{c}; x*#{a}+k >= n*2-m*3 } }"
      maker = eval(body)
      seq = RubyVM::InstructionSequence.of(maker.call(0,0)).to_a
      3.times do |axis|
        root = RailsFormal::GenModelSamples.axis_boundary(seq,2,axis)
        outcomes = [root-1,root,root+1].map do |value|
          x,n,m = [0,0,0].tap { |v| v[axis] = value }
          maker.call(n,m).call(x)
        end
        assert_equal [false,true],outcomes.uniq.sort_by { |v| v ? 1 : 0 }
      end
    end
    nonlinear = RubyVM::InstructionSequence.of(proc { |x| x*x>=123 }).to_a
    assert_nil RailsFormal::GenModelSamples.axis_boundary(nonlinear,0,0)
  end

  def test_computed_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { |n| match { |v| k=125*100; k-=7; a=3*v+k; a>=n } }"
      File.binwrite(File.join(root,"unused.rb"),"raise 'unused'; eval(#{source.dump})")
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples,[[-4165,0],false]
        assert_includes samples,[[-4164,0],true]
        assert_includes samples,[[0,12493],true]
        assert_includes samples,[[0,12494],false]
        assert samples.all? { |(x,n),b| b == (3*x>=n-12493) }
        [12493,3,-1]
      end
      assert_equal "proved",report["status"],report.inspect
      assert_equal "unknown",report["matchers"].first["execution"]
    end
  end

  def test_model_inference_threshold_budget
    require_relative "../lib/rails_formal/gen_model_samples"
    generator = RailsFormal::GenModelSamples
    hints = (100..115).to_a
    points = generator.inputs(6,hints)
    assert_equal 96,points.size
    assert_equal points.uniq,points
    assert_equal points,generator.inputs(6,hints)
    assert_includes points,[0,0,0,0,0,-101]
    assert_includes points,[101,0,0,0,0,0]
    assert_equal 49,generator.inputs(2,[]).size
  end

  def test_model_inference_threshold
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { |n| match { |x| a=x+12500; a>=n } }"
      File.binwrite(File.join(root,"rules.rb"),"raise 'unused'; eval(#{source.dump})")
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_includes samples, [[-12501,0],false]
        assert_includes samples, [[-12500,0],true]
        assert_includes samples, [[0,12501],false]
        assert_includes samples, [[0,12500],true]
        assert_operator samples.size,:<=,96
        assert_equal samples.uniq,samples
        assert samples.all? { |(x,n),value| value == (x>=n-12500) }
        [12500,1,-1]
      end
      assert_equal "proved",report["status"],report.inspect
      assert_equal "unknown",report["matchers"].first["execution"]
    end
  end

  def test_model_inference_never_runs_application
    Dir.mktmpdir do |root|
      source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+2; a>=n } }"
      marker = File.join(root,"executed")
      File.binwrite(File.join(root,"rules.rb"),"File.write(#{marker.dump},'bad'); eval(#{source.dump})")
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) do |samples|
        assert_operator samples.size,:>,10
        assert samples.all? { |(x,n),b| b == (x+2>=n) }
        [2,1,-1]
      end
      refute File.exist?(marker)
      row = report.fetch("matchers").first
      assert_equal "proved",report["status"],report.inspect
      assert_equal "unknown",row["execution"]
      assert_equal "unknown",report["whole_program"]
      refute row.key?("samples")
      refute row.key?("observation_check")
      assert_equal "proved",row.dig("model_law","instances","status")
      assert_equal "proved",row.dig("model_law","status")
    end
  end

  def test_model_inference_rejects_wrong_law
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root,"rules.rb"),SOURCE)
      report = RailsFormal::GenNestedMatcherApp.check(root,root,infer_models:true) { [1,0,0,0] }
      assert_equal "unknown",report["status"]
      assert_equal "unknown",report["matchers"].first.dig("model_law","status")
    end
  end

  def test_model_inference_mixed_coverage
    Dir.mktmpdir do |root|
      hidden = SOURCE.sub("example_probe","hidden_probe")
      File.binwrite(File.join(root,"unused.rb"),"raise 'never run'\neval(#{hidden.dump})")
      File.binwrite(File.join(root,"used_spec.rb"),SOURCE + <<~RUBY)
        RSpec.describe "visible" do
          it { expect(7).to example_probe(1,3) }
          it { expect(6).not_to example_probe(1,3) }
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true,infer_models:true) do |examples|
        examples.size == 2 ? [0,1,-1,-2] : [1,0,0,0]
      end
      assert_equal "unknown",report["status"]
      assert_equal "unknown",report.dig("generalization","status")
      assert_equal 1,report.dig("generalization","observed")
      assert_equal 1,report.dig("generalization","model_only")
      unseen,used = report.fetch("matchers")
      assert_equal "proved",used.dig("law","status")
      refute used.key?("model_samples")
      assert_equal "unknown",unseen.dig("model_law","status")
      refute unseen.key?("samples")
    end
  end

  def test_eval_execution
    Dir.mktmpdir do |root|
      used = SOURCE + SOURCE.sub("example_probe","unused_probe")
      other = SOURCE.sub("example_probe","other_probe")
      File.binwrite(File.join(root,"branch_spec.rb"), <<~RUBY)
        eval(RUBY_VERSION ? #{used.dump} : #{other.dump})
        RSpec.describe "dynamic" do
          it { expect(7).to example_probe(1,3) }
          it { expect(6).not_to example_probe(1,3) }
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      assert_equal 0,report.dig("runtime","exit_code"),report.inspect
      assert_equal %w[returned compiled_only unknown], report["matchers"].map { |r| r["execution"] },report.inspect
      row = report["matchers"].first
      assert_equal [[[6,1,3],false],[[7,1,3],true]], row["samples"]&.sort
      assert_equal "proved",row.dig("observation_check","status"),row.inspect
      assert_nil report["matchers"][1]["observation_check"]
      assert_nil report["matchers"][2]["observation_check"]
      assert_equal [false,true],report["matchers"].first["returns"].sort_by(&:to_s)
      assert_equal "unknown",report["whole_program"]
    end
  end

  def test_inference_requires_verified_samples
    require_relative "../lib/rails_formal/gen_nested_law"
    assert_raises(ArgumentError) { RailsFormal::GenNestedMatcherApp.check(".", ".", infer: true) }
    [[], [{}], [{"samples"=>[[[1],true]],"observation_check"=>{"status"=>"unknown"}}]].each do |rows|
      assert_equal "unknown", RailsFormal::GenNestedLaw.infer(rows, {}, ".")
    end
  end

  def test_refinement_preserves_runtime_samples
    require_relative "../lib/rails_formal/gen_nested_law"
    Dir.mktmpdir do |dir|
      text = RailsFormal::GenNestedMatcher.certificate(SOURCE,nil)
      samples = [[[7,1,3],true], [[6,1,3],false]].freeze
      prompts = []
      result = RailsFormal::GenNestedLaw.refine(text,samples,3,dir,0) do |rows|
        prompts << rows
        prompts.one? ? [-7,1,0,0] : [0,1,-1,-2]
      end
      assert_equal "proved", result["status"], result.inspect
      assert_equal 1, result["history"].size
      first = result["history"].first
      assert_equal "unknown", first["status"]
      evidence = first.fetch("counterexample")
      assert_equal "proved", evidence["status"]
      assert_equal [samples,samples + [evidence.values_at("inputs","actual")]], prompts
      refute_equal first["file"], result["file"]
    end
  end

  def test_nested_branch_boundaries
    source = SOURCE.sub("a - b >= c * 2","(a >= b && a <= c) || (a < 0 && b == c)")
    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect

    leaf = [[:putobject_INT2FIX_0_],[:putobject_INT2FIX_1_],[:opt_lt,{mid: :<,flag:16,orig_argc:1}]]
    first = [[:dup],[:branchunless,:label_16],[:pop]]
    second = [[:dup],[:branchif,:label_25],[:pop]]
    [
      leaf + first + leaf + second + leaf + [:label_16,:label_25],
      leaf + first + leaf + [:label_16,:label_16],
      leaf + first + leaf + [:label_16] + first + leaf + [:label_16],
      leaf + first + [:label_16] + second + leaf + [:label_25]
    ].each do |ops|
      assert_raises(ArgumentError) { RailsFormal::GenNestedMatcher.tail_groups(ops,1) }
    end
  end

  def test_invalid_terminal_targets
    leaf = [[:putobject_INT2FIX_0_],[:putobject_INT2FIX_1_],[:opt_lt,{mid: :<,flag:16,orig_argc:1}]]
    start = leaf + [[:branchunless,:label_20]] + leaf
    [[:label_20], [[:leave],:label_21], [[:leave],:label_20,:label_20]].each do |join|
      assert_raises(ArgumentError) { RailsFormal::GenNestedMatcher.terminal_tree(start + join + leaf,1) }
    end
  end

  def test_integer_stores_without_destructuring
    source = SOURCE.sub("a, (b, c) = x, [low, high]", "score = x; score -= low; limit = high; limit *= 2")
                   .sub("a - b >= c * 2","score >= limit")
    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    Dir.mktmpdir do |dir|
      checks = <<~LEAN
        open NestedAssign
        example : intRun [] [.lit 1, .lit 2] [] = none := by rfl
        example : intRun [none] [.read 0] [] = none := by rfl
        example : intRun [] [.lit 1, .sub] [] = none := by rfl
        example : updateInts [(1,[.lit 1])] [none] = none := by rfl
        example : updateInts [(0,[.lit 2]),(0,[.read 0,.lit 5,.sub])] [none] =
          some [some (.atom (-3))] := by rfl
      LEAN
      audit = RailsFormal::GenAudit.verify(dir,"updates.lean",text+"\n"+checks)
      assert_equal "proved",audit["status"],audit.inspect
    end
  end

  def test_saved_comparison_uses_earlier_integer_version
    source = SOURCE.sub("a - b >= c * 2","before = a >= b; a += c; before && a >= b")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    assert_includes text,"theorem nestedUpdatesValid"
    Dir.mktmpdir do |dir|
      checks = <<~LEAN
        example : nestedModel 1 2 3 = some false := by decide
        example : nestedModel 3 2 (-2) = some false := by decide
        example : nestedModel 3 2 (-1) = some true := by decide
      LEAN
      result = RailsFormal::GenAudit.verify(dir,"snapshot.lean",text+"\n"+checks)
      assert_equal "proved",result["status"],result.inspect
    end
  end

  def test_scaled_counterexample_for_polynomial_fit
    require_relative "../lib/rails_formal/gen_nested_law"
    source = SOURCE.sub("a - b >= c * 2","left = a < b; a -= c; right = a > 0; left || right")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    samples = [[-2,-1],[0,1],[2,0],[1,3],[-3,2],[2,2]].flat_map do |l,h|
      [l-1,l,l+1,h-1,h,h+1].uniq.map { |x| [[x,l,h],!x.between?(l,h)] }
    end
    fit = {"ge"=>[[1,0,0],[-1,0,1],[-1,0,2],[1,1,2],[1,1],[-1,2],[-1]]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.check(text,samples,3,fit,dir,0)
      assert_equal "unknown",result["status"]
      assert_equal "proved",result.dig("instances","status")
      witness = result.fetch("counterexample")
      assert_equal "proved",witness["status"],witness.inspect
      x,l,h = witness.fetch("inputs")
      assert_equal !x.between?(l,h),witness["actual"]
      refute_equal witness["actual"], (x-l)*(x-h)+l-h-1 >= 0
    end
  end

  def test_join_state_before_overwrite
    source = SOURCE.sub("a - b >= c * 2","if a < 0; a += b; else; a -= b; end; a = c; a >= b")
    assert_equal "proved",check_source(source)["status"]
    other = RubyVM::InstructionSequence.compile(source.sub("a -= b","a += b"))
    assert_equal "unknown",check_source(source,compiled:other)["status"]
  end

  def test_forward_graph_rejects_misplaced_targets
    source = SOURCE.sub("a - b >= c * 2","if a < b; a += c; end; if a > c; a -= b; end; a >= 0")
    assert_equal "proved",check_source(source)["status"]
    [0,1].each do |index|
      compiled = RubyVM::InstructionSequence.compile(source).to_a
      seq = compiled
      2.times { seq = seq[13].find { |op| Array === op && op.first == :send && Array === op[2] }[2] }
      jumps = seq[13].select { |op| Array === op && op.first == :branchunless }
      assert_equal 2,jumps.size
      jumps[index][1] = jumps[1-index][1]
      assert_equal "unknown",check_source(source,compiled:compiled)["status"]
    end
  end

  def test_counted_loop_requires_exact_back_edge_and_exit
    source = SOURCE.sub("a - b >= c * 2","i = 4; while i > 0; a -= b; i -= 2; end; a >= c")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    assert_equal 3,text.scan(/theorem nestedLoopGuard/).size
    assert_equal "proved",check_source(source)["status"]
    sequence = RubyVM::InstructionSequence.compile(source).to_a
    seq = sequence
    2.times { seq = seq[13].find { |op| Array === op && op.first == :send && Array === op[2] }[2] }
    back = seq[13].find { |op| Array === op && op.first == :branchif }
    back[1] = seq[13].grep(Symbol).select { |label| label.to_s.start_with?("label_") }.last
    assert_equal "unknown",check_source(source,compiled:sequence)["status"]
  end

  def test_rspec_post_test_boundary
    ["while i < 3","until i >= 5"].each_with_index do |condition,index|
      source = SOURCE.sub("a - b >= c * 2","i = 3; begin; a += b; i += 1; end #{condition}; a >= c")
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-3,0,2].product([-2,0,2],[-1,0,1]).each do |x,step,offset|
        limit = x + (index+1)*step + offset
        assert_equal offset <= 0,receiver.example_probe(step,limit).matches?(x)
      end
    end
  end

  def test_post_test_loop
    while_source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 3; begin; a += b; i += 1; end while i < 3; a >= c"
    )
    assert_equal "proved", check_source(while_source)["status"]

    until_source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 3; begin; a += b; i += 1; end until i >= 5; a >= c"
    )
    assert_equal "proved", check_source(until_source)["status"]

    [while_source, until_source].each_with_index do |source,i|
      generated = RailsFormal::GenNestedMatcher.certificate(source, nil)
      assert_equal i+1,generated.scan(/theorem nestedLoopGuard/).size
      lean_text = generated + <<~LEAN

        example : nestedModel 1 2 3 = some true := by decide
        example : nestedModel 1 2 5 = some #{i == 1} := by decide
      LEAN
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.verify(dir, "post.lean", lean_text)
        assert_equal "proved",result["status"],result.inspect
      end
    end

    compiled = RubyVM::InstructionSequence.compile(while_source).to_a
    seq = compiled
    2.times { seq = seq[13].find { |op| Array === op && op.first == :send && Array === op[2] }[2] }
    jumps = seq[13].select { |op| Array === op && op.first == :jump }
    jumps.first[1] = jumps.last[1]
    assert_equal "unknown", check_source(while_source,compiled:compiled)["status"]
    assert_equal "unknown", check_source(while_source.sub("i += 1","i -= 1"))["status"]
  end

  def test_counter_exit_and_insufficient_fuel
    source = SOURCE.sub("a, (b, c) = x, [low, high]","cursor = x + 2; limit = low - 3")
                   .sub("a - b >= c * 2","until cursor >= limit; cursor += 1; end; cursor >= high")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    checks = <<~LEAN
      example : counterResult (-99999) 5 4 = some 2 := by rw [nestedCounterExit]; decide
      example : NestedAssign.countRun (counterKeep 0 8 0) (counterStep 0 8 0) 2 2 = none := by decide
      example : NestedAssign.countRun (counterKeep 0 8 0) (counterStep 0 8 0) 3 2 = some 5 := by decide
    LEAN
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir,"counter.lean",text+"\n"+checks)
      assert_equal "proved",result["status"],result.inspect
    end
    changed = RubyVM::InstructionSequence.compile(source.sub(">= limit",">  limit"))
    assert_equal "unknown",check_source(source,compiled:changed)["status"]
    assert_equal "unknown",check_source(source.sub("+=","-="))["status"]
  end

  def test_pair_exit_and_insufficient_fuel
    source = SOURCE.sub("a, (b, c) = x, [low, high]","i = x + 2; total = high - 1")
                   .sub("a - b >= c * 2","while i < low; i += 1; total -= 3; end; total >= i")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    checks = <<~LEAN
      example : pairResult (-2) 100000 4 = some (100000, -299997) := by rw [nestedPairExit]; decide
      example : NestedAssign.pairRun (pairKeep 0 5 4) (pairStep 0 5 4) 2 2 3 = none := by decide
      example : NestedAssign.pairRun (pairKeep 0 5 4) (pairStep 0 5 4) 3 2 3 = some (5, -6) := by decide
    LEAN
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir,"pair.lean",text+"\n"+checks)
      assert_equal "proved",result["status"],result.inspect
    end
    assert_equal "unknown",check_source(source.sub("i += 1","i -= 1"))["status"]
  end

  def test_series_inferred_candidates_with_bounds
    require_relative "../lib/rails_formal/gen_nested_law"
    # OpenCode Go candidates for summation before and after the cursor update.
    cases = {
      "while i < lo; a += i; i += 1; end" =>
        {"or"=>[[0,1,0],{"and"=>[[-2,0,1],{"ge"=>[[2,0],[1,1,1],[-1,1]]}]}]},
      "until i >= lo; i += 1; a += i; end" =>
        {"or"=>[{"ge"=>[[1,0]]},{"and"=>[{"ge"=>[[-1],[1,1]]},{"ge"=>[[1,1,1],[1,1],[2,0]]}]}]},
      "while i < lo; a += i + 2; i += 1; end" =>
        {"or"=>[{"ge"=>[[1,0]]},{"and"=>[{"ge"=>[[1,1]]},{"ge"=>[[2,0],[1,1,1],[3,1]]}]}]},
      "until i >= lo; i += 1; a += i - 3; end" =>
        {"or"=>[
          {"and"=>[{"ge"=>[[1,1]]},{"ge"=>[[2,0],[1,1,1],[-5,1]]}]},
          {"and"=>[{"ge"=>[[-1,1],[-1]]},{"ge"=>[[1,0]]}]}
        ]}
    }
    cases.each do |body,law|
      matcher = "RSpec::Matchers.define(:probe) { |lo| match { |v| a = v; i = 0; #{body}; a >= 0 } }"
      text = RailsFormal::GenNestedMatcher.certificate(matcher,nil,invariant_steps: :series)
      prop = RailsFormal::GenNestedLaw.predicate(law,%w[x0 x1])
      text+=<<~LEAN
        theorem candidateSeries (x0 x1 : Int) :
            nestedModel x0 x1 = some (decide #{prop}) := by
          rw [nestedMatcherTranslation]
          apply congrArg some
          apply Bool.eq_iff_iff.mpr
          have zeroSquare : x1 = 0 -> x1 * x1 = 0 := by intro h; rw [h, Int.zero_mul]
          have bounds := NestedAssign.seriesBounds x1
          simp <;> omega
      LEAN
      Dir.mktmpdir do |dir|
        r = RailsFormal::GenAudit.verify(dir,"series.lean",text)
        assert_equal "proved",r["status"],r.inspect
      end
    end
  end

  def test_series_nonzero_start_and_boundary_law
    require_relative "../lib/rails_formal/gen_nested_law"
    source = SOURCE.sub("a - b >= c * 2","i = c; while i > b; a += i; i -= 1; end; a >= c")
    result = check_source(source,invariant_steps: :series)
    assert_equal "proved",result["status"],result.inspect
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [-8,0,3].repeated_permutation(2) do |low,high|
      sum = (low+1..high).sum
      [-1,0].each do |offset|
        assert_equal offset >= 0,receiver.example_probe(low,high).matches?(high-sum+offset)
      end
    end
    source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += i; i += 1; end; a >= c")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil,invariant_steps: :series)
    samples = [[[-3,3,0],true],[[-4,3,0],false],[[0,-4,1],false],[[1,0,1],true]]
    law = {"or"=>[
      {"and"=>[[0,0,-1,0],[0,1,0,-1]]},
      {"and"=>[[-1,0,1,0],{"ge"=>[[2,0],[1,1,1],[-1,1],[-2,2]]}]}
    ]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.check(text,samples,3,law,dir,0)
      assert_equal "proved",result["status"],result.inspect
      assert_equal "proved",result.dig("instances","status")
    end
  end

  def test_square_sum_inferred_candidates
    require_relative "../lib/rails_formal/gen_nested_law"
    [
      "while i < lo; a += i * i; i += 1; end",
      "until i >= lo; i += 1; a += i * i; end"
    ].each_with_index do |body,index|
      matcher = "RSpec::Matchers.define(:probe) { |lo| match { |v| a = v; i = 0; #{body}; a >= 0 } }"
      cube = {"ge"=>[[6,0],[2,1,1,1],[index.zero? ? -3 : 3,1,1],[1,1]]}
      branch = index.zero? ? cube : {"and"=>[{"ge"=>[[1,1]]},cube]}
      law = {"or"=>[{"ge"=>[[1,0]]},branch]}
      prop = RailsFormal::GenNestedLaw.predicate(law,%w[x0 x1])
      text = RailsFormal::GenNestedMatcher.certificate(matcher,nil,invariant_steps: :quadratic)
      text += <<~LEAN
        theorem candidateSquareSum (x0 x1 : Int) :
            nestedModel x0 x1 = some (decide #{prop}) := by
          rw [nestedMatcherTranslation]
          apply congrArg some
          apply Bool.eq_iff_iff.mpr
          simp [NestedAssign.sixSum]
          have facts := NestedAssign.squareSumFacts x1
          omega
      LEAN
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.verify(dir,"square.lean",text)
        assert_equal "proved",result["status"],result.inspect
      end
    end
  end

  def test_inferred_cube_sum_candidates
    require_relative "../lib/rails_formal/gen_nested_law"
    [
      "while i < lo; a += i * i * i; i += 1; end",
      "until i >= lo; i += 1; a += i * i * i; end"
    ].each_with_index do |body,index|
      matcher = "RSpec::Matchers.define(:probe) { |lo| match { |v| a = v; i = 0; #{body}; a >= 0 } }"
      quartic = {"ge"=>[[4,0],[1,1,1,1,1],[index.zero? ? -2 : 2,1,1,1],[1,1,1]]}
      law = if index.zero?
        {"or"=>[{"and"=>[[0,1,0],[0,0,-1]]},{"and"=>[[0,0,1],quartic]}]}
      else
        {"or"=>[{"and"=>[{"ge"=>[[1,1]]},quartic]},{"and"=>[{"ge"=>[[-1],[-1,1]]},{"ge"=>[[1,0]]}]}]}
      end
      prop = RailsFormal::GenNestedLaw.predicate(law,%w[x0 x1])
      text = RailsFormal::GenNestedMatcher.certificate(matcher,nil,invariant_steps: :polynomial)
      text += <<~LEAN
        theorem candidateCubeSum (x0 x1 : Int) :
            nestedModel x0 x1 = some (decide #{prop}) := by
          rw [nestedMatcherTranslation]
          apply congrArg some
          apply Bool.eq_iff_iff.mpr
          by_cases hz : x1 = 0
          · subst x1; simp <;> omega
          simp [Int.pow_succ]
          omega
      LEAN
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.verify(dir,"cube.lean",text)
        assert_equal "proved",result["status"],result.inspect
      end
    end
  end

  def test_mixed_power_guards
    [
      ["k=n**2-1; k>=0 && x**k>=1", ->(n){ n*n-1 if n*n-1>=0 }],
      ["n**2>=1 && x**(n*n-1)>=1", ->(n){ n*n-1 if n*n>=1 }]
    ].each do |body,oracle|
      source = "RSpec::Matchers.define(:probe) { |n| match { |x| #{body} } }"
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      (-2..3).to_a.repeated_permutation(2) do |x,n|
        exponent = oracle.call(n)
        expected = !exponent.nil? && Array.new(exponent,x).reduce(1,:*) >= 1
        assert_equal expected,receiver.probe(n).matches?(x)
      end
    end
    unsafe = "RSpec::Matchers.define(:probe) { |n| match { |x| k=n**2-2; n**2>=1 && x**k>=1 } }"
    assert_equal "unknown",check_source(unsafe)["status"]
    early = unsafe.sub("k=n**2-2; n**2>=1 && x**k>=1","k=x**n; n>=0 && k>=1")
    assert_equal "unknown",check_source(early)["status"]
  end

  def test_stored_exponents
    [
      ["k=n+1; k>=0 && x**k>=1", ->(n){ n+1 if n>=-1 }],
      ["k=n; saved=k; k-=2; k>=0 && x**saved>=1", ->(n){ n if n>=2 }],
      ["k=n+1; k==2 && x**k>=1", ->(n){ 2 if n==1 }]
    ].each do |body,oracle|
      source = "RSpec::Matchers.define(:probe) { |n| match { |x| #{body} } }"
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      (-2..3).to_a.repeated_permutation(2) do |x,n|
        exponent = oracle.call(n)
        expected = !exponent.nil? && Array.new(exponent,x).reduce(1,:*) >= 1
        assert_equal expected,receiver.probe(n).matches?(x)
      end
    end
    unsafe = "RSpec::Matchers.define(:probe) { |n| match { |x| k=n; saved=k; k-=2; saved>=0 && x**k>=1 } }"
    assert_equal "unknown",check_source(unsafe)["status"]
  end

  def test_stored_exponents_laws
    require_relative "../lib/rails_formal/gen_nested_law"
    ["k=n+1; k==2","k=2*n; k-=1; k==3"].each_with_index do |guard,index|
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| #{guard} && x**k>=low } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      n = index+1
      law = {"and"=>[{"eq"=>[[1,1],[-n]]},{"ge"=>[[1]+[0]*(n+1),[-1,2]]}]}
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenNestedLaw.check(text,[[[-2,n,0],index.zero?],[[1,0,0],false]],3,law,dir,index)
        assert_equal "proved",result.dig("instances","status")
        assert_equal "proved",result["status"],result.inspect
      end
    end
  end

  def test_computed_exponents_product_signs
    ["n >= 0 && m >= 0", "n <= 0 && m <= 0"].each_with_index do |guard,index|
      source = "RSpec::Matchers.define(:probe) { |n,m| match { |x| #{guard} && x ** (n * m) >= 1 } }"
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-2,-1,0,1,3].repeated_permutation(3) do |x,n,m|
        active = index.zero? ? [n,m].min >= 0 : [n,m].max <= 0
        expected = active && Array.new(n*m,x).reduce(1,:*) >= 1
        assert_equal expected,receiver.probe(n,m).matches?(x)
      end
    end
    mixed = "RSpec::Matchers.define(:probe) { |n,m| match { |x| n >= 0 && m <= 0 && x ** (n * m) >= 1 } }"
    assert_equal "unknown",check_source(mixed)["status"]
  end

  def test_computed_exponents_laws
    require_relative "../lib/rails_formal/gen_nested_law"
    ["n + 1","2 * n - 1"].each_with_index do |expr,index|
      n = index+1
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| n == #{n} && x ** (#{expr}) >= low } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      law = {"and"=>[{"eq"=>[[1,1],[-n]]},{"ge"=>[[1]+[0]*(n+1),[-1,2]]}]}
      samples = [[[-2,n,0],index.zero?],[[0,-1,0],false],[[1,n,1],true]]
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenNestedLaw.check(text,samples,3,law,dir,index)
        assert_equal "proved",result["status"],result.inspect
        assert_equal "proved",result.dig("instances","status")
      end
    end
  end

  def test_computed_exponents
    [
      ["n >= -1 && x ** (n + 1) >= low", 0],
      ["n < 1 || x ** (2 * n - 2) >= low", 1]
    ].each do |body, guard_index|
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| #{body} } }"
      result = check_source(source)
      assert_equal "proved", result["status"], result.inspect

      altered = source.sub("n + 1","n - 1").sub("2 * n - 2","2 * n + 2")
      compiled = RubyVM::InstructionSequence.compile(altered)
      assert_equal "unknown",check_source(source,compiled:compiled)["status"]
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-3, -1, 0, 2].product((-2..5).to_a, [-1, 0, 1]).each do |x, n, offset|
        guarded = guard_index.zero? ? n < -1 : n < 1
        exponent = guard_index.zero? ? n + 1 : 2 * n - 2
        low = guarded ? 0 : Array.new(exponent, x).reduce(1, :*) + offset
        expected = guarded ? guard_index == 1 : offset <= 0
        assert_equal expected, receiver.probe(n, low).matches?(x)
      end
    end

    [
      "n >= -2 && x ** (n + 1) >= low",
      "n < 0 || x ** (2 * n - 2) >= low"
    ].each do |body|
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| #{body} } }"
      assert_equal "unknown", check_source(source)["status"]
    end
  end

  def test_guarded_power_laws
    require_relative "../lib/rails_formal/gen_nested_law"
    [
      ["n >= 0 && x >= 1 ** n",{"and"=>[[-1,1,0],[0,0,1]]}],
      ["n < 0 || x < 1 ** n",{"or"=>[[0,-1,0],[-1,0,-1]]}]
    ].each_with_index do |(body,law),index|
      source = "RSpec::Matchers.define(:probe) { |n| match { |x| #{body} } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      samples = [[[1,-1],index==1],[[1,0],index==0],[[0,7],index==1]]
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenNestedLaw.check(text,samples,2,law,dir,index)
        assert_equal "proved",result["status"],result.inspect
        assert_equal "proved",result.dig("instances","status")
      end
    end
    [2,3].each do |degree|
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| n == #{degree} && x ** n >= low } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      samples = [[[-2,degree,0],degree.even?],[[1,-1,0],false],[[1,degree,1],true]]
      law = {"and"=>[{"eq"=>[[1,1],[-degree]]},{"ge"=>[[1]+[0]*degree,[-1,2]]}]}
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenNestedLaw.check(text,samples,3,law,dir,degree)
        assert_equal "proved",result["status"],result.inspect
        assert_equal "proved",result.dig("instances","status")
      end
    end
  end

  def test_guarded_power_paths
    [
      "n >= 0 && n <= 8 && (x + 1) ** n >= low",
      "n < 0 || n > 8 || (x + 1) ** n >= low"
    ].each_with_index do |body,index|
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| #{body} } }"
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-3,-1,0,2].product([-1,0,1,7,8,9],[-1,0,1]).each do |x,n,offset|
        inside = n.between?(0,8)
        low = inside ? Array.new(n,x+1).reduce(1,:*)+offset : 0
        assert_equal (inside ? offset <= 0 : index == 1),receiver.probe(n,low).matches?(x)
      end
    end
    ["n >= -1 && x ** n >= low","low >= 0 && x ** n >= low","n >= 0 || x ** n >= low"].each do |body|
      source = "RSpec::Matchers.define(:probe) { |n,low| match { |x| #{body} } }"
      assert_equal "unknown",check_source(source)["status"]
    end
  end

  def test_guarded_power
    guarded = <<~RUBY
      RSpec::Matchers.define(:probe) do |n, low|
        match do |x|
          n >= 0 && x ** n >= low
        end
      end
    RUBY
    result = check_source(guarded)
    assert_equal "proved", result["status"], result.inspect

    matcher = Class.new { include RSpec::Matchers; class_eval(guarded) }.new
    (-4..4).each do |x|
      (-2..4).each do |n|
        [-3, 0, 2, 10].each do |low|
          expected = n >= 0 && Array.new(n, x).reduce(1, :*) >= low
          assert_equal expected, matcher.probe(n, low).matches?(x)
        end
      end
    end

    unguarded = <<~RUBY
      RSpec::Matchers.define(:unguarded_power_probe) do |n, low|
        match do |x|
          x ** n >= low
        end
      end
    RUBY
    result = check_source(unguarded)
    assert_equal "unknown", result["status"], result.inspect

    result = check_source(guarded,compiled:RubyVM::InstructionSequence.compile(guarded.sub("x ** n","x ** low")))
    assert_equal "unknown", result["status"], result.inspect
  end

  def test_ordinary_power
    direct = <<~RUBY
      RSpec::Matchers.define(:power_probe) do |low|
        match do |x|
          x ** 2 >= low
        end
      end
    RUBY
    result = check_source(direct)
    assert_equal "proved", result["status"], result.inspect

    obj = Class.new { include RSpec::Matchers; class_eval(direct) }.new
    (-6..6).each do |x|
      [-2, 0, 3, 10, 36].each do |low|
        assert_equal x*x >= low, obj.power_probe(low).matches?(x)
      end
    end

    stored = <<~RUBY
      RSpec::Matchers.define(:stored_power_probe) do |low, high|
        match do |x|
          z = (x + low) ** 3
          z >= high
        end
      end
    RUBY
    result = check_source(stored)
    assert_equal "proved", result["status"], result.inspect

    obj = Class.new { include RSpec::Matchers; class_eval(stored) }.new
    (-4..4).each do |x|
      [-2, 0, 3].product([-20, 0, 20]).each do |low, high|
        assert_equal (x+low)*(x+low)*(x+low) >= high, obj.stored_power_probe(low, high).matches?(x)
      end
    end

    short_circuit = <<~RUBY
      RSpec::Matchers.define(:short_circuit_power_probe) do |low|
        match do |x|
          x >= 0 && x ** 2 >= low
        end
      end
    RUBY
    result = check_source(short_circuit)
    assert_equal "proved", result["status"], result.inspect

    obj = Class.new { include RSpec::Matchers; class_eval(short_circuit) }.new
    (-4..4).each do |x|
      [-1, 0, 3, 10].each do |low|
        assert_equal (x >= 0 && x*x >= low), obj.short_circuit_power_probe(low).matches?(x)
      end
    end
  end

  def test_ordinary_power_laws
    require_relative "../lib/rails_formal/gen_nested_law"
    ["x ** 2 >= low","z = x ** 3; z >= low"].each_with_index do |body,index|
      source = "RSpec::Matchers.define(:probe) { |low| match { |x| #{body} } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      law = {"ge"=>[index.zero? ? [1,0,0] : [1,0,0,0],[-1,1]]}
      samples = [[[-5,-2],index.zero?],[[0,1],false],[[1,1],true],[[2,5],!index.zero?]]
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenNestedLaw.check(text,samples,2,law,dir,index)
        assert_equal "proved",result["status"],result.inspect
        assert_equal "proved",result.dig("instances","status")
      end
    end
  end

  def test_ordinary_power_boundaries
    source = SOURCE.sub("a - b >= c * 2","a ** 0 + b ** 1 >= c ** 2")
    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [0,-1,3].repeated_permutation(3) do |x,low,high|
      assert_equal 1+low >= high*high,receiver.example_probe(low,high).matches?(x)
    end
    ["-1","low","2.5","1000000"].each do |exponent|
      assert_equal "unknown",check_source(source.sub("** 2","** #{exponent}"))["status"]
    end
    bad = RubyVM::InstructionSequence.compile(source).to_a
    seq = bad
    2.times { seq = seq[13].find { |op| Array === op && op.first == :send && Array === op[2] }[2] }
    seq[13].find { |op| Array === op && op.first == :opt_send_without_block }[1][:flag] = 0
    assert_equal "unknown",check_source(source,compiled:bad)["status"]
  end

  def test_compiled_exponent_mismatch
    source = <<~RUBY
      RSpec::Matchers.define(:power_probe) do |low|
        match do |x|
          x ** 2 >= low
        end
      end
    RUBY
    mismatch = source.sub("x ** 2", "x ** 3")
    result = check_source(source, compiled: RubyVM::InstructionSequence.compile(mismatch))
    assert_equal "unknown", result["status"], result.inspect
  end

  def test_power_inferred_candidates
    require_relative "../lib/rails_formal/gen_nested_law"
    ["while i < lo; a += i ** 3; i += 1; end",
     "until i >= lo; i += 1; a += i ** 3; end"].each_with_index do |body,index|
      matcher = "RSpec::Matchers.define(:probe) { |lo| match { |v| a = v; i = 0; #{body}; a >= 0 } }"
      sign = index.zero? ? -1 : 1
      cube = {"ge"=>[[4,0],[1,1,1,1,1],[2*sign,1,1,1],[1,1,1]]}
      law = {"or"=>[{"ge"=>[[1,0]]},{"and"=>[{"ge"=>[[1,1],[index-2]]},cube]}]}
      text = RailsFormal::GenNestedMatcher.certificate(matcher,nil,invariant_steps: :polynomial)
      prop = RailsFormal::GenNestedLaw.predicate(law,%w[x0 x1])
      text += <<~LEAN
        theorem candidatePower (x0 x1 : Int) :
            nestedModel x0 x1 = some (decide #{prop}) := by
          rw [nestedMatcherTranslation]
          apply congrArg some
          apply Bool.eq_iff_iff.mpr
          by_cases hz : x1 = 1
          · subst x1; simp <;> omega
          have square : 0 <= x1*x1*x1*x1 + (#{2*sign}) * (x1*x1*x1) + x1*x1 := by
            have id : x1*x1*x1*x1 + (#{2*sign}) * (x1*x1*x1) + x1*x1 =
                (x1*x1 + (#{sign})*x1)^2 := by grind
            rw [id]
            have nn (z : Int) : 0 <= z^2 := by
              simp [Int.pow_succ]
              by_cases h : 0 <= z
              · exact Int.mul_nonneg h h
              · have hp := Int.mul_nonneg (show 0 <= -z by omega) (show 0 <= -z by omega)
                rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
                exact hp
            exact nn _
          simp [Int.pow_succ]
          omega
      LEAN
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.verify(dir,"power.lean",text)
        assert_equal "proved",result["status"],result.inspect
      end
    end
  end

  def test_power_steps_edges_and_call_metadata
    source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += i ** 0 + i ** 1; i += 1; end; a >= c")
    result = check_source(source,invariant_steps: :polynomial)
    assert_equal "proved",result["status"],result.inspect
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [0,1,5].each do |limit|
      sum = (0...limit).sum { |i| 1+i }
      assert receiver.example_probe(limit,sum).matches?(0)
      refute receiver.example_probe(limit,sum+1).matches?(0)
    end
    {mid: :other,flag: 0,orig_argc: 2}.each do |key,value|
      compiled = RubyVM::InstructionSequence.compile(source).to_a
      seq = compiled
      2.times { seq = seq[13].find { |op| Array === op && op.first == :send && Array === op[2] }[2] }
      call = seq[13].find { |op| Array === op && op.first == :opt_send_without_block }
      call[1][key] = value
      assert_equal "unknown",check_source(source,compiled:compiled,invariant_steps: :polynomial)["status"]
    end
  end

  def test_power_steps
    source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += (i + c) ** 3; i += 1; end; a >= c")
    result = check_source(source,invariant_steps: :polynomial)
    assert_equal "proved",result["status"],result.inspect
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [-1,0,1,2,10,40].product([-5,0,3],[-1,0,1]).each do |low,high,offset|
      change = (0...low).sum { |i| (i+high)*(i+high)*(i+high) }
      assert_equal offset >= 0,receiver.example_probe(low,high).matches?(high-change+offset)
    end
    altered = RubyVM::InstructionSequence.compile(source.sub("** 3","** 2"))
    assert_equal "unknown",check_source(source,compiled:altered,invariant_steps: :polynomial)["status"]
    ["-1","b","2.5","1000000"].each do |power|
      assert_equal "unknown",check_source(source.sub("** 3","** #{power}"),invariant_steps: :polynomial)["status"]
    end
  end

  def test_polynomial_exit_rejects_forged_primitive_and_excessive_expansion
    source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += i * i * i; i += 1; end; a >= c")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil,invariant_steps: :polynomial)
    forged = text.gsub("(z ^ 4)","(z ^ 3)")
    refute_equal text,forged
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir,"wrong_primitive.lean",forged)
      assert_equal "unknown",result["status"]
    end
    product = Array.new(18,"(i + c)").join(" * ")
    large = source.sub("i * i * i",product)
    assert_raises(ArgumentError) do
      RailsFormal::GenNestedMatcher.certificate(large,nil,invariant_steps: :polynomial)
    end
  end

  def test_polynomial_exit
    [
      "i = 0; while i < b; a += i * i * i; i += 1; end; a >= c",
      "i = 2; until i <= b; i -= 1; a -= (i + c) * i * i * (i - 1); end; a >= c",
      "i = -1; while i < b; a += i * i * i * i * i + c; i += 1; end; a >= c"
    ].each_with_index do |expr,index|
      source = SOURCE.sub("a - b >= c * 2",expr)
      result = check_source(source,invariant_steps: :polynomial)
      assert_equal "proved",result["status"],result.inspect
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-13,-1,0,1,2,3,25].product([-4,0,7],[-1,0,1]).each do |low,high,offset|
        change = case index
        when 0 then (0...low).sum { |i| i**3 }
        when 1 then -(low...2).sum { |i| (i+high)*i*i*(i-1) }
        when 2 then (-1...low).sum { |i| i**5+high }
        end
        assert_equal offset >= 0,receiver.example_probe(low,high).matches?(high-change+offset)
      end
    end
    source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += i * i * i; i += 1; end; a >= c")
    wrong = RubyVM::InstructionSequence.compile(source.sub("i * i * i","i * i + i"))
    assert_equal "unknown",check_source(source,compiled:wrong,invariant_steps: :polynomial)["status"]
    dependent = source.sub("i * i * i","i * a * i")
    assert_equal "unknown",check_source(dependent,invariant_steps: :polynomial)["status"]
  end

  def test_quadratic_series
    [
      "i = 0; while i < b; a += i * i; i += 1; end; a >= c",
      "i = 2; until i <= b; i -= 1; a -= (i + c) * (i - 1); end; a >= c"
    ].each_with_index do |expr,index|
      source = SOURCE.sub("a - b >= c * 2",expr)
      result = check_source(source,invariant_steps: :quadratic)
      assert_equal "proved",result["status"],result.inspect
      altered = RubyVM::InstructionSequence.compile(source.sub(" * "," + "))
      assert_equal "unknown",check_source(source,compiled:altered,invariant_steps: :quadratic)["status"]
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-80,-2,0,1,2,3,100].product([-4,0,7],[-1,0,1]).each do |low,high,offset|
        change = index.zero? ? (0...low).sum { |i| i*i } : -(low...2).sum { |i| (i+high)*(i-1) }
        assert_equal offset >= 0,receiver.example_probe(low,high).matches?(high-change+offset)
      end
    end
    ["i * i * i","a * i"].each do |delta|
      source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += #{delta}; i += 1; end; a >= c")
      assert_equal "unknown",check_source(source,invariant_steps: :quadratic)["status"]
    end
  end

  def test_affine_series
    [
      "i = 0; while i < b; a += 2 * i + c; i += 1; end; a >= c",
      "i = 0; until i <= b; i -= 1; a -= c - i; end; a >= c",
      "i = 0; while i < b; i += 1; a += i * c; end; a >= c"
    ].each_with_index do |expr,index|
      source = SOURCE.sub("a - b >= c * 2",expr)
      result = check_source(source,invariant_steps: :series)
      assert_equal "proved",result["status"],result.inspect
      altered = RubyVM::InstructionSequence.compile(source.sub(/\bc\b(?=[ ;+-].*end)/,"(c + 1)"))
      assert_equal "unknown",check_source(source,compiled:altered,invariant_steps: :series)["status"]
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-50,-2,0,1,5,50].product([-3,0,4],[-1,0,1]).each do |low,high,offset|
        change = case index
        when 0 then (0...low).sum { |i| 2*i+high }
        when 1 then -(low...0).sum { |i| high-i }
        when 2 then (1..low).sum { |i| i*high }
        end
        assert_equal offset >= 0,receiver.example_probe(low,high).matches?(high-change+offset)
      end
    end
    ["i * i","i + a"].each do |delta|
      source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += #{delta}; i += 1; end; a >= c")
      assert_equal "unknown",check_source(source,invariant_steps: :series)["status"]
    end
  end

  def test_series_steps
    [
      "i = 0; while i < b; a += i; i += 1; end; a >= c",
      "i = 0; until i <= b; i -= 1; a -= i; end; a >= c"
    ].each do |expr|
      source = SOURCE.sub("a - b >= c * 2", expr)
      result = check_source(source, invariant_steps: :series)
      assert_equal "proved", result["status"], result.inspect

      swapped = if expr.include?("while")
        expr.sub("a += i; i += 1", "i += 1; a += i")
      else
        expr.sub("i -= 1; a -= i", "a -= i; i -= 1")
      end
      swapped_source = SOURCE.sub("a - b >= c * 2", swapped)
      altered = RubyVM::InstructionSequence.compile(swapped_source)
      assert_equal "unknown",check_source(source,compiled:altered,invariant_steps: :series)["status"]
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1000,-2,-1,0,1,2,1000].product([-3,0,4],[-1,0,1]).each do |low,high,offset|
        n = expr.include?("while") ? [0,low].max : [0,-low].max
        change = n * (expr.include?("while") ? n-1 : n+1) / 2
        value = high - change + offset
        assert_equal offset >= 0,receiver.example_probe(low,high).matches?(value)
      end
    end
  end

  def test_invariant_steps_polynomial_law
    require_relative "../lib/rails_formal/gen_nested_law"
    source = SOURCE.sub("a - b >= c * 2","i = 0; while i < b; a += c; i += 1; end; a >= 0")
    text = RailsFormal::GenNestedMatcher.certificate(source,nil,invariant_steps:true)
    samples = [[[-1,2,1],true],[[1,2,-1],false],[[0,-1,2],true],[[-1,0,-3],false]]
    law = {"or"=>[
      {"and"=>[[0,0,-1,0],[0,1,0,0]]},
      {"and"=>[[-1,0,1,0],{"ge"=>[[1,0],[1,1,2]]}]}
    ]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.check(text,samples,3,law,dir,0)
      assert_equal "proved",result["status"],result.inspect
      assert_equal "proved",result.dig("instances","status")
    end
  end

  def test_invariant_steps
    [
      "i = 0; while i < c; a += b; i += 1; end; a >= c",
      "i = 0; until i <= c; i -= 1; a -= b + 2; end; a >= c"
    ].each_with_index do |expr,index|
      source = SOURCE.sub("a - b >= c * 2",expr)
      result = check_source(source,invariant_steps:true)
      assert_equal "proved",result["status"],result.inspect
      altered = RubyVM::InstructionSequence.compile(source.sub("= b","= b + 1"))
      assert_equal "unknown",check_source(source,compiled:altered,invariant_steps:true)["status"]
      %w[i a].each do |local|
        dependent = source.sub("= b","= #{local}")
        assert_equal "unknown",check_source(dependent,invariant_steps:true)["status"]
      end
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-7,0,3].product([-1000,-1,0,1,1000],[-1,0,1]).each do |low,high,offset|
        change = index.zero? ? low * [high,0].max : -(low+2) * [-high,0].max
        value = high - change + offset
        assert_equal offset >= 0,receiver.example_probe(low,high).matches?(value)
      end
    end
  end

  def test_dynamic_accumulator
    [
      "i = 0; while i < b; a += 3; i += 1; end; a >= c",
      "i = 0; until i <= b; i -= 1; a -= 2; end; a >= c"
    ].each_with_index do |expr,index|
      source = SOURCE.sub("a - b >= c * 2", expr)
      result = check_source(source)
      assert_equal "proved", result["status"], result.inspect

      altered = if index.zero?
        source.sub("a += 3", "a += 4")
      else
        source.sub("a -= 2", "a -= 3")
      end
      compiled = RubyVM::InstructionSequence.compile(altered)
      assert_equal "unknown", check_source(source, compiled: compiled)["status"], expr

      accumulator_guard = source.sub(" b;", " a;")
      assert_equal "unknown", check_source(accumulator_guard)["status"], expr

      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1000, -1, 0, 1, 1000].product([-1000, 0, 1000], [-1, 0, 1]).each do |value, bound, delta|
        count = index.zero? ? [bound, 0].max : [0, -bound].max
        stop = index.zero? ? value + 3 * count : value - 2 * count
        assert_equal delta <= 0, receiver.example_probe(bound, stop + delta).matches?(value)
      end
    end
  end

  def test_dynamic_unit_counter
    [
      "while a < b; a += 1; end; a >= c",
      "until a <= b; a -= 1; end; a >= c"
    ].each_with_index do |expr,index|
      source = SOURCE.sub("a - b >= c * 2", expr)
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect

      altered = source.sub(expr, expr.sub("a += 1", "a += 2").sub("a -= 1", "a -= 2"))
      compiled = RubyVM::InstructionSequence.compile(altered)
      assert_equal "unknown", check_source(source, compiled: compiled)["status"], expr
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1000,-1,0,1,1000].product([-3,0,3],[-1,0,1]).each do |value,bound,delta|
        stop = index.zero? ? [value,bound].max : [value,bound].min
        assert_equal delta <= 0,receiver.example_probe(bound,stop+delta).matches?(value)
      end
    end
  end

  def test_counted_loop
    source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 0; while i < 3; a += b; i += 1; end; a >= c"
    )
    result = check_source(source)
    assert_equal "proved", result["status"],result.inspect

    until_source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 0; until i >= 3; a += b; i += 1; end; a >= c"
    )
    assert_equal "proved", check_source(until_source)["status"]

    zero_trip_source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 3; while i < 3; a += b; i += 1; end; a >= c"
    )
    assert_equal "proved", check_source(zero_trip_source)["status"]

    other = SOURCE.sub(
      "a - b >= c * 2",
      "i = 0; while i < 2; a += b; i += 1; end; a >= c"
    )
    compiled = RubyVM::InstructionSequence.compile(other)
    assert_equal "unknown", check_source(source, compiled: compiled)["status"]

    nonterminating_source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 0; while i < 3; a += b; i -= 1; end; a >= c"
    )
    assert_equal "unknown", check_source(nonterminating_source)["status"]

    input_dependent_source = SOURCE.sub(
      "a - b >= c * 2",
      "i = 0; while i < c; a += b; i += 1; end; a >= c"
    )
    assert_equal "unknown", check_source(input_dependent_source)["status"]
  end

  def test_multiple_integer_branches
    expr = <<~RUBY.chomp
      if a >= c
        if b >= c
          a += b
        else
          a -= b
        end
      end
      if a >= c
        a += c
      elsif b >= c
        a -= c
      end
      a >= c
    RUBY
    source = SOURCE.sub("a - b >= c * 2", expr)

    result = check_source(source)
    assert_equal "proved", result["status"], result.inspect

    other = source.sub("a += b", "a -= b")
    compiled = RubyVM::InstructionSequence.compile(other)
    assert_equal "unknown", check_source(source,compiled:compiled)["status"]
  end

  def test_integer_branch_join
    source = SOURCE.sub(
      "a - b >= c * 2",
      "if a < 0; a += b; else; a -= b; end; a >= c"
    )

    result = check_source(source)
    assert_equal "proved", result.fetch("status"), result.inspect

    mutated = source.sub("a -= b", "a += b")
    mutated_result = check_source(source,compiled: RubyVM::InstructionSequence.compile(mutated))
    assert_equal "unknown", mutated_result.fetch("status")

    unless_source = SOURCE.sub(
      "a - b >= c * 2",
      "unless a < 0; a += b; else; a -= b; end; a >= c"
    )
    assert_equal "proved", check_source(unless_source).fetch("status")

    multiple_statements = SOURCE.sub(
      "a - b >= c * 2",
      "if a < 0; a += b; a -= c; else; a -= b; a += c; end; a += c; a >= b"
    )
    assert_equal "proved", check_source(multiple_statements).fetch("status")
  end

  def test_interleaved_stores
    source = SOURCE.sub(
      "a - b >= c * 2",
      "before = a >= b; a += c; after = a >= b; before && after"
    )

    assert_equal "proved", check_source(source)["status"]

    compiled = RubyVM::InstructionSequence.compile(source.sub("+=", "-="))
    assert_equal "unknown", check_source(source, compiled: compiled)["status"]

    alias_live = SOURCE.sub(
      "a - b >= c * 2",
      "flag = a >= b; saved = flag; flag = a + c; saved && flag >= b"
    )
    assert_equal "proved", check_source(alias_live)["status"]
  end

  def test_integer_reassignment
    [
      "old = a; a += b; a *= c; a >= old",
      "d = a - b; d = d * 2; ok = d >= c; ok"
    ].each do |expr|
      source = SOURCE.sub("a - b >= c * 2", expr)
      result = check_source(source)
      assert_equal "proved", result["status"], result.inspect
    end

    other = SOURCE.sub("a - b >= c * 2", "old = a; a -= b; a *= c; a >= old")
    compiled = RubyVM::InstructionSequence.compile(other)
    assert_equal "unknown", check_source(other.sub("-=", "+="), compiled: compiled)["status"]
  end

  def test_boolean_dependencies_and_dead_versions
    source = SOURCE.sub("a - b >= c * 2","flag = a >= b; flag = flag ? b < c : a == c; flag")
    result = check_source(source)
    assert_equal "proved", result["status"],result.inspect
    assert_equal "unknown",check_source(source.sub("flag ?","a > 0 ?"))["status"]
    assert_equal "unknown",check_source(source.sub("flag ?","flag + 1 > 0 ?"))["status"]
  end

  def test_reassigned_chain_associativity
    ["(old && a < 0) || ok || a == 0","(old || a < 0) && ok && a == 0"].each do |expr|
      source = SOURCE.sub("a - b >= c * 2",
        "ok = a < 0 ? a < b : a > c; old = ok; ok = ok && a > 0; #{expr}")
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect
    end
  end

  def test_reassigned_boolean_versions
    source = SOURCE.sub("a - b >= c * 2",
      "ok = a < 0 ? a >= b : a <= c; old = ok; ok = ok && b < c; (old && a == 0) || ok")
    result = check_source(source)
    assert_equal "proved", result["status"], result.inspect
    text = RailsFormal::GenNestedMatcher.certificate(source, nil)
    assert_equal 3, text.scan(/let saved\d+ :=/).size
    other = source.sub("(old && a == 0) || ok", "(ok && a == 0) || old")
    assert_equal "unknown", check_source(source, compiled: RubyVM::InstructionSequence.compile(other))["status"]
  end

  def test_intervening_boolean_store
    source = SOURCE.sub("a - b >= c * 2",
      "ok = a < 0 ? a >= b : a <= c; ordered = b <= c; (ordered && ok) || (a == 0 && ok)")
    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    assert_equal 2, text.scan(/let saved\d+ :=/).size
    other = source.sub("a == 0 && ok","a == 0 && ordered")
    assert_equal "unknown",check_source(other.sub("ordered)","ok     )"),compiled: RubyVM::InstructionSequence.compile(other))["status"]
  end

  def test_deferred_reloads
    source = SOURCE.sub(
      "a - b >= c * 2",
      "ok = a < 0 ? a >= b : a <= c; (b < c && ok) || (ok && a == 0)"
    )

    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect

    other = source.sub("(ok &&", "(a  &&")
    assert_equal "unknown", check_source(source, compiled: RubyVM::InstructionSequence.compile(other))["status"]
  end

  def test_short_circuit_literal_choice
    cases = {
      "v>=n && v>0" => ->(v,n) { v>=n && v>0 },
      "v>=n || v>0" => ->(v,n) { v>=n || v>0 },
      "(v>=n || v>0) && n<5" => ->(v,n) { (v>=n || v>0) && n<5 },
      "v>=n && v>0 && n<5" => ->(v,n) { v>=n && v>0 && n<5 },
      "v>=n || v>0 || n<5" => ->(v,n) { v>=n || v>0 || n<5 },
      "(v>=n && v>0) || n<5" => ->(v,n) { (v>=n && v>0) || n<5 }
    }
    cases.each_with_index do |(guard,expected),i|
      choice = "if #{guard} then true else false end"
      body = i.even? ? choice : "flag=#{choice}; flag"
      source = "RSpec::Matchers.define(:guard_flag) { |n| match { |v| #{body} } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1,0,1,5,6].product([-1,0,4,5]).each do |v,n|
        assert_equal expected.call(v,n),receiver.guard_flag(n).matches?(v)
      end
      proof = check_source(source)
      assert_equal "proved",proof["status"],[guard,proof].inspect[0,550]
      changed = RubyVM::InstructionSequence.compile(source.sub("v>0","v>1"))
      bad = check_source(source,compiled:changed)
      assert_equal "unknown",bad["status"]
      assert_includes bad.fetch("diagnostic"),"error"
    end
  end

  def test_nested_associativity_in_unless_guards
    guards = {
      "(v>=n && v>0 && n<5) || v<7" => ->(v,n) { (v>=n && v>0 && n<5) || v<7 },
      "(v>=n || v>0 || n<5) && v<7" => ->(v,n) { (v>=n || v>0 || n<5) && v<7 }
    }
    guards.each do |guard,predicate|
      expr = "unless #{guard} then v<9 else n<0 end"
      [expr,"result=#{expr}; result"].each do |body|
        source = "RSpec::Matchers.define(:guarded) { |n| match { |v| #{body} } }"
        receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
        [-1,0,1,6,7,8,9].product([-1,0,4,5,8]).each do |v,n|
          expected = predicate.call(v,n) ? n<0 : v<9
          assert_equal expected,receiver.guarded(n).matches?(v)
        end
        result = check_source(source)
        assert_equal "proved",result["status"],result.inspect[0,500]
        altered = RubyVM::InstructionSequence.compile(source.sub("n<5","n<4"))
        bad = check_source(source,compiled:altered)
        assert_equal "unknown",bad["status"]
        assert_includes bad.fetch("diagnostic"),"error"
      end
    end
  end

  def test_left_choice_operand_validates_both_destinations
    ops = [[:putobject,true],[:branchunless,:label_10],[:putobject,false],[:jump,:label_20],
           :label_10,[:putobject,true],:label_20,[:dup],[:branchif,:label_30],[:pop],
           [:putobject,false],:label_30]
    model = RailsFormal::GenNestedMatcher
    tree = model.terminal_tree(ops,1)
    assert_equal "Or",tree.fetch(:gate)
    assert_equal "Choice",tree.fetch(:left).fetch(:gate)
    [[3,[:jump,:label_30]],[8,[:branchif,:label_20]],[9,[:dup]],[6,:label_10]].each do |i,op|
      assert_raises(ArgumentError) { model.terminal_tree(ops.dup.tap { |a| a[i] = op },1) }
    end
  end

  def test_short_circuit_intermediate_join_integrity
    ops = [[:putobject,true],[:branchunless,:label_10],[:putobject,false],[:jump,:label_20],
           :label_10,[:putobject,true],:label_20,[:dup],[:branchunless,:label_40],[:pop],
           [:putobject,true],[:branchunless,:label_30],[:putobject,true],[:jump,:label_40],
           :label_30,[:putobject,false],:label_40,[:dup],[:branchif,:label_50],[:pop],
           [:putobject,true],:label_50]
    model = RailsFormal::GenNestedMatcher
    tree = model.terminal_tree(ops,1)
    assert_equal "Or",tree.fetch(:gate)
    assert_equal "And",tree.fetch(:left).fetch(:gate)
    [[8,[:branchunless,:label_20]],[8,[:branchunless,:label_30]],[9,[:dup]],
     [13,[:jump,:label_50]],[18,[:branchif,:label_20]]].each do |i,op|
      assert_raises(ArgumentError) { model.terminal_tree(ops.dup.tap { |a| a[i] = op },1) }
    end
  end

  def test_short_circuit_choice_parenthesizations
    terms = ["(n>2 ? n<12 : v>1)","(v<9 ? v>0 : n<5)","(v>3 ? v<11 : n>0)","(n<4 ? v<2 : v>5)"]
    %w[&& ||].each do |gate|
      forms = ["(A B) (C D)","(A (B C)) D","A ((B C) D)","A (B (C D))"]
      forms.each do |shape|
        expr = shape.gsub(" "," #{gate} ").gsub(/[A-D]/) { |letter| terms.fetch(letter.ord-65) }
        source = "RSpec::Matchers.define(:parens) { |n| match { |v| #{expr} } }"
        receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
        [-1,0,1,2,8,9,10,11].product([0,2,4,10,12]).each do |v,n|
          values = [n<=2 ? v>=2 : n<=11,v>=9 ? n<=4 : v.positive?,
                    v<=3 ? n.positive? : v<=10,n>=4 ? v>=6 : v<=1]
          assert_equal(gate=="&&" ? values.all? : values.any?,receiver.parens(n).matches?(v))
        end
        result = check_source(source)
        assert_equal "proved",result["status"],result.inspect[0,500]
        changed = RubyVM::InstructionSequence.compile(source.sub(gate,gate=="&&" ? "||" : "&&"))
        assert_equal "unknown",check_source(source,compiled:changed)["status"]
      end
    end
  end

  def test_short_circuit_choice_chain_rotations
    terms = ["(n>2 ? n<12 : v>1)","(v<9 ? v>0 : n<5)","(v>3 ? v<11 : n>0)","(n<4 ? v<2 : v>5)"]
    %w[&& ||].each do |gate|
      expr = terms.join(" #{gate} ")
      [expr,"flag=#{expr}; flag"].each do |body|
        source = "RSpec::Matchers.define(:chain_probe) { |n| match { |v| #{body} } }"
        receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
        [-1,1,2,4,6,9,11].product([-1,2,3,4,5,12]).each do |v,n|
          values = [n<=2 ? v>=2 : n<=11,v>=9 ? n<=4 : v.positive?,
                    v<=3 ? n.positive? : v<=10,n>=4 ? v>=6 : v<=1]
          assert_equal(gate=="&&" ? values.all? : values.any?,receiver.chain_probe(n).matches?(v))
        end
        result = check_source(source)
        assert_equal "proved",result["status"],result.inspect[0,500]
        changed = RubyVM::InstructionSequence.compile(source.sub("v>5","v>6"))
        assert_equal "unknown",check_source(source,compiled:changed)["status"]
      end
    end
  end

  def test_short_circuit_three_choices
    %w[&& ||].product(%w[&& ||]).each do |first,last|
      expr = "(n>2 ? n<12 : v>1) #{first} (v<9 ? v>0 : n<5) #{last} (v>3 ? v<11 : n>0)"
      source = "RSpec::Matchers.define(:three_choices) { |n| match { |v| #{expr} } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1,0,1,2,3,4,8,9,10,11].product([-1,0,2,3,5,10,12]).each do |v,n|
        a = n<=2 ? v>=2 : n<=11
        b = v>=9 ? n<=4 : v.positive?
        c = v<=3 ? n.positive? : v<=10
        expected = case [first,last]
                   when ["&&","&&"] then [a,b,c].all?
                   when ["||","||"] then [a,b,c].any?
                   when ["&&","||"] then c || (a && b)
                   else a || (b && c)
                   end
        assert_equal expected,receiver.three_choices(n).matches?(v)
      end
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect[0,500]
      {"n<12"=>"n<10","n<5"=>"n<6","v<11"=>"v<10"}.each do |from,to|
        changed = RubyVM::InstructionSequence.compile(source.sub(from,to))
        assert_equal "unknown",check_source(source,compiled:changed)["status"]
      end
    end
  end

  def test_short_circuit_left_choice_operand
    %w[&& ||].each do |gate|
      expr = "(n>2 ? n<12 : v>1) #{gate} v<9"
      [expr,"flag=#{expr}; flag","if v<n && v>0 then #{expr} else n<0 end"].each_with_index do |body,i|
        source = "RSpec::Matchers.define(:left_choice) { |n| match { |v| #{body} } }"
        receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
        [-1,0,1,2,8,9,10].product([-1,0,2,3,10,12]).each do |v,n|
          operands = [n<=2 ? v>=2 : n<=11,v<=8]
          expected = gate=="&&" ? operands.all? : operands.any?
          expected = n.negative? if i==2 && !(1...n).cover?(v)
          assert_equal expected,receiver.left_choice(n).matches?(v)
        end
        result = check_source(source)
        assert_equal "proved",result["status"],result.inspect[0,500]
        altered = source.sub(expr,expr.sub(gate,gate=="&&" ? "||" : "&&"))
        assert_equal "unknown",check_source(source,compiled:RubyVM::InstructionSequence.compile(altered))["status"]
      end
    end
  end

  def test_short_circuit_nested_choice_operand
    %w[&& ||].each do |gate|
      expr = "if v<n && v>0 then v<9 #{gate} (n>2 ? n<12 : v>1) else n<0 end"
      [expr,"flag=#{expr}; flag"].each do |body|
        source = "RSpec::Matchers.define(:nested_rhs) { |n| match { |v| #{body} } }"
        receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
        [-1,0,1,2,8,9,10].product([-1,0,2,3,10,12]).each do |v,n|
          operands = [v<=8, n<=2 ? v>=2 : n<=11]
          expected = (1...n).cover?(v) ? (gate=="&&" ? operands.all? : operands.any?) : n.negative?
          assert_equal expected,receiver.nested_rhs(n).matches?(v)
        end
        result = check_source(source)
        assert_equal "proved",result["status"],result.inspect[0,500]
        altered = source.sub("n<12","n<10")
        assert_equal "unknown",check_source(source,compiled:RubyVM::InstructionSequence.compile(altered))["status"]
      end
    end
  end

  def test_nested_choice_operand_requires_exact_exit_and_pop
    ops = [[:putobject,true],[:dup],[:branchunless,:label_20],[:pop],
           [:putobject,false],[:branchunless,:label_10],[:putobject,true],[:leave],
           :label_10,[:putobject,false],:label_20]
    model = RailsFormal::GenNestedMatcher
    tree = model.terminal_tree(ops,1)
    assert_equal "And",tree.fetch(:gate)
    assert_equal "Choice",tree.fetch(:right).fetch(:gate)
    [[2,[:branchunless,:label_10]],[2,[:branchunless,:label_99]],[3,[:dup]],[7,[:pop]]].each do |i,op|
      assert_raises(ArgumentError) { model.terminal_tree(ops.dup.tap { |a| a[i] = op },1) }
    end
  end

  def test_short_circuit_shared_exit_arms
    expr = "if v<n && v>0 then v<9 && n>2 && n<12 else n<0 || v>5 end"
    [expr,"flag=#{expr}; flag"].each do |body|
      source = "RSpec::Matchers.define(:shared_exit) { |n| match { |v| #{body} } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      [-1,0,1,5,6,8,9].product([-1,0,2,3,10,12]).each do |v,n|
        expected = (1...n).cover?(v) ? v<9 && (3..11).cover?(n) : n.negative? || v>=6
        assert_equal expected,receiver.shared_exit(n).matches?(v)
      end
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect[0,500]
      ["n<12","v>5"].each do |comparison|
        changed = source.sub(comparison,comparison=="n<12" ? "n<10" : "v>6")
        assert_equal "unknown",check_source(source,compiled:RubyVM::InstructionSequence.compile(changed))["status"]
      end
    end
    ops = [[:putobject,true],[:branchunless,:label_10],[:putobject,false],[:dup],
           [:branchunless,:label_20],[:pop],[:putobject,true],[:leave],:label_10,[:putobject,false],:label_20]
    model = RailsFormal::GenNestedMatcher
    assert_equal "And",model.terminal_tree(ops,1).fetch(:left).fetch(:gate)
    [:label_10,:label_99].each do |target|
      assert_raises(ArgumentError) { model.terminal_tree(ops.dup.tap { |a| a[4] = [:branchunless,target] },1) }
    end
  end

  def test_short_circuit_comparison_arms
    cases = {
      "if v>=n && v>0 then v<9 else n<0 end" => ->(v,n) { v>=n && v>0 },
      "flag=if v<n || v>0 then v<9 else n<0 end; flag" => ->(v,n) { v<n || v>0 },
      "a=v+1; if (v>=n || a>0) && n<5 then v<9 else n<0 end" =>
        ->(v,n) { (v>=n || v+1>0) && n<5 }
    }
    cases.each do |body,guard|
      source = "RSpec::Matchers.define(:compare_arms) { |n| match { |v| #{body} } }"
      run = lambda do |src|
        obj = Class.new { include RSpec::Matchers; class_eval(src) }.new
        [-3,-1,0,1,5,8,9].product([-2,-1,0,1,5]).map { |v,n| obj.compare_arms(n).matches?(v) }
      end
      expected = [-3,-1,0,1,5,8,9].product([-2,-1,0,1,5]).map { |v,n| guard.call(v,n) ? v<9 : n<0 }
      assert_equal expected,run.call(source)
      proof = check_source(source)
      assert_equal "proved",proof["status"],proof.inspect[0,500]
      [source.sub("v<9","v<8"),source.sub("n<0","n<1")].each do |altered|
        refute_equal expected,run.call(altered)
        bad = check_source(source,compiled:RubyVM::InstructionSequence.compile(altered))
        assert_equal "unknown",bad["status"]
        assert_includes bad.fetch("diagnostic"),"error"
      end
    end
  end

  def test_short_circuit_mixed_literal_arms
    cases = {
      "if v>=n && v>0 then v<9 else false end" => ->(v,n) { v>=n && v>0 && v<9 },
      "if v<n || v>0 then true else n<0 end" => ->(v,n) { v<n || v>0 || n<0 },
      "if v<n || v>0 then true elsif n<0 then v==n else false end" =>
        ->(v,n) { v<n || v>0 || (n<0 && v==n) }
    }
    cases.each_with_index do |(expr,expected),i|
      body = i.zero? ? expr : "flag=#{expr}; flag"
      src = "RSpec::Matchers.define(:mixed_flag) { |n| match { |v| #{body} } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(src) }.new
      [-2,-1,0,1,8,9].product([-2,0,1,5,9]).each do |v,n|
        assert_equal expected.call(v,n),receiver.mixed_flag(n).matches?(v)
      end
      proof = check_source(src)
      assert_equal "proved",proof["status"],proof.inspect[0,460]
      altered = src.sub(/v<9|n<0/) { |term| term.sub(/\d/,"3") }
      refute_equal src,altered
      changed_receiver = Class.new { include RSpec::Matchers; class_eval(altered) }.new
      v,n = i.zero? ? [8,1] : [0,0]
      refute_equal expected.call(v,n),changed_receiver.mixed_flag(n).matches?(v)
      bad = check_source(src,compiled:RubyVM::InstructionSequence.compile(altered))
      assert_equal "unknown",bad["status"]
      assert_includes bad.fetch("diagnostic"),"error"
    end
  end

  def test_literal_choice_rejects_redirected_short_circuit
    model = RailsFormal::GenNestedMatcher
    ops = [[:putobject,true],[:branchif,:label_10],[:putobject,false],[:branchunless,:label_20],
           :label_10,[:putobject,true],[:leave],:label_20,[:putobject,false]]
    assert_equal "Or",model.terminal_tree(ops,1).fetch(:guard).fetch(:gate)
    [1,3].each do |index|
      modified = ops.dup
      modified[index] = [ops[index].first,:label_99]
      assert_raises(ArgumentError) { model.terminal_tree(modified,1) }
    end
    assert_raises(ArgumentError) { model.terminal_tree(ops.dup.tap { |a| a[4] = :label_20 },1) }
  end

  def test_nested_joined_choice_literals
    cases = {
      "if v<0 then false elsif v==0 then true else v>=n end" => ->(v,n) { v.zero? || (v>0 && v>=n) },
      "if v<0 then (n<0 ? true : false) else v>=n end" => ->(v,n) { v<0 ? n<0 : v>=n }
    }
    cases.each do |expr,expected|
      source = "RSpec::Matchers.define(:joined_flag) { |n| match { |v| flag=#{expr}; flag } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      (-2..2).to_a.product([-1,0,1]).each do |v,n|
        assert_equal expected.call(v,n),receiver.joined_flag(n).matches?(v)
      end
      result = check_source(source)
      assert_equal "proved",result["status"],result.inspect[0,450]
      altered = RubyVM::InstructionSequence.compile(source.sub("false","true "))
      assert_equal "unknown",check_source(source,compiled:altered)["status"]
    end
  end

  def test_nested_joined_choice_requires_a_common_store
    ops = [[:putobject,true],[:branchunless,:label_10],[:putobject,false],[:jump,:label_30],
           :label_10,[:putobject,false],[:branchif,:label_20],[:putobject,true],[:jump,:label_30],
           :label_20,[:putobject,false],:label_30]
    model = RailsFormal::GenNestedMatcher
    [[:jump,:label_10],[:jump,:label_20],[:jump,:label_31],[:leave]].each do |bad|
      [3,8].each do |i|
        assert_raises(ArgumentError) { model.joined_choice(ops.dup.tap { |a| a[i] = bad },1) }
      end
    end
    assert_equal "Choice",model.joined_choice(ops,1).fetch(:right).fetch(:gate)
  end

  def test_joined_choice_rejects_redirected_jump
    leaf = [[:putobject_INT2FIX_0_],[:putobject_INT2FIX_1_],[:opt_lt,{mid: :<,flag:16,orig_argc:1}]]
    prefix = leaf + [[:branchunless,:label_20]] + leaf
    suffix = [:label_20] + leaf + [:label_30,[:setlocal_WC_0,3],[:getlocal_WC_0,3]]
    model = RailsFormal::GenNestedMatcher
    assert_equal "Reload",model.joined_tail(prefix + [[:jump,:label_30]] + suffix,1)[:gate]
    [[:jump,:label_20],[:jump,:label_31],[:leave]].each do |bad|
      assert_raises(ArgumentError) { model.joined_tail(prefix + [bad] + suffix,1) }
    end
  end

  def test_joined_choice
    ternary = SOURCE.sub("a - b >= c * 2", "ok = a < 0 ? a >= b : a <= c; ok")
    result = check_source(ternary)
    assert_equal "proved", result["status"],result.inspect

    conditional = SOURCE.sub(
      "a - b >= c * 2",
      "ok = if a < 0 then a >= b else a <= c end; ok && b < c"
    )
    result = check_source(conditional)
    assert_equal "proved", result["status"],result.inspect

    wrong_slot = conditional.sub("; ok &&", "; a  &&")
    compiled = RubyVM::InstructionSequence.compile(wrong_slot)
    assert_equal "unknown", check_source(conditional, compiled: compiled)["status"]
  end

  def test_terminal_choices
    cases = [
      "a < 0 ? a >= b : a <= c",
      "if a - b >= c * 2; a >= b; else; a <= c; end",
      "unless a - b < c * 2; a <= c; else; a >= b; end",
      "if a - b < c * 2; b == c; elsif a - b >= c * 2; a >= b; else; a <= c; end"
    ]

    cases.each do |expr|
      source = SOURCE.sub("a - b >= c * 2", expr)
      result = check_source(source)
      assert_equal "proved", result["status"], [expr,result].inspect
    end

    original = "a < 0 ? a >= b : a <= c"
    swapped = "a < 0 ? a <= c : a >= b"
    assert_equal original.length, swapped.length

    compiled = RubyVM::InstructionSequence.compile(SOURCE.sub("a - b >= c * 2", swapped))
    source = SOURCE.sub("a - b >= c * 2", original)
    assert_equal "unknown", check_source(source, compiled: compiled)["status"]
  end

  def test_mixed_gates_preserve_grouping
    grouped = "(a >= b && a <= c) || a == 0"
    ungrouped = "a >= b && (a <= c || a == 0)"
    assert_equal grouped.length, ungrouped.length

    grouped_source = SOURCE.sub("a - b >= c * 2", grouped)
    ungrouped_source = SOURCE.sub("a - b >= c * 2", ungrouped)

    assert_equal "proved", check_source(ungrouped_source)["status"]
    assert_equal "proved", check_source(grouped_source)["status"]
    assert_equal "unknown", check_source(grouped_source, compiled: RubyVM::InstructionSequence.compile(ungrouped_source))["status"]
  end

  def test_short_circuit_control_integrity
    source = SOURCE.sub("a - b >= c * 2","a >= b && a <= c && b < c")
    result = check_source(source)
    assert_equal "proved",result["status"],result.inspect
    other = source.gsub("&&","||")
    assert_equal "unknown",check_source(source,compiled: RubyVM::InstructionSequence.compile(other))["status"]
    ops = [[:putobject_INT2FIX_0_],[:dup],[:branchunless,:label_7],[:pop],[:putobject_INT2FIX_1_],:label_9]
    assert_raises(ArgumentError) { RailsFormal::GenNestedMatcher.tail_groups(ops,1) }
  end

  def test_gen_nested_law_and_certificate
    require_relative "../lib/rails_formal/gen_nested_law"
    samples = [-1,0,1].repeated_permutation(3).to_a

    [
      ["a >= b && a <= c", "and", [[0, 1, -1, 0], [0, -1, 0, 1]]],
      ["a < b || a > c", "or", [[-1,-1,1,0], [-1,1,0,-1]]]
    ].each_with_index do |(expr, connective, candidate), index|
      text = SOURCE.sub("a - b >= c * 2", expr)
      text = RailsFormal::GenNestedMatcher.certificate(text,nil)
      expected = samples.map do |a,b,c|
        [[a,b,c],connective == "and" ? a.between?(b,c) : !a.between?(b,c)]
      end

      Dir.mktmpdir do |dir|
        result = RailsFormal::GenNestedLaw.check(
          text, expected, 3, { connective => candidate }, dir, "gen-nested-matcher-#{index}"
        )

        assert_equal "proved", result["status"], result.inspect
      end
    end
  end

  def test_product_equality
    source = SOURCE.sub("a - b >= c * 2", "a == b * c")
    samples = [[[6,2,3],true],[[5,2,3],false],[[7,2,3],false],[[-6,-2,3],true]]
    text = RailsFormal::GenNestedMatcher.certificate(source, nil)
    require_relative "../lib/rails_formal/gen_nested_law"

    Dir.mktmpdir do |dir|
      candidate = { "eq" => [[1, 0], [-1, 2, 1]] }
      id = "product_equality"
      result = RailsFormal::GenNestedLaw.check(text, samples, 3, candidate, dir, id)
      assert_equal "proved", result["status"], result.inspect

      bound = RailsFormal::GenNestedMatcher.certificate(source.sub("a == b", "a >= b"),nil)
      ge = {"ge"=>[[1,0],[-1,1,2]]}
      rows = samples.map { |(x,b,c),_| [[x,b,c],x >= b*c] }
      check = RailsFormal::GenNestedLaw.check(bound,rows,3,ge,dir,"bound")
      assert_equal "proved", check["status"], check.inspect

      malformed_keys = { "eq; injection" => [[1, 0]] }
      malformed_result = RailsFormal::GenNestedLaw.check(text, samples, 3, malformed_keys, dir, id)
      assert_equal "unknown", malformed_result["status"]

      malformed_indices = { "eq" => [[1, 99], [-1, 1, 2]] }
      malformed_index_result = RailsFormal::GenNestedLaw.check(text, samples, 3, malformed_indices, dir, id)
      assert_equal "unknown", malformed_index_result["status"]
    end
  end

  def test_inferred_law
    require_relative "../lib/rails_formal/gen_nested_runtime"
    require_relative "../lib/rails_formal/gen_nested_law"
    Dir.mktmpdir do |dir|
      text = RailsFormal::GenNestedMatcher.certificate(SOURCE,nil)
      good = [[[7,1,3],true], [[6,1,3],false]]
      coefficients = [0,1,-1,-2]
      [coefficients,[-7,1,0,0],nil,[0,1,"-1; injection", -2]].each_with_index do |values,i|
        result = RailsFormal::GenNestedLaw.check(text,good,3,values,dir,i)
        expected = i.zero? ? "proved" : "unknown"
        assert_equal expected,result["status"],result.inspect
        if i == 1
          evidence = result.fetch("counterexample")
          assert_equal "proved", evidence["status"], evidence.inspect
          x, low, high = evidence.fetch("inputs")
          assert_equal x-low >= high*2, evidence["actual"]
          assert_equal x >= 7, evidence["predicted"]
          refute_equal evidence["actual"], evidence["predicted"]
        end
        assert_equal "proved", result.dig("instances","status") if i < 2
      end
    end
  end

  def test_observation_counterexamples
    require_relative "../lib/rails_formal/gen_nested_runtime"
    Dir.mktmpdir do |dir|
      text = RailsFormal::GenNestedMatcher.certificate(SOURCE,nil)
      good = [[[7,1,3],true], [[6,1,3],false]]
      [good, [[[7,1,3],false]], [[[6,3,1],false]], [], [[[7,1],true]], [[[7,1,"3"],true]]].each_with_index do |samples,i|
        result = RailsFormal::GenNestedRuntime.check_samples(text,samples,3,dir,i)
        assert_equal i.zero? ? "proved" : "unknown",result["status"],result.inspect
      end
    end
  end

  def test_noninteger_runtime_does_not_inherit_integer_proof
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root,"float_spec.rb"), <<~RUBY)
        eval(#{SOURCE.dump})
        RSpec.describe "float" do
          it { expect(7.5).to example_probe(1,3) }
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      assert_equal 0, report.dig("runtime","exit_code")
      row = report["matchers"].first
      assert_equal "proved", row["status"]
      assert_equal "returned", row["execution"]
      assert_equal [[nil,true]], row["samples"]
      assert_equal "unknown", row.dig("observation_check","status")
      assert_equal "unknown", report["status"]
    end
  end

  def test_ambiguous_eval_runtime
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root,"ambiguous_spec.rb"), <<~RUBY)
        if RUBY_VERSION
          eval(#{SOURCE.dump})
        else
          eval(#{SOURCE.dump})
        end
        RSpec.describe "dynamic" do
          it { expect(7).to example_probe(1,3) }
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(root,root,runtime:true)
      assert_equal 0,report.dig("runtime","exit_code")
      assert_equal 2,report.dig("runtime","ambiguous_sites")
      assert_equal %w[unknown unknown],report["matchers"].map { |r| r["execution"] }
    end
  end

  def test_failing_rspec_does_not_confirm_execution
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root,"failed_spec.rb"), <<~RUBY)
        eval(#{SOURCE.dump})
        RSpec.describe "dynamic" do
          it { expect(6).to example_probe(1,3) }
        end
      RUBY
      out = File.join(root,"results")
      _, status = Open3.capture2e(RbConfig.ruby, File.expand_path("../tools/gen_nested_assign.rb",__dir__),
                                  "--matcher-app","--runtime",root,out)
      refute status.success?
      report = JSON.parse(File.binread(File.join(out,"report.json")))
      assert_equal 1,report.dig("runtime","exit_code")
      assert_equal "unknown",report["status"]
      assert_equal "proved",report["matchers"].first["status"]
      assert_equal "unknown",report["matchers"].first["execution"]
    end
  end

  def test_named_eval
    template = "RSpec::Matchers.define(:%{name}) { |n| match { |x| a=x+%<bias>d; a>=n } } # %% %{name}"
    Dir.mktmpdir do |dir|
      input = "raise 'never execute'\nname = flag ? 'upper' : 'lower'\neval(format(#{template.dump}, name: name, bias: 2))"
      File.binwrite(File.join(dir,"rules.rb"),input)
      report = RailsFormal::GenNestedMatcherApp.check(dir,dir)
      assert_equal "proved",report["status"],report.inspect
      assert_equal "unknown",report["whole_program"]
      expected = %w[upper lower].map { |name| Digest::SHA256.hexdigest(template % {name:name,bias:2}) }
      assert_equal expected.sort,report["matchers"].map { |r| r["sha256_source"] }.sort
      assert report["matchers"].all? { |r| r["execution"]=="unknown" }
    end
  end

  def test_named_eval_format_bytes
    template = "v = %<n>d # %% %<word>s %{word}"
    [-7,0,13].product(["alpha","%{n}","a%b"]).each do |n,word|
      args = {n:n,word:word}
      ["#{template.dump} % #{args.inspect}", "sprintf(#{template.dump}, #{args.inspect})"].each do |expr|
        scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
        scan.scan("eval(#{expr})","probe.rb")
        errors = []
        texts = []
        scan.each_candidate(errors) { |_,text,_| texts << text }
        assert_empty errors
        assert_equal [format(template,args)],texts
      end
    end
  end

  def test_named_eval_stored_fields
    template = "RSpec::Matchers.define(:%{name}) { |n| match { |x| a=x+%<bias>d; a>=n } }"
    input = <<~RUBY
      raise "do not execute"
      if flag
        fields = {name: "upper", bias: 3}
      else
        fields = {name: "lower", bias: 7}
      end
      eval(#{template.dump} % fields)
    RUBY
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"rules.rb"),input)
      report = RailsFormal::GenNestedMatcherApp.check(dir,dir)
      assert_equal "proved",report["status"],report.inspect
      expected = [{name:"upper",bias:3},{name:"lower",bias:7}].map { |h| Digest::SHA256.hexdigest(template % h) }
      assert_equal expected.sort,report["matchers"].map { |r| r["sha256_source"] }.sort
      assert report["matchers"].all? { |r| r["execution"]=="unknown" }
    end
  end

  def test_named_eval_stored_mutations
    ["fields[:x]='b'", "fields.replace(other)", "change(fields)", "fields=input"].each do |change|
      scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
      scan.scan("fields={x:'a'}; #{change}; eval(format('%{x}',fields))","probe.rb")
      errors = []
      scan.each_candidate(errors) { flunk change }
      assert_equal ["unresolved_eval"],errors.map { |e| e["reason"] }
    end
  end

  def test_named_eval_reassignment_and_snapshot
    scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
    scan.scan("x='old'; fields={x:x}; x='new'; eval(sprintf('%{x}',fields))","probe.rb")
    texts,errors = [],[]
    scan.each_candidate(errors) { |_,text,_| texts << text }
    assert_empty errors
    assert_equal ["old"],texts
    scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
    scan.scan("fields={x:'old'}; fields={x:'new'}; eval('%{x}' % fields)","probe.rb")
    texts = []
    scan.each_candidate(errors) { |_,text,_| texts << text }
    assert_empty errors
    assert_equal ["new"],texts
  end

  def test_named_eval_merge
    base = {name:"old",bias:2}
    extra = {name:"other",bias:7}
    template = "value = %<bias>d # %{name}"
    [
      ["base.merge(extra, bias: 9)",base.merge(extra,bias:9)],
      ["{**extra, **base}",{**extra,**base}],
      ["{**base, name: 'updated', **{bias: 4}}",{**base,name:"updated",**{bias:4}}],
      ["base.merge(extra).merge(name: 'last')",base.merge(extra).merge(name:"last")]
    ].each do |expr,expected|
      ["eval(format(#{template.dump}, #{expr}))","fields=#{expr}; eval(#{template.dump} % fields)"].each do |code|
        scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
        scan.scan("base=#{base.inspect}; extra=#{extra.inspect}; #{code}","probe.rb")
        errors,texts = [],[]
        scan.each_candidate(errors) { |_,text,_| texts << text }
        assert_empty errors,code
        assert_equal [template % expected],texts
      end
    end
  end

  def test_named_eval_merge_unknown
    ["base.merge(input)","base.merge!(x:'b')","base.merge({x:'b'}) { |k,a,b| a }",
     "{**base, **input}", "base&.merge(x:'b')"].each do |expr|
      scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
      scan.scan("base={x:'a'}; eval('%{x}' % #{expr})","probe.rb")
      errors = []
      scan.each_candidate(errors) { flunk expr }
      assert_equal ["unresolved_eval"],errors.map { |e| e["reason"] }
    end
  end

  def test_named_eval_update
    template = "value = %<bias>d # %{name}"
    source = <<~RUBY
      def build(flag)
        fields = {name: "old", bias: 0}
        snapshot = fields.merge({})
        if flag
          fields.merge!({bias: 2}, name: "upper")
        else
          fields.update(name: "lower", bias: 7)
        end
        fields.update({**fields})
        eval(format(#{template.dump}, fields))
      end
    RUBY
    scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
    scan.scan(source,"probe.rb")
    errors,texts = [],[]
    scan.each_candidate(errors) { |_,text,_| texts << text }
    assert_empty errors
    assert_equal ["value = 2 # upper","value = 7 # lower"],texts.sort
    scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
    scan.scan(source.sub(", fields)",", snapshot)"),"probe.rb")
    texts = []
    scan.each_candidate(errors) { |_,text,_| texts << text }
    assert_empty errors
    assert_equal ["value = 0 # old"],texts
  end

  def test_named_eval_update_unknown
    ["if flag; fields.merge!(x: 'b'); end", "fields.merge!(input)", "fields.update(x: input)", "fields.merge!(x:'b') { |_,a,b| a }",
     "fields&.update(x:'c')", "other=fields; other.update(x:'c')"].each do |mutation|
      scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
      scan.scan("fields={x:'a'}; #{mutation}; eval('%{x}' % fields)","probe.rb")
      errors = []
      scan.each_candidate(errors) { flunk mutation }
      assert_equal ["unresolved_eval"],errors.map { |e| e["reason"] }
    end
  end

  def test_named_eval_key_changes
    source = <<~RUBY
      def build(flag)
        fields = {name: "old", bias: 0}
        fields.delete(:name)
        if flag
          fields.store(:name,"upper")
          fields.store(:bias,4)
        else
          fields.replace({name: "lower", bias: 7})
        end
        eval(format("value = %<bias>d # %{name}",fields))
      end
    RUBY
    scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
    scan.scan(source,"probe.rb")
    errors,texts = [],[]
    scan.each_candidate(errors) { |_,text,_| texts << text }
    assert_empty errors
    assert_equal ["value = 4 # upper","value = 7 # lower"],texts.sort
  end

  def test_named_eval_key_unknown
    ["fields.delete(:x)", "fields.replace({y: 2})", "fields.store(key,1)",
     "fields.store(:x,input)", "fields.delete(:y) { change(fields) }",
     "fields.store(:x,1,2)", "fields.delete(:x,:y)"].each do |change|
      scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
      scan.scan("fields={x:0}; #{change}; eval('a=%{x}' % fields)","probe.rb")
      errors = []
      scan.each_candidate(errors) { flunk change }
      assert_equal ["unresolved_eval"],errors.map { |e| e["reason"] }
    end
  end

  def test_named_eval_unknown
    ["eval('%{missing}' % {other: 'x'})","eval(format('%{x}', x: input))",
     "eval(sprintf('%<x>10000000s', x: 'x'))","eval('%{x}' % {**input})"].each do |source|
      scan = RailsFormal::GenNestedMatcherApp::CandidateScan.new
      scan.scan(source,"probe.rb")
      errors = []
      scan.each_candidate(errors) { flunk source }
      assert_equal ["unresolved_eval"],errors.map { |e| e["reason"] }
    end
  end

  def test_eval_candidates
    Dir.mktmpdir do |dir|
      alt = SOURCE.sub("example_probe","other_probe").sub(">=", "<=")
      input = "raise 'never execute'\neval(flag ? #{SOURCE.dump} : #{alt.dump})"
      File.binwrite(File.join(dir,"rules.rb"),input)
      report = RailsFormal::GenNestedMatcherApp.check(dir,dir)
      rows = report.fetch("matchers")
      assert_equal %w[example_probe other_probe], rows.map { |r| r["name"] }
      assert_equal %w[proved proved], rows.map { |r| r["status"] }, report.inspect
      assert_equal [SOURCE,alt].map { |v| Digest::SHA256.hexdigest(v) }, rows.map { |r| r["sha256_source"] }
      rows.each do |row|
        assert_equal "unknown", row["execution"]
        assert_equal 2, row.dig("eval_site","line")
        assert_equal Digest::SHA256.hexdigest(input), row.dig("eval_site","sha256_parent")
      end
    end
  end

  def test_eval_branches_match_real_rspec
    Dir.mktmpdir do |dir|
      other = SOURCE.sub(">=", "<")
      spec = File.join(dir,"branch_spec.rb")
      File.binwrite(spec, <<~RUBY)
        eval(ENV["UPPER"] ? #{SOURCE.dump} : #{other.dump})
        RSpec.describe "selected matcher" do
          it { expect(7).to example_probe(1,3) } if ENV["UPPER"]
          it { expect(6).to example_probe(1,3) } unless ENV["UPPER"]
        end
      RUBY
      report = RailsFormal::GenNestedMatcherApp.check(dir,dir)
      assert_equal %w[proved proved], report["matchers"].map { |r| r["status"] }
      assert_equal "unknown", report["whole_program"]
      [nil,"1"].each do |flag|
        text,status = Open3.capture2e({"UPPER"=>flag},RbConfig.ruby,"-S","rspec",spec)
        assert status.success?,text
        assert_includes text,"1 example, 0 failures"
      end
    end
  end

  def test_partial_eval_discovery
    Dir.mktmpdir do |dir|
      nested = "class_eval(#{SOURCE.dump})"
      File.binwrite(File.join(dir,"rules.rb"),"eval(#{nested.dump}); eval(input); eval('def (')")
      report = RailsFormal::GenNestedMatcherApp.check(dir,dir)
      assert_equal "unknown", report["status"]
      assert_equal ["proved"], report["matchers"].map { |r| r["status"] }
      assert_equal "class_eval", report["matchers"].first.dig("eval_site","kind")
      assert_equal %w[unresolved_eval invalid_candidate], report["errors"].map { |e| e["reason"] }
    end
  end

  def test_matcher_app
    Dir.mktmpdir do |root|
      out = File.join(root, "proofs")
      Dir.mkdir(out)
      Dir.mkdir(File.join(root,"spec"))
      first = "raise 'do not execute'\n" + SOURCE + "RSpec.describe('probe') { it { raise } }\n"
      File.binwrite(File.join(root,"spec","a.rb"), first.gsub("\n","\r\n"))
      second = "module Support\n" + SOURCE.sub("example_probe","nested_probe") + "end\n"
      File.binwrite(File.join(root,"spec","b.rb"), second + SOURCE.sub(":example_probe","make_name()"))
      result = RailsFormal::GenNestedMatcherApp.check(root, out)
      assert_equal "unknown", result["status"]
      rows = result.fetch("matchers")
      assert_equal ["example_probe","nested_probe",nil], rows.map { |row| row["name"] }
      assert_equal %w[proved proved unknown], rows.map { |row| row["status"] }, rows.inspect
      assert_equal 2, rows.filter_map { |row| row["file"] }.uniq.size
      assert_equal Digest::SHA256.file(File.join(root,"spec","a.rb")).hexdigest, rows.first["sha256_source"]
      rows.first(2).each do |row|
        assert_equal row["sha256"], Digest::SHA256.file(File.join(out,row["file"])).hexdigest
      end
    end
  end

  def test_empty_or_invalid_app
    Dir.mktmpdir do |root|
      assert_equal "unknown", RailsFormal::GenNestedMatcherApp.check(root,root)["status"]
      File.write(File.join(root,"broken.rb"), "def (")
      result = RailsFormal::GenNestedMatcherApp.check(root,root)
      assert_equal "unknown",result["status"]
      assert_equal ["broken.rb"],result["errors"].map { |row| row["path"] }
    end
  end

  def test_matcher_app_cli_tracks_same_line_definitions
    Dir.mktmpdir do |root|
      src = SOURCE.tr("\n",";").sub("|low, high|;", "|low, high|").sub("|x|;", "|x|")
      File.binwrite(File.join(root,"rules.rb"), src + src.sub("example_probe","another_probe"))
      out = File.join(root, "certificates")
      text, status = Open3.capture2e(RbConfig.ruby,File.expand_path("../tools/gen_nested_assign.rb",__dir__),
                                     "--matcher-app",root,out)
      assert status.success?, text
      report = JSON.parse(File.binread(File.join(out,"report.json")))
      assert_equal "unknown",report["whole_program"]
      assert_equal ["example_probe","another_probe"], report["matchers"].map { |r| r["name"] }
      assert_equal [0,src.bytesize], report["matchers"].map { |r| r["column"] }
    end
  end

  def test_matcher_cli
    Dir.mktmpdir do |dir|
      input = File.join(dir,"matcher.rb")
      output = File.join(dir,"proof")
      File.binwrite(input,SOURCE)
      text, status = Open3.capture2e(RbConfig.ruby,File.expand_path("../tools/gen_nested_assign.rb",__dir__),
                                     "--matcher",input,output)
      assert status.success?, text
      report = JSON.parse(File.binread(File.join(output,"report.json")))
      assert_equal "proved", report["status"]
      assert_equal Digest::SHA256.file(input).hexdigest, report["sha256_source"]
      assert_includes File.read(File.join(output,report["file"])), "theorem nestedMatcherTranslation"
    end
  end

  def test_rejects_unsupported
    [SOURCE.sub("x, [low, high]", "x, high"), SOURCE.sub("a - b", "puts(a)"),
     SOURCE.sub("a - b", "low = a; a - b"), SOURCE.sub("|x|", "|x=0|")].each do |bad|
      assert_equal "unknown", check_source(bad)["status"]
    end
  end
end
