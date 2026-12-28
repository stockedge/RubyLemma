# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/gen_suite_law"

class GenSuiteLawTest < Minitest::Test
  def test_guarded_proposal_through_runtime_and_suite_implications
    require_relative "../lib/rails_formal/gen_boundary_proposal"
    definition = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v*2+4; if v==215 then a>=n*3+8 else a>=n*3 end } }"
    Dir.mktmpdir do |dir|
      root = File.join(dir,"project")
      FileUtils.mkdir_p(File.join(root,"spec"))
      File.binwrite(File.join(root,"spec","probe_spec.rb"),<<~RUBY)
        #{definition}
        RSpec.describe "guarded" do
          it { expect(1).to probe(2) }
          it { expect(1).not_to probe(3) }
        end
      RUBY
      text = RailsFormal::GenNestedMatcher.certificate(definition,nil)
      calls = 0
      provider = RailsFormal::GenBoundaryProposal.for_model(text) do |rows|
        calls += 1
        assert_equal 2,rows.size
        [4,2,-3]
      end
      report = RailsFormal::GenSuiteLaw.check(root,dir,seed:400,&provider)
      assert_equal "proved",report["status"],report.inspect[0,500]
      assert_equal 1,calls
      assert_equal 0,report.dig("suite","exit_code")
      law = report.dig("generalization","matchers",0,"law")
      assert_equal "proved",law.dig("history",0,"counterexample","status")
      assert_equal [0,1],report.dig("implications",0,"examples").sort
      assert_equal "proved",report.dig("implications",0,"status")
    end
  end

  def test_same_input_swapped_arguments_and_loop_arithmetic
    Dir.mktmpdir do |dir|
      root = File.join(dir,"project")
      FileUtils.mkdir_p(File.join(root,"spec"))
      path = File.join(root,"spec","probe_spec.rb")
      src = <<~'RUBY'
        RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; a>=n } }
        RSpec.describe "same" do
          it { expect(5).to probe(1) }; it { expect(5).to probe(2) }
        end
      RUBY
      File.binwrite(path,src.sub('it {','def probe(n); super(3-n); end; it {'))
      swapped = RailsFormal::GenSuiteLaw.check(root,dir){[4,1,-1]}
      assert_equal 0,swapped.dig("suite","exit_code")
      assert_equal "unknown",swapped["status"]
      File.binwrite(path,src.sub("expect(5).to probe(1)","x=0; while x<5; x+=1; end; expect(x).to probe(x>0 ? x-4 : 0)"))
      proof = RailsFormal::GenSuiteLaw.check(root,dir){[4,1,-1]}
      assert_equal "proved",proof["status"],proof.inspect
      lean = File.binread(File.join(dir,proof["implications"].first["file"]))
      assert_includes lean,"SuiteInput.replay_matcherArg0_0"
      assert_includes lean,"theorem argumentCompilation0"
      altered = lean.sub(/(theorem argumentCompilation0.*?)[.]sub/m,'.add')
      refute_equal lean,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_opcode.lean",altered)["status"]
      changed = lean.sub("matcherArg0_0 = some (1)","matcherArg0_0 = some (2)")
      refute_equal lean,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed_argument.lean",changed)["status"]
    end
  end

  def test_multiple_computed_arguments_with_to_not
    Dir.mktmpdir do |dir|
      root = File.join(dir,"project")
      FileUtils.mkdir_p(File.join(root,"spec"))
      File.binwrite(File.join(root,"spec","multi_spec.rb"),<<'SPEC')
RSpec::Matchers.define(:range_probe) do |low, high|
  match do |x|
    a, (b, c) = x, [low, high]
    a - b >= c * 2
  end
end
RSpec.describe "multi" do
  it { x=7; expect(x).to range_probe(x-6,x / 2) }
  it { x=6; expect(x).to_not range_probe(x-5,-x / -2) }
end
SPEC
      report = RailsFormal::GenSuiteLaw.check(root,dir){[0,1,-1,-2]}
      assert_equal "proved",report["status"],report.inspect
      assert_equal [[7,1,3],[6,1,3]],report["arguments"].first["vectors"]
    end
  end

  def test_proves_generated_spec_laws_and_reports_whole_program_as_unknown
    Dir.mktmpdir do |root|
      dir = File.join(root, "project")
      spec_dir = File.join(dir, "spec")
      FileUtils.mkdir_p(spec_dir)

      File.write(File.join(dir, "matcher.rb"), <<~'RUBY')
        RSpec::Matchers.define(:probe) do |n|
          match do |v|
            a = v + 4
            a >= n
          end
        end
      RUBY

      File.write(File.join(spec_dir, "first_spec.rb"), <<~'RUBY')
        require_relative '../matcher'

        RSpec.describe "probe with to" do
          it { x=0; while x<4; x+=1; end; expect(x).to probe(8) }
        end
      RUBY

      File.write(File.join(spec_dir, "second_spec.rb"), <<~'RUBY')
        require_relative '../matcher'

        RSpec.describe "probe with not_to" do
          it { x=0; until x<=-5; x-=1; end; expect(x).not_to probe(0) }
        end
      RUBY

      result = RailsFormal::GenSuiteLaw.check(dir, root, seed: 42) { [4, 1, -1] }

      assert_equal "proved", result["status"], result.inspect
      assert_equal 2,result["implications"].size
      artifact = result["implications"].first.fetch("file")
      lean = File.binread(File.join(root,artifact))
      assert_includes lean,"suiteExpectation0"
      forged = lean.sub("= some true := by\n  rw [SuiteInput","= some false := by\n  rw [SuiteInput")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(root,"forged.lean",forged)["status"]
      assert_equal "unknown", result["whole_program"], result.inspect
    end
  end
end
