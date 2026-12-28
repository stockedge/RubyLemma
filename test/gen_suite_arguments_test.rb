# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_suite_arguments"

class GenSuiteArgumentsTest < Minitest::Test
  def test_loop_local_and_signed_matcher_argument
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

      File.write(File.join(spec_dir, "probe_spec.rb"), <<~'RUBY')
        require_relative '../matcher'

        RSpec.describe "probe" do
          it do
            x = 0
            while x < 4
              x += 1
            end
            expect(x).to probe(x + 4)
          end
          it do

            y = 0
            until y <= -5
              y -= 1
            end
            expect(y).not_to probe(y / -2)
          end
        end
      RUBY

      report = RailsFormal::GenSuiteArguments.check(dir, root, seed: 42) { [4, 1, -1] }

      assert_equal "proved", report["status"], report.inspect
      assert_equal [[4,8],[-5,2]],report["files"].first["vectors"]
      text = File.binread(File.join(root,report["files"].first["file"]))
      forged = text.sub("matcherArg0_0 = some (8)","matcherArg0_0 = some (7)")
      refute_equal text,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(root,"changed.lean",forged)["status"]
    end
  end
end
