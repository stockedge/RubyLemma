require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalRangeGuardTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def choose_range(x)
      eval((-2...4).include?(x) ? "x + 13" : "x - 17")
    end
    def choose_member(x)
      eval((0..10).member?(x) ? "x * 2" : "x - 4")
    end
    RSpec.describe "range eval selection" do
      it do
        expect(choose_range(-2)).to eq(11)
        expect(choose_range(4)).to eq(-13)
        expect(choose_member(10)).to eq(20)
        original = Range.instance_method(:member?)
        begin
          Range.alias_method(:member?, :cover?)
          expect(choose_member(10)).to eq(20)
        ensure
          Range.define_method(:member?, original)
        end
      end
    end
  RUBY

  def test_integer_step_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","steps_spec.rb"),<<~'RUBY')
        def select_step(x)
          eval(x.succ.next < (1-x).pred ? "x + 7" : "x - 2")
        end
        RSpec.describe "steps" do
          it do
            expect(select_step(-3)).to eq(4)
            original = Integer.instance_method(:pred)
            begin
              Integer.define_method(:pred) { self - 1 }
              expect(select_step(-3)).to eq(4)
            ensure
              Integer.define_method(:pred,original)
            end
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed unknown],events.map { |e| e.dig("eval_selection","status") },events.map { |e| e["eval_selection"] }.inspect
      choice = doc.fetch("units").first.fetch("dynamic").first.fetch("selected_eval")
      assert_equal "proved",choice["model_status"],choice.inspect
      assert_equal "proved",choice["replay_status"],choice.inspect
      %w[succ next pred].each { |name| assert_includes events.first.dig("guard_frame","dispatch"),"Integer##{name}" }
      assert_equal "changed_dispatch",events.last.dig("eval_selection","reason")
      assert_equal %w[matched unobserved],doc.fetch("eval_frame_candidates").map { |r| r["instruction_comparison"] }.sort
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_signed_dispatch_rejects_redefined_identity_and_negation
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","signed_spec.rb"),<<~'RUBY')
        def signed_choice(x,y)
          eval(+x < -y ? "x + 7" : "x - 2")
        end
        RSpec.describe "signed guards" do
          it do
            expect(signed_choice(2,-3)).to eq(9)
            begin
              Integer.define_method(:+@) { self }
              expect(signed_choice(2,-3)).to eq(9)
            ensure
              Integer.remove_method(:+@)
            end
            original = Integer.instance_method(:-@)
            begin
              Integer.define_method(:-@) { 0 - self }
              expect(signed_choice(2,-3)).to eq(9)
            ensure
              Integer.define_method(:-@,original)
            end
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed unknown unknown],events.map { |e| e.dig("eval_selection","status") }
      events.drop(1).each { |e| assert_equal "changed_dispatch",e.dig("eval_selection","reason") }
      %w[Numeric#+@ Integer#-@].each { |m| assert_includes events.first.dig("guard_frame","dispatch"),m }
      site = doc.fetch("units").flat_map { |u| u.fetch("dynamic") }.find { |s| s["candidate_guards"] }
      %w[guard_partition guard_correspondence guard_bytecode].each do |key|
        assert_equal "proved",site.dig(key,"status"),site[key].inspect
      end
      assert_equal %w[matched unobserved],doc.fetch("eval_frame_candidates").map { |r| r["instruction_comparison"] }.sort
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_complement_native_dispatch_and_unobserved_arm
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","invert_spec.rb"),<<~'RUBY')
        def invert_choice(x)
          eval(~x < x ? "x + 7" : "x - 2")
        end
        RSpec.describe "integer complement" do
          it do
            expect(invert_choice(2)).to eq(9)
            original = Integer.instance_method(:~)
            begin
              Integer.define_method(:~) { -self - 1 }
              expect(invert_choice(2)).to eq(9)
            ensure
              Integer.define_method(:~,original)
            end
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed unknown],events.map { |e| e.dig("eval_selection","status") }
      assert_includes events.first.dig("guard_frame","dispatch"),"Integer#~"
      site = doc.fetch("units").flat_map { |unit| unit.fetch("dynamic") }.find { |s| s["candidate_guards"] }
      %w[guard_partition guard_correspondence guard_bytecode].each do |key|
        assert_equal "proved",site.dig(key,"status"),site[key].inspect
      end
      assert_equal "changed_dispatch",events.last.dig("eval_selection","reason")
      assert_equal %w[matched unobserved],doc.fetch("eval_frame_candidates").map { |r| r["instruction_comparison"] }.sort
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_magnitude_native_dispatch_and_unobserved_arm
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","abs_spec.rb"),<<~'RUBY')
        def distance(x)
          eval(x.abs < (x+7).magnitude ? "x + 7" : "x - 2")
        end
        RSpec.describe "distance" do
          it do
            expect(distance(-3)).to eq(4)
            original = Integer.instance_method(:abs)
            begin
              Integer.define_method(:abs) { self < 0 ? -self : self }
              expect(distance(-3)).to eq(4)
            ensure
              Integer.define_method(:abs,original)
            end
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed unknown],events.map { |e| e.dig("eval_selection","status") },events.map { |e| e["eval_selection"] }.inspect
      assert_includes events.first.dig("guard_frame","dispatch"),"Integer#magnitude"
      assert_equal "changed_dispatch",events.last.dig("eval_selection","reason")
      assert_equal %w[matched unobserved],doc.fetch("eval_frame_candidates").map { |r| r["instruction_comparison"] }.sort
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_replaced_range_method_is_not_native_evidence
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","dispatch_spec.rb"),<<~'RUBY')
        def install(x)
          eval((0..10).member?(x) ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "dispatch" do
          it do
            install(10)
            original = Range.instance_method(:member?)
            begin
              Range.alias_method(:member?, :cover?)
              install(10)
            ensure
              Range.define_method(:member?, original)
            end
            expect(value(3)).to eq(4)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed unknown],events.map { |e| e.dig("guard_execution","status") }
      assert_equal "changed_dispatch",events.last.dig("guard_execution","reason")
    end
  end

  def test_unobserved_arm_has_only_model_evidence
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","range_spec.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      assert_equal "unknown",doc["whole_program"]
      rows = doc.fetch("eval_frame_candidates")
      runtime = doc.fetch("runtime")
      events = runtime.fetch("events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed observed observed unknown],events.map { |e| e.dig("eval_selection","status") }
      assert_equal "changed_dispatch",events.last.dig("eval_selection","reason")
      assert_equal "proved",events.last.dig("eval_scope","status")
      assert_equal ["unknown"]*4,events.map { |e| e.dig("candidate_binding","status") }
      first = events.first
      assert_equal first.dig("eval_scope","instruction_sha256"),first.dig("eval_selection","instruction_sha256")
      check = lambda do |reason,&mutate|
        copy = Marshal.load(Marshal.dump(first))
        mutate.call(copy)
        RailsFormal::GenEvalObservation.bind(doc["units"],runtime.merge("events"=>[copy]),rows)
        assert_equal({"status"=>"unknown","reason"=>reason},copy["eval_selection"])
      end
      check.call("different_instructions") { |e| e["eval_scope"]["instruction_sha256"] = "wrong" }
      check.call("different_runtime_unit") { |e| e["unit"] = events[1]["unit"] }
      check.call("different_iseq") { |e| e["guard_frame"]["iseq_sha256"] = "wrong" }
      check.call("incomplete_tests") { |e| e["guard_frame"]["tests"].clear }
      check.call("selection_mismatch") { |e| e["guard_frame"]["tests"] = events[1]["guard_frame"]["tests"] }
      assert_equal %w[matched matched matched unobserved],rows.map { |r| r["instruction_comparison"] }.sort
      assert_equal ["proved"]*4,rows.map { |r| r["model_status"] }
      choices = doc["units"].first["dynamic"].map { |s| s.fetch("selected_eval") }
      assert_equal ["proved"]*2,choices.map { |r| r["model_status"] },choices.inspect
      assert_equal ["proved"]*2,choices.map { |r| r["replay_status"] },choices.inspect
    end
  end
end
