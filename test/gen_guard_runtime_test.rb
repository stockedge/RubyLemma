require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenGuardRuntimeTest < Minitest::Test
  def test_operands_and_locations
    compile = lambda do |literal,path|
      code = RubyVM::InstructionSequence.compile("def f(x); eval(x < #{literal} ? 'a' : 'b'); end",path,path)
      method = nil
      code.each_child { |child| method = child.to_a }
      RailsFormal::GenGuardRuntime.digest(method)
    end
    assert_equal compile.call("1","first.rb"),compile.call("1","second.rb")
    refute_equal compile.call("1","first.rb"),compile.call("2","first.rb")
  end

  def test_arithmetic_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","shift_spec.rb"),<<~'RUBY')
        def shifted(x)
          eval(20 - (x + 2) * 2 <= 6 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "integer guard" do
          it do
            shifted(4)
            expect(value(0)).to eq(2)
            shifted(5)
            expect(value(0)).to eq(1)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed observed],events.map { |e| e.dig("guard_execution","status") }
      assert_equal %w[Integer#+ Integer#* Integer#- Integer#<= Kernel#eval],events.first.dig("guard_frame","dispatch")
    end
  end

  def test_floor_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","floor_spec.rb"),<<~'RUBY')
        def scaled(x)
          eval(x / -3 < -2 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "floor guard" do
          it do
            scaled(6)
            expect(value(0)).to eq(2)
            scaled(7)
            expect(value(0)).to eq(1)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed observed],events.map { |e| e.dig("guard_execution","status") }
      assert_equal %w[Integer#/ Integer#< Kernel#eval],events.first.dig("guard_frame","dispatch")
    end
  end

  def test_remainder_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","remainder_spec.rb"),<<~'RUBY')
        def scaled(x)
          eval(x % -3 < -1 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "remainder guard" do
          it do
            scaled(6)
            expect(value(0)).to eq(2)
            scaled(7)
            expect(value(0)).to eq(1)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed observed],events.map { |e| e.dig("guard_execution","status") }
      assert_equal %w[Integer#% Integer#< Kernel#eval],events.first.dig("guard_frame","dispatch")
    end
  end

  def test_cross_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","cross_spec.rb"),<<~'RUBY')
        def scaled(x,y)
          eval(x % 3 < y % 5 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "cross guard" do
          it do
            scaled(5,1)
            expect(value(0)).to eq(2)
            scaled(5,4)
            expect(value(0)).to eq(1)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed observed],events.map { |e| e.dig("guard_execution","status") }
      assert_equal %w[Integer#% Integer#< Kernel#eval],events.first.dig("guard_frame","dispatch")
    end
  end

  def test_product_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","product_spec.rb"),<<~'RUBY')
        def scaled(x,y)
          eval(x * y < 0 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "product guard" do
          it do
            scaled(5,1)
            expect(value(0)).to eq(2)
            scaled(5,-4)
            expect(value(0)).to eq(1)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal %w[observed observed],events.map { |e| e.dig("guard_execution","status") }
      assert_equal %w[Integer#* Integer#< Kernel#eval],events.first.dig("guard_frame","dispatch")
    end
  end

  def test_same_result_with_overridden_dispatch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","dispatch_spec.rb"),<<~'RUBY')
        def plain(x)
          eval(x < 4 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        original = Integer.instance_method(:<)
        module LocalOrdering
          refine Integer do
            def <(n) = super
          end
        end
        using LocalOrdering
        def refined(x)
          eval(x < 4 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
        RSpec.describe "dispatch" do
          it do
            plain(3)
            refined(3)
            begin
              Integer.alias_method(:<,:<=)
              plain(3)
            ensure
              Integer.define_method(:<,original)
            end
            plain(3)
            Integer.prepend(Module.new { def <(n) = super })
            plain(3)
            expect(value(10)).to eq(11)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc.dig("runtime","events").select { |e| e.dig("caller","method") == "eval" }
      assert_equal ["observed"]*5,events.map { |e| e.dig("candidate_binding","status") }
      assert_equal %w[observed unknown unknown observed unknown],events.map { |e| e.dig("guard_execution","status") }
      assert_equal ["changed_dispatch"]*3,events.filter_map { |e| e.dig("guard_execution","reason") }
      assert_equal ["Integer#<","Kernel#eval"],events.first.dig("guard_frame","dispatch")
    end
  end

  def test_observed_method_and_inputs
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"choose.rb"),<<~'RUBY')
        def install(x)
          eval(x < 4 ? "def value(y) = y + 1" : "def value(y) = y + 2")
        end
      RUBY
      File.write(File.join(dir,"spec","choice_spec.rb"),<<~'RUBY')
        require_relative "../choose"
        RSpec.describe "runtime guard" do
          it do
            install(3)
            expect(value(10)).to eq(11)
            Fiber.new { install(776655441) }.resume
            expect(value(10)).to eq(12)
            install(2.5)
            expect(value(10)).to eq(11)
            saved = RubyVM::InstructionSequence.compile_option
            begin
              RubyVM::InstructionSequence.compile_option = saved.merge(specialized_instruction: false)
              load File.expand_path("../choose.rb",__dir__)
            ensure
              RubyVM::InstructionSequence.compile_option = saved
            end
            install(3)
            expect(value(10)).to eq(11)
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      raw = File.binread(File.join(out,"audit.json"))
      doc = JSON.parse(raw)
      assert_equal 0,doc.dig("runtime","exit_code")
      rows = doc.dig("runtime","events").select { |e| e.dig("caller","path") == "choose.rb" }
      assert_equal ["observed"]*4,rows.map { |e| e.dig("candidate_binding","status") }
      assert_equal %w[observed observed unknown unknown],rows.map { |e| e.dig("guard_execution","status") }
      assert_equal %w[input_type different_iseq],rows.last(2).map { |e| e.dig("guard_execution","reason") }
      refute_includes raw,"776655441"
      site = doc["units"].first["dynamic"].first
      actual = rows.first.fetch("guard_frame")
      other = rows[1].dig("candidate_binding","candidate_unit")
      assert_equal "selection_mismatch",RailsFormal::GenGuardRuntime.compare(site,actual,other)["reason"]
      assert_equal "missing_frame",RailsFormal::GenGuardRuntime.compare(site,nil,other)["reason"]
      assert_equal "missing_dispatch",RailsFormal::GenGuardRuntime.compare(site,actual.except("eval_entry"),other)["reason"]
      site["guard_bytecode"]["status"] = "unknown"
      assert_equal "unproved_guard",RailsFormal::GenGuardRuntime.compare(site,actual,other)["reason"]
    end
  end
end
