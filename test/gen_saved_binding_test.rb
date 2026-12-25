require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenSavedBindingTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def capture_number(x)
      binding
    end
    def bump(env,x)
      eval("x += 2",env)
    end
    def counter(x)
      stored = binding
      ->(x) { eval("x *= 2",stored) }
    end
    def local_counter(x)
      ->(delta) { eval("x += delta") }
    end
    def bump_receiver(env)
      env.eval("x += 3")
    end
    RSpec.describe "saved environments" do
      it do
        a = capture_number(1)
        b = capture_number(40)
        def a.local_variable_get(*) = raise("observer invoked override")
        def a.local_variables = raise("observer invoked override")
        expect(bump(a,99)).to eq(3)
        expect(bump(b,99)).to eq(42)
        GC.start
        expect(bump(a,99)).to eq(5)
        expect(bump(a.dup,99)).to eq(7)
        fn = counter(3)
        expect(fn.call(90)).to eq(6)
        expect(fn.call(80)).to eq(12)
        g = local_counter(5)
        expect(g.call(2)).to eq(7)
        expect(g.call(6)).to eq(13)
        expect(bump_receiver(b)).to eq(45)
      end
    end
  RUBY

  def test_saved_environments_and_escaped_lambdas
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","saved_spec.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      scopes = doc.dig("runtime","events").filter_map { |e| e["eval_scope"] }
      assert_equal %w[proved proved proved unknown proved proved proved proved proved],scopes.map { |r| r["status"] },scopes.inspect
      assert_equal "untracked_binding",scopes[3]["reason"]
      assert_equal [2,2,2,8,8],scopes.values_at(0,1,2,4,5).map { |r| r.dig("binding_origin","line") }
      first,second,again,closure,called = scopes.values_at(0,1,2,4,5).map { |r| r.fetch("binding_origin") }
      assert_equal second,scopes.last["binding_origin"]
      assert_equal "receiver",scopes.last["binding_mode"]
      assert_equal first,again
      refute_equal first["instance"],second["instance"]
      assert_equal closure,called
      assert [first,second,closure].all? { |r| r["returned"] }
      assert_equal [2,2],scopes[6,2].map { |r| r.dig("write_depths","x") }
    end
  end
end
