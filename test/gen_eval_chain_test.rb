require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalChainTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def make(x)
      binding
    end
    def advance(env)
      eval("x += 2",env)
    end
    def scale(env)
      env.eval("x *= 3")
    end
    def extend_frame(env)
      env.eval("y = x - 3; x = y * 4")
    end
    def unsupported(env)
      env.eval("x.to_s")
    end
    RSpec.describe "state continuity" do
      it do
        a = make(1)
        b = make(5)
        expect(advance(a)).to eq(3)
        expect(advance(b)).to eq(7)
        expect(scale(a)).to eq(9)
        b.local_variable_set(:x,812345)
        expect(scale(b)).to eq(2437035)
        expect(advance(a)).to eq(11)
        c = make(8)
        expect(advance(c)).to eq(10)
        expect(scale(c)).to eq(30)
        expect(unsupported(c)).to eq("30")
        d = make(7)
        expect(extend_frame(d)).to eq(16)
        expect(d.local_variable_get(:y)).to eq(4)
      end
    end
  RUBY

  def test_chain_requires_observed_binding_and_frame
    cls = RailsFormal::GenEvalScope
    payload = {"binding_origin"=>{"instance"=>7,"ordinal"=>1},"continuous"=>true,
      "completed"=>true,"comparison"=>"matched","inner"=>cls.layout([]),"inner_size"=>0,
      "raw_instructions"=>[["getlocal_WC_1",3],["leave"]],"integer"=>[true],"code"=>[["outer_read",3],["leave"]]}
    Dir.mktmpdir do |dir|
      [{"binding_origin"=>{"instance"=>8,"ordinal"=>1}},{"raw_instructions"=>nil},{"inner_size"=>1}].
        zip(%w[binding_mismatch invalid_raw_body frame_mismatch]).each do |changes,reason|
        step = [payload.merge(changes),[[:x]],"x"]
        result = catch(:invalid_scope) { cls.new.chain([step],dir,7) }
        assert_equal reason,result["reason"]
      end
      assert_empty Dir.children(dir)
    end
  end

  def test_repeated_divisor
    check_repeated_divisor("x += 1; x /= d")
  end

  def test_resumed_literal_divisors
    body = "x += 1; x = x.div(1); x = x.modulo(-3); x /= 2; x %= 5; " \
           "x = x.div(-4); x %= 6; x /= 7; x = x.modulo(0); x += 99"
    check_repeated_divisor(body) do |dir,proof|
      assert_includes proof,"theorem resumeStep0"
      forged = proof.sub(/^def step1 .*$/) { |line| line.sub('"modulo" 16 1','"div" 16 1') }
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"different_step.lean",forged)["status"]
    end
  end

  def test_repeated_divisor_in_one_step
    check_repeated_divisor("x += 1; x /= d; x %= d")
  end

  def test_resumed_plain_assignments
    source = <<~'RUBY'
      def make(x,d)
        binding
      end
      def first(env)
        env.eval("x += 1; x * 2")
      end
      def second(env)
        env.eval("x -= 2")
      end
      def fault(env)
        env.eval("x += 4; x /= d; x += 100")
      end
      def resume(env)
        env.eval("d = 2; x += 3")
      end
      RSpec.describe "plain assignments and resumed symbolic division" do
        it do
          b = make(11,0)
          expect(first(b)).to eq(24)
          expect(first(b)).to eq(26)
          expect(second(b)).to eq(11)
          expect { fault(b) }.to raise_error(ZeroDivisionError)
          expect(resume(b)).to eq(18)
          expect(b.local_variables).to eq([:x,:d])
          expect(b.local_variable_get(:x)).to eq(18)
          expect(b.local_variable_get(:d)).to eq(2)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","resume_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      rows = runtime.fetch("events").filter_map { |event| event["eval_scope"] }
      assert_equal 5,rows.size
      assert_equal ["matched","matched","matched","unavailable","matched"],rows.map { |row| row["runtime_comparison"] }
      assert_equal ["proved","proved","proved","unknown","proved"],rows.map { |row| row["status"] }
      assert_equal [true,true,true,true,true],rows.map { |row| row["binding_continuous"] }
      assert_equal "matched",rows[3].fetch("exception_comparison")
      assert_equal "floorDiv",rows[3].fetch("fault_operation")
      assert_equal "proved",rows[3].fetch("outcome_certificate").fetch("status")
      chain = runtime.fetch("eval_chains").first
      assert_equal 5,chain.fetch("steps")
      assert_equal "unknown",chain.fetch("status")
      assert_equal "proved",chain.fetch("outcome_certificate").fetch("status")
      proof = File.read(File.join(out,chain.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
      assert_includes proof,"theorem resumeStep0"
      proof << "\nexample : observedOutcomes 11 0 = some ([.returned 24,.returned 26,.returned 11,.zeroDivisionError,.returned 18],[[some 18,some 2]]) := by rfl\n"
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"observed_resume.lean",proof)["status"]
      tampered = proof.sub(/^def step1 .*$/) { |line| line.sub('"opt_plus" "+" 16 1','"opt_minus" "-" 16 1') }
      refute_equal proof,tampered
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"tampered_resume.lean",tampered)["status"]
    end
  end

  def test_resumed_successful_divisors
    source = <<~'RUBY'
      def make(x,d)
        binding
      end
      def first(env)
        env.eval("x += 5; x = x.div(2); x = x.modulo(7)")
      end
      def second(env)
        env.eval("x += 8; x = x.div(3); x = x.modulo(5)")
      end
      def fault(env)
        env.eval("x += 4; x /= d; x += 100")
      end
      def resume(env)
        env.eval("d = 2; x += 3; x = x.div(2); x = x.modulo(9)")
      end
      RSpec.describe "successful divisors and resumed symbolic division" do
        it do
          b = make(11,0)
          expect(first(b)).to eq(1)
          expect(first(b)).to eq(3)
          expect(second(b)).to eq(3)
          expect { fault(b) }.to raise_error(ZeroDivisionError)
          expect(resume(b)).to eq(5)
          expect(b.local_variables).to eq([:x,:d])
          expect(b.local_variable_get(:x)).to eq(5)
          expect(b.local_variable_get(:d)).to eq(2)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","resume_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      rows = runtime.fetch("events").filter_map { |event| event["eval_scope"] }
      assert_equal 5,rows.size
      assert_equal ["matched","matched","matched","unavailable","matched"],rows.map { |row| row["runtime_comparison"] }
      assert_equal ["proved","proved","proved","unknown","proved"],rows.map { |row| row["status"] }
      assert_equal [true,true,true,true,true],rows.map { |row| row["binding_continuous"] }
      assert_equal "matched",rows[3].fetch("exception_comparison")
      assert_equal "floorDiv",rows[3].fetch("fault_operation")
      assert_equal "proved",rows[3].fetch("outcome_certificate").fetch("status")
      chain = runtime.fetch("eval_chains").first
      assert_equal 5,chain.fetch("steps")
      assert_equal "unknown",chain.fetch("status")
      assert_equal "proved",chain.fetch("outcome_certificate").fetch("status")
      proof = File.read(File.join(out,chain.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
      assert_includes proof,"theorem resumeStep0"
      proof << "\nexample : observedOutcomes 11 0 = some ([.returned 1,.returned 3,.returned 3,.zeroDivisionError,.returned 5],[[some 5,some 2]]) := by rfl\n"
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"observed_resume.lean",proof)["status"]
      tampered = proof.sub(/^def step1 .*$/) { |line| line.sub('"modulo" 16 1','"div" 16 1') }
      refute_equal proof,tampered
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"tampered_resume.lean",tampered)["status"]
    end
  end

  def check_repeated_divisor(body)
    source = <<~RUBY
      def make(x,d)
        binding
      end
      def advance(env)
        env.eval(#{body.dump})
      end
      def change_divisor(env)
        env.eval("d -= 1; x %= d")
      end
      RSpec.describe "repeated division" do
        it do
          b = make(5,0)
          7.times { expect { advance(b) }.to raise_error(ZeroDivisionError) }
          expect(change_divisor(b)).to eq(0)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","repeat_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      chain = runtime.fetch("eval_chains").first
      assert_equal 8,chain["steps"]
      cert = chain.fetch("outcome_certificate")
      assert_equal "proved",cert["status"],cert.inspect
      proof = File.read(File.join(out,cert.fetch("file")),encoding:"UTF-8")
      [-2,0,1,3].each do |initial|
        x,d = 5,initial
        states = ([body]*7 + ["d -= 1; x %= d"]).map do |text|
          ".returned (#{eval(text,binding)})"
        rescue ZeroDivisionError
          ".zeroDivisionError"
        end
        proof << "\nexample : observedOutcomes 5 (#{initial}) = some ([#{states.join(',')}],[[some (#{x}),some (#{d})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"repeat.lean",proof)["status"]
      yield out,proof if block_given?
    end
  end

  def test_two_resumed_faults
    source = <<~'RUBY'
      def make(x,d,e)
        binding
      end
      def first(env)
        env.eval("x += 2; x /= d")
      end
      def second(env)
        env.eval("x *= 3; x %= e")
      end
      def last(env)
        env.eval("x -= 1")
      end
      RSpec.describe "two recoveries" do
        it do
          b = make(5,0,0)
          expect { first(b) }.to raise_error(ZeroDivisionError)
          expect { second(b) }.to raise_error(ZeroDivisionError)
          expect(last(b)).to eq(20)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","twice_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      chain = runtime.fetch("eval_chains").first
      assert_equal "unknown",chain["status"]
      cert = chain.fetch("outcome_certificate")
      assert_equal "proved",cert["status"],cert.inspect
      proof = File.read(File.join(out,cert.fetch("file")),encoding:"UTF-8")
      [0,2].product([0,-5]).each do |d,e|
        x = 5
        states = ["x += 2; x /= d","x *= 3; x %= e","x -= 1"].map do |text|
          ".returned (#{eval(text,binding)})"
        rescue ZeroDivisionError
          ".zeroDivisionError"
        end
        proof << "\nexample : observedOutcomes 5 (#{d}) (#{e}) = some ([#{states.join(',')}],[[some (#{x}),some (#{d}),some (#{e})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"all_paths.lean",proof)["status"]
    end
  end

  def test_retained_fault_frame
    source = <<~'RUBY'
      def make(x,d)
        binding
      end
      def divide(env)
        env.eval("a = x + 3; x = a * 2; x /= d; z = x + 8")
      end
      def resume(env)
        env.eval("z = a + x")
      end
      RSpec.describe "exceptional bindings" do
        it do
          first = make(2,0)
          expect { divide(first) }.to raise_error(ZeroDivisionError)
          expect(first.local_variable_get(:z)).to be_nil
          expect(resume(first)).to eq(15)
          second = make(2,0)
          expect { divide(second) }.to raise_error(ZeroDivisionError)
          second.local_variable_set(:x,2)
          expect(resume(second)).to eq(7)
          third = make(2,2)
          expect(divide(third)).to eq(13)
          expect(resume(third)).to eq(10)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","fault_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      rows = runtime["events"].filter_map { |e| e["eval_scope"] }
      assert_equal %w[matched matched],rows.values_at(0,2).map { |r| r["exception_comparison"] }
      after = rows.values_at(1,3,5)
      assert_equal ["proved"]*3,after.map { |r| r["status"] }
      assert_equal [true,false,true],after.map { |r| r["binding_continuous"] }
      assert_equal ["unknown"]*3,runtime.fetch("eval_chains").map { |r| r["status"] }
      chains = runtime.fetch("eval_chains").map { |r| r.fetch("outcome_certificate",{}) }
      assert_equal %w[proved unknown proved],chains.map { |r| r["status"] },chains.inspect
      assert_equal "state_gap",chains[1]["reason"]
      combined = File.read(File.join(out,chains.first.fetch("file")),encoding:"UTF-8")
      combined << "\nexample : observedOutcomes 2 0 = some ([.zeroDivisionError,.returned 15],[[some 5,some 15],[some 10,some 0]]) := by rfl\n"
      combined << "example : observedOutcomes 2 2 = some ([.returned 13,.returned 10],[[some 5,some 10],[some 5,some 2]]) := by rfl\n"
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"continued.lean",combined)["status"]
      changed = combined.sub('"opt_div" "/"','"opt_mult" "*"')
      refute_equal combined,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"bad_continued.lean",changed)["status"]
      cert = rows.first.fetch("outcome_certificate")
      assert_equal "proved",cert["status"]
      proof = File.read(File.join(out,cert.fetch("file")),encoding:"UTF-8")
      proof << "\nexample : bindingOutcome 2 0 = some (.zeroDivisionError,[[some 5,none],[some 10,some 0]]) := by rfl\n"
      proof << "example : bindingOutcome 2 2 = some (.returned 13,[[some 5,some 13],[some 5,some 2]]) := by rfl\n"
      assert_equal "proved",RailsFormal::GenAudit.verify(out,"binding_fault.lean",proof)["status"]
    end
  end

  def test_retained_binding_frames
    source = <<~'RUBY'
      def make(x)
        binding
      end
      def add_frame(env)
        env.eval("y = x + 1; k = x - 1")
      end
      def update(env)
        eval("y += k",env)
      end
      def extend_again(env)
        env.eval("z = y + x")
      end
      def finish(env)
        env.eval("x += z + y")
      end
      RSpec.describe "persisting locals" do
        it do
          a = make(3)
          b = make(-5)
          expect(add_frame(a)).to eq(2)
          expect(add_frame(b)).to eq(-6)
          expect(update(a)).to eq(6)
          b.local_variable_set(:y,30)
          expect(update(b)).to eq(24)
          expect(extend_again(a)).to eq(9)
          expect(finish(a)).to eq(18)
          expect(a.local_variables).to eq([:z,:y,:k,:x])
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","locals_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      scopes = runtime["events"].filter_map { |e| e["eval_scope"] }
      assert_equal ["proved"]*6,scopes.map { |s| s["status"] },scopes.map { |s| s["reason"] }.inspect
      assert_equal [1,3],scopes.values_at(2,5).map { |s| s["write_depths"].values.first }
      ok,gap = runtime.fetch("eval_chains")
      assert_equal [4,"proved"],ok.values_at("steps","status"),ok.inspect
      assert_equal ["unknown","state_gap"],gap.values_at("status","reason")
      proof = File.binread(File.join(out,ok.fetch("file")))
      wrong = proof.sub("[[some w3],[some w2,some w1],[some w4]]","[[some w3],[some w2,some w1],[some w0]]")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"lost_write.lean",wrong)["status"]
    end
  end

  def test_interleaved_instances_and_external_mutation
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","chain_spec.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      assert_equal ["proved"]*7+["unknown","proved"],runtime["events"].filter_map { |e| e.dig("eval_scope","status") }
      assert_equal ["matched"]*8,runtime["events"].filter_map { |e| e.dig("eval_scope","runtime_comparison") }
      ok,gap,incomplete = runtime.fetch("eval_chains")
      assert_equal [3,"proved"],ok.values_at("steps","status"),ok.inspect
      assert_equal [2,"unknown","state_gap"],gap.values_at("steps","status","reason")
      assert_equal [3,"unknown","incomplete_chain"],incomplete.values_at("steps","status","reason")
      refute_includes runtime.to_json,"812345"
      assert_equal 1,Dir[File.join(out,"eval_chain_*.lean")].size
      proof = File.binread(File.join(out,ok.fetch("file")))
      assert_includes proof,"theorem decodedChainAgreement"
      raw = proof.lines.find { |line| line.start_with?("def observedChain") }
      assert_equal 2,raw.scan('"opt_plus" "+"').size
      assert_equal 1,raw.scan('"opt_mult" "*"').size
      changed = raw.sub('"opt_mult" "*"','"opt_plus" "+"')
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong_step.lean",proof.sub(raw,changed))["status"]
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong_depth.lean",
        proof.sub(raw,raw.sub('"getlocal_WC_1"','"getlocal_WC_0"')))["status"]
      # Preserve every return value, but drop the last outer write.
      wrong = proof.sub("[[some w2]]","[[some w1]]")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong.lean",wrong)["status"]
    end
  end
  def test_refined_arithmetic_disagrees_with_integer_model
    source = <<~'RUBY'
      def native_result(x)
        eval("x + 2")
      end
      module ChangedPlus
        refine Integer do
          def +(n)
            self - n
          end
        end
      end
      using ChangedPlus
      def saved(x)
        binding
      end
      def wrong_result(env)
        env.eval("x + 2")
      end
      def wrong_state(env)
        eval("x += 2; 42",env)
      end
      def implicit_result(x)
        eval("x + 2")
      end
      def direct_state(x)
        eval("x += 2; 42",binding)
        x
      end
      RSpec.describe "refined arithmetic" do
        it do
          env = saved(8)
          expect(wrong_result(env)).to eq(6)
          expect(wrong_state(env)).to eq(42)
          expect(env.local_variable_get(:x)).to eq(6)
          expect(native_result(8)).to eq(10)
          expect(implicit_result(8)).to eq(6)
          expect(direct_state(8)).to eq(6)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","changed_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      runtime = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("runtime")
      assert_equal 0,runtime["exit_code"]
      scopes = runtime["events"].filter_map { |e| e["eval_scope"] }
      assert_equal %w[unknown unknown proved unknown unknown],scopes.map { |s| s["status"] },scopes.inspect
      assert_equal %w[return_mismatch state_mismatch]*2,scopes.filter_map { |s| s["reason"] }
      assert_equal %w[return_mismatch state_mismatch matched return_mismatch state_mismatch],scopes.map { |s| s["runtime_comparison"] }
      assert_equal "unknown",runtime.fetch("eval_chains").first["status"]
    end
  end
end
