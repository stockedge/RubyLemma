require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_guard_exception"

class GenGuardExceptionTest < Minitest::Test
  SRC = 'def f(x,y); eval(x / y < 2 ? "11" : "22"); end'

  def audit(source,compiled=source,**options)
    Dir.mktmpdir do |dir|
      code = RubyVM::InstructionSequence.compile(compiled,**options)
      RailsFormal::GenGuardException.audit(source,"sample.rb",dir,compiled:code).fetch(0)
    end
  end

  def test_translation
    assert_equal "proved",audit(SRC)["status"]
    assert_equal "proved",audit(SRC,SRC,specialized_instruction:false)["status"]
    assert_equal "proved",audit(SRC.sub("x / y","(x % y) / (y - 1)"))["status"]
    [SRC.sub("/","%"),SRC.sub("x / y","y / x"),SRC.sub("11","99"),SRC.sub("<",">")].each do |bad|
      assert_equal "unknown",audit(SRC,bad)["status"]
    end
    assert_equal "unknown",audit(SRC.sub("x / y","x / foo(y)"))["status"]
  end

  RESCUED = 'def f(x,y); eval(begin; x/y < 2 ? "11" : "22"; rescue ZeroDivisionError; "33"; end); end'

  def test_rescue_argument
    assert_equal "proved",audit(RESCUED)["status"]
    assert_equal "proved",audit(RESCUED,RESCUED,specialized_instruction:false)["status"]
    assert_equal "proved",audit(RESCUED.sub("ZeroDivisionError","::ZeroDivisionError"))["status"]
    assert_equal "proved",audit(RESCUED.sub(" ZeroDivisionError",""))["status"]
    assert_equal "proved",audit('def f(x,y); eval((x%y < 2 ? "11" : "22" rescue "33")); end')["status"]
    assert_equal "unknown",audit(RESCUED,RESCUED.sub("33","44"))["status"]
    assert_equal "unknown",audit(RESCUED,RESCUED.sub("ZeroDivisionError","ArgumentError    "))["status"]
    assert_equal "unknown",audit(RESCUED.sub("33",'#{x}'))["status"]
    assert_equal "unknown",audit(RESCUED.sub("; end);","; ensure; cleanup; end);"))["status"]
  end

  def test_reject_corrupt_catch_table
    mutations = [
      ->(t) { t[0][2] = t[0][3] },
      ->(t) { t[0][4] = t[0][3] },
      ->(t) { t[0][5] = 0 },
      ->(t) { t[1][4] = t[0][3] },
      ->(t) { t[0][1][13].find { |i| Array === i && i.first == :checkmatch }[1] = 1 },
      ->(t) { t[0][1][13].last[1] = 1 }
    ]
    mutations.each do |change|
      scan = RailsFormal::GenGuardException.new
      scan.scan(RESCUED,"corrupt.rb")
      seq = scan.instance_variable_get(:@sites).first.last
      change.call(seq[12])
      Dir.mktmpdir { |dir| assert_equal "unknown",scan.results(dir).first["status"] }
    end
  end

  def test_rescue_rspec_cli
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      file = File.join(root,"spec","recover_spec.rb")
      File.write(file,RESCUED + "\n" + <<~'RUBY')
        RSpec.describe "recovery" do
          it "chooses the fallback only on zero division" do
            expect([f(5,0), f(5,2), f(5,-2)]).to eq([33,22,11])
          end
        end
      RUBY
      _,err,status = Open3.capture3(RbConfig.ruby,"-S","rspec",file)
      assert status.success?,err
      out = File.join(root,"proofs")
      cli = File.expand_path("../tools/gen_guard_exceptions.rb",__dir__)
      _,err,status = Open3.capture3(RbConfig.ruby,cli,root,out)
      assert status.success?,err
      report = JSON.parse(File.binread(File.join(out,"report.json")))
      proof = File.read(File.join(out,report["sites"].first.fetch("file")))
      assert_includes proof,"theorem rescuedArgument"
    end
  end

  def test_rescue_runtime
    [:/,:%].each do |op|
      instance = Class.new { class_eval(RESCUED.sub("/",op.to_s)) }.new
      (-7..7).each do |x|
        (-4..4).each do |y|
          q = Rational(x,y).floor unless y.zero?
          expected = y.zero? ? 33 : ((op == :/ ? q : x-y*q) < 2 ? 11 : 22)
          assert_equal expected,instance.f(x,y)
        end
      end
    end
  end

  ORDERED = 'def f(x,y,z); eval(begin; x/y < 2 ? "11" : "22"; rescue ArgumentError; "44"; rescue ZeroDivisionError; "33"; rescue StandardError; "55"; ensure; 1/z; end); end'

  def test_ordered_ensure
    assert_equal "proved",audit(ORDERED)["status"]
    assert_equal "proved",audit(ORDERED,ORDERED,specialized_instruction:false)["status"]
    assert_equal "proved",audit(ORDERED.sub("ArgumentError; \"44\"; rescue","ArgumentError,"))["status"]
    assert_equal "proved",audit(ORDERED.sub(/rescue .*ensure/,"ensure"))["status"]
    assert_equal "unknown",audit(ORDERED,ORDERED.sub("1/z","1/y"))["status"]
    assert_equal "unknown",audit(ORDERED,ORDERED.sub("44","45"))["status"]
    assert_equal "unknown",audit(ORDERED,ORDERED.sub("33","34"))["status"]
    assert_equal "unknown",audit(ORDERED.sub("1/z","cleanup()"))["status"]
  end

  def test_cleanup_runtime
    instance = Class.new { class_eval(ORDERED) }.new
    [-7,0,7].product([-2,0,2],[-1,0,1]).each do |x,y,z|
      if z.zero?
        assert_raises(ZeroDivisionError) { instance.f(x,y,z) }
      else
        expected = y.zero? ? 33 : (Rational(x,y).floor < 2 ? 11 : 22)
        assert_equal expected,instance.f(x,y,z)
      end
    end
    other = Class.new { class_eval(ORDERED.sub("ArgumentError","StandardError")) }.new
    assert_equal 44,other.f(1,0,1)
  end

  def test_ensure_corruption
    [
      ->(t) { t.last[1][13].find { |i| Array === i && i.first == :getlocal_WC_1 }[1] += 1 },
      ->(t) { t.last[1][13].last[1] = 1 },
      ->(t) { t.last[3] = t.first[3] },
      ->(t) { t.last[5] = 1 },
      ->(t) { t.first[1][13].find { |i| Array === i && i.first == :branchunless }[1] = :bad }
    ].each do |change|
      scan = RailsFormal::GenGuardException.new
      scan.scan(ORDERED,"corrupt.rb")
      change.call(scan.instance_variable_get(:@sites).first.last[12])
      Dir.mktmpdir { |dir| assert_equal "unknown",scan.results(dir).first["status"] }
    end
  end

  def test_ordered_rspec
    Dir.mktmpdir do |dir|
      file = File.join(dir,"cleanup_spec.rb")
      File.write(file,ORDERED + "\n" + <<~'RUBY')
        RSpec.describe "cleanup" do
          it "overrides both a result and a rescued exception" do
            expect(f(5,0,1)).to eq(33)
            expect(f(5,2,1)).to eq(22)
            expect { f(5,0,0) }.to raise_error(ZeroDivisionError)
            expect { f(5,2,0) }.to raise_error(ZeroDivisionError)
          end
        end
      RUBY
      _,err,status = Open3.capture3(RbConfig.ruby,"-S","rspec",file)
      assert status.success?,err
    end
  end

  def test_project_cli
    Dir.mktmpdir do |root|
      spec = File.join(root,"spec")
      Dir.mkdir(spec)
      file = File.join(spec,"signed_spec.rb")
      File.write(file,<<~'RUBY')
        def choose(x,y)
          eval((x % y) / (y - 3) < 0 ? "11" : "22")
        end
        RSpec.describe "signed guard" do
          it "does not reach eval for either zero divisor" do
            expect { choose(4,0) }.to raise_error(ZeroDivisionError)
            expect { choose(4,3) }.to raise_error(ZeroDivisionError)
            expect(choose(4,-3)).to eq(22)
            expect(choose(5,2)).to eq(11)
          end
        end
      RUBY
      _,err,status = Open3.capture3(RbConfig.ruby,"-S","rspec",file)
      assert status.success?,err
      cli = File.expand_path("../tools/gen_guard_exceptions.rb",__dir__)
      out = File.join(root,"evidence")
      _,err,status = Open3.capture3(RbConfig.ruby,cli,root,out)
      assert status.success?,err
      report = JSON.parse(File.binread(File.join(out,"report.json")))
      assert_equal "unknown",report["whole_program"]
      assert_equal ["proved"],report["sites"].map { |r| r["status"] }
      assert File.file?(File.join(out,report["sites"].first["file"]))
      File.write(file,"eval(user_input)")
      _,_,status = Open3.capture3(RbConfig.ruby,cli,root,File.join(root,"bad"))
      assert_equal 1,status.exitstatus
    end
  end

  def test_zero_and_signed_inputs
    [:/,:%].each do |op|
      instance = Class.new { class_eval(SRC.sub("/",op.to_s)) }.new
      (-7..7).each do |x|
        (-4..4).each do |y|
          if y.zero?
            assert_raises(ZeroDivisionError) { instance.f(x,y) }
          else
            q = Rational(x,y).floor
            value = op == :/ ? q : x-y*q
            assert_equal(value < 2 ? 11 : 22,instance.f(x,y))
          end
        end
      end
    end
  end
end
