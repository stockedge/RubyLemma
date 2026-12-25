require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenArrayTest < Minitest::Test
  SRC = <<~'RUBY'
    RSpec::Matchers.define(:at_value) { |i,n| match { |a| a[i] == n } }
    RSpec::Matchers.define(:missing_at) { |i| match { |a| a[i].nil? } }
    RSpec::Matchers.define(:no_last) { match { |a| a[-1] == nil } }
    RSpec.describe "index" do
      it { expect([7,nil,3]).to at_value(-3,7) }
      it { expect([7,nil,3]).not_to at_value(-4,7) }
      it { expect([7,nil,3]).to missing_at(1) }
      it { expect([7,nil,3]).to missing_at(3) }
      it { expect([]).to no_last }
      it { expect([-5]).not_to no_last }
    end
  RUBY

  def test_runtime
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","array_spec.rb"),SRC)
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      rows = report["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }.sort_by { |e| e["example"] }
      assert_equal [true,false,true,true,true,false],rows.map { |e| e["result"] }
      assert_equal ["proved"]*6,rows.map { |e| e["instance_check"] }
    end
  end

  def test_bounds_and_overrides
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","unsupported_spec.rb"),<<~'RUBY')
        RSpec::Matchers.define(:no_first) { match { |a| a[0].nil? } }
        RSpec.describe "unsupported" do
          it { expect(Array.new(65)).to no_first }
          it { expect(["private_text"]).not_to no_first }
          it { expect(Class.new(Array).new).to no_first }
          it do
            arr = [7]
            calls = 0
            arr.define_singleton_method(:[]) { |i| calls += 1; nil }
            expect(arr).to no_first
            expect(calls).to eq(1)
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(dir,File.join(dir,"spec"),audit:true)
      assert_equal 0,code
      rows = doc["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal 4,rows.size
      rows.each { |e| refute e.key?("array_values") }
    end
  end

  def test_wrong_index_and_unsupported
    scan = RailsFormal::GenSourceAudit.new
    scan.scan("def tail(a); a[-1].nil?; end","tail.rb")
    assert_equal 1,scan.proofs.size
    entry,_,code = scan.proofs.first
    assert_equal ["lit",-1],code.first
    code.first[1] = 0
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown",entry["status"]
    end
    ["a[1,2].nil?", "a[0..3].nil?", "a[a].nil?", "a[1] == a", "a[2147483648].nil?"].each do |expr|
      audit = RailsFormal::GenSourceAudit.new
      audit.scan("def bad(a); #{expr}; end","bad.rb")
      assert_empty audit.proofs
    end
  end
end
