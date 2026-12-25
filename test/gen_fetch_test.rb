require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenFetchTest < Minitest::Test
  SRC = <<~'RUBY'
    require "active_support"
    require "active_support/core_ext/hash/indifferent_access"
    RSpec::Matchers.define(:fallback_is) { |d,n| match { |h| h.fetch(:k,d) == n } }
    RSpec::Matchers.define(:strict_nil) { match { |h| h.fetch("k").nil? } }
    RSpec::Matchers.define(:optional) { match { |h| h.fetch("k",nil) != nil } }
    RSpec.describe "fetch" do
      it { expect({}).to fallback_is(-3,-3) }
      it { expect({k:nil}).not_to fallback_is(4,4) }
      it { expect({"k"=>7}.with_indifferent_access).to fallback_is(2,7) }
      it { expect({"k"=>nil}).to strict_nil }
      it { expect({}).not_to optional }
      it { expect(Hash.new(55)).to fallback_is(3,3) }
      it { expect(Hash.new { raise "must not call" }).not_to optional }
    end
  RUBY
  def test_fetch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","fetch_spec.rb"),SRC)
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      rows = report["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal ["proved"]*7,rows.map { |e| e["instance_check"] }
      assert_equal ["passed"]*7,report["runtime"]["examples"].values
    end
  end

  def test_wrong_fallback_and_arity
    src = 'def f(h) = h.fetch(:k,5) == 5'
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"fetch.rb")
    entry,_,code = scan.proofs.fetch(0)
    code.last.last[1] = 6
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown",entry["status"]
    end
    seq = RubyVM::InstructionSequence.compile(src).to_a
    RailsFormal::GenSourceAudit.sequences(seq) do |body|
      next unless body[9] == :method
      assert RailsFormal::GenHash.decode(body)
      body[13].grep(Array).find { |op| op.first == :opt_send_without_block }[1][:orig_argc] = 1
      assert_nil RailsFormal::GenHash.decode(body)
    end
  end

  def test_unknown_block_and_missing

    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def bad(x) = x.fetch(:k) { 3 } == 3',"bad.rb")
    assert_empty scan.proofs
    assert_raises(KeyError) { {}.fetch(:k) }
  end
end
