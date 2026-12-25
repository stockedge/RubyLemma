require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenHashTest < Minitest::Test
  SOURCE = <<~'RUBY'
    RSpec::Matchers.define(:has_code) { match { |h| h.key?(:code) } }
    RSpec::Matchers.define(:status_is) { |n| match { |h| h["code"] == n } }
    RSpec::Matchers.define(:nil_code) { match { |h| h[:code].nil? } }
    RSpec::Matchers.define(:known) { match { |h| h["code"] != nil } }
  RUBY
  def audit(body,exit_code)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","hash_spec.rb"),SOURCE+"RSpec.describe 'hash' do\n"+body+"end\n")
      out = File.join(dir,"out")
      capture_io { assert_equal exit_code,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      raw = File.binread(File.join(out,"audit.json"))
      refute_includes raw,"private_marker"
      doc = JSON.parse(raw)
      assert doc["runtime"]["examples"].values.all? { |v| v == "passed" }
      doc["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }
    end
  end
  def test_distinct_keys_and_nil
    events = audit(<<~'RUBY',0)
      it { expect({code:nil}).to has_code }
      it { expect({"code"=>2}).not_to has_code }
      it { expect({code:1,"code"=>-9,"private_marker"=>88}).to status_is(-9) }
      it { expect({}).to nil_code }
      it { expect({code:nil}).to nil_code }
      it { expect({"code"=>3}).to known }
    RUBY
    assert_equal ["proved"]*6,events.map { |e| e["instance_check"] }
  end
  def test_active_support_keys
    events = audit(<<~'RUBY',0)
      require "active_support"
      require "active_support/core_ext/hash/indifferent_access"
      it { expect({"code"=>nil}.with_indifferent_access).to has_code }
      it { expect({code:7}.with_indifferent_access).to status_is(7) }
      it { expect({}.with_indifferent_access).not_to has_code }
      it { expect({"code"=>2}.with_indifferent_access).not_to nil_code }
      it { expect({"code"=>2}).not_to has_code }
      it do
        h = {code:1}.with_indifferent_access
        h["code"] = 3
        expect(h).to status_is(3)
      end
    RUBY
    assert_equal ["proved"]*6,events.map { |e| e["instance_check"] }
    assert_equal({"indifferent"=>5,"exact"=>1},events.map { |e| e.dig("hash_slot","mode") }.tally)
  end

  def test_active_support_overrides
    events = audit(<<~'RUBY',1)
      require "active_support"
      require "active_support/core_ext/hash/indifferent_access"
      it do
        h = {other:1}.with_indifferent_access
        calls = 0
        h.define_singleton_method(:convert_key) { |k| calls += 1; "other" }
        expect(h).to has_code
        expect(calls).to eq(1)
      end
      it { expect(Class.new(ActiveSupport::HashWithIndifferentAccess).new).not_to has_code }
      it do
        h = {}.with_indifferent_access
        h.default = 8
        expect(h).to status_is(8)
      end
    RUBY
    assert_equal ["unknown"]*3,events.map { |e| e["instance_check"] }
  end

  def test_tampered_key

    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def f(x) = x["code"] == 5',"f.rb")
    entry,_,code = scan.proofs.fetch(0)
    code.first[0] = 1
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown",entry["status"]
    end
  end

  def test_defaults_and_overrides

    events = audit(<<~'RUBY',1)
      it { expect(Hash.new(4)).to status_is(4) }
      it { expect({}.compare_by_identity).not_to has_code }
      it do
        calls = 0
        h = Hash.new { calls += 1; 7 }
        expect(h).to status_is(7)
        expect(calls).to eq(1)
      end
      it { h = {}; h.define_singleton_method(:key?) { |k| true }; expect(h).to has_code }
    RUBY
    assert_equal ["unknown"]*4,events.map { |e| e["instance_check"] }
  end
end
