require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenTextTest < Minitest::Test
  SRC = <<~'RUBY'
    RSpec::Matchers.define(:characters) { |n| match { |v| v.length == n } }
    RSpec::Matchers.define(:fits_bytes) { |n| match { |v| v.bytesize <= n } }
    RSpec::Matchers.define(:blank_text) { match { |v| v.empty? } }
    RSpec.describe "unicode" do
      it { expect("\u65e5\u{1F600}").to characters(2) }
      it { expect("e\u0301").not_to fits_bytes(2) }
      it { expect("").to blank_text }
      it { expect("private_content").not_to blank_text }
    end
  RUBY

  def test_live_unicode
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","text_spec.rb"),SRC)
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--runtime","--out",out]) }
      raw = File.binread(File.join(out,"audit.json"))
      refute_includes raw,"private_content"
      rows = JSON.parse(raw)["runtime"]["events"].select { |e| e["kind"]=="matcher_body" }.sort_by { |e| e["example"] }
      assert_equal [[2,7],[2,3],[0,0],[15,15]],rows.map { |e| e["text_metrics"] }
      assert_equal ["proved"]*4,rows.map { |e| e["instance_check"] }
    end
  end

  def test_invalid_or_overridden_strings_are_not_measured
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","bad_spec.rb"),<<~'RUBY')
        RSpec::Matchers.define(:four) { match { |x| x.length == 4 } }
        RSpec.describe "unsupported" do
          it { expect("abcd".b).to four }
          it { expect("\xFF".force_encoding("UTF-8")).not_to four }
          it { expect(Class.new(String).new("abcd")).to four }
          it do
            text = String.new("x")
            calls = 0
            text.define_singleton_method(:length) { calls += 1; 4 }
            expect(text).to four
            expect(calls).to eq(1)
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      rows = doc["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal 4,rows.size
      rows.each { |e| refute e.key?("text_metrics") }
    end
  end

  def test_wrong_projection_and_unsupported
    audit = RailsFormal::GenSourceAudit.new
    audit.scan("def sized(v,n); v.size > n; end","text.rb")
    assert_equal 1,audit.proofs.size
    row,_,code = audit.proofs.first
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "proved",row["status"]
      code[0] = "bytes"
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",row["status"]
    end
    ["v.strip.empty?","v.length == v","v&.size == n","v.bytesize == n.to_i"].each do |expr|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def invalid(v,n); #{expr}; end","text.rb")
      assert_empty scan.proofs
    end
  end
end
