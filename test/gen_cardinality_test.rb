require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenCardinalityTest < Minitest::Test
  def audit(body,exit_code)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","size_spec.rb"),<<~RUBY)
        RSpec::Matchers.define(:exact_size) { |n| match { |x| x.size == n } }
        RSpec::Matchers.define(:few) { |n| match { |x| x.length < n } }
        RSpec::Matchers.define(:vacant) { match { |x| x.empty? } }
        RSpec.describe "sizes" do
          #{body}
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal exit_code,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      raw = File.binread(File.join(out,"audit.json"))
      refute_includes raw,"private_marker"
      events = JSON.parse(raw).dig("runtime","events").select { |e| e["kind"] == "matcher_body" }
      yield events, out
    end
  end

  def test_heterogeneous_arrays_and_text
    audit(<<~'RUBY',0) do |events,out|
      it { expect(["private_marker",nil,{}]).to exact_size(3) }
      it { expect("abc").to exact_size(3) }
      it { expect(Array.new(150,Object.new)).not_to few(100) }
      it { expect([]).to vacant }
    RUBY
      assert_equal [0,3,150],events.filter_map { |e| e["array_length"] }.sort
      assert_equal ["proved"]*4,events.map { |e| e["instance_check"] }
      refute events.any? { |e| e.key?("array_values") }
      assert_equal 3,File.read(File.join(out,"instances0.lean")).scan(/^theorem arrayTranslation/).size
    end
  end

  def test_custom_size_not_called_twice
    audit(<<~'RUBY',1) do |events,_|
      it do
        x = []
        calls = 0
        x.define_singleton_method(:size) { calls += 1; 9 }
        expect(x).to exact_size(9)
        expect(calls).to eq(1)
      end
      it { expect(Class.new(Array).new).to vacant }
    RUBY
      assert_equal ["unknown"]*2,events.map { |e| e["instance_check"] }
      refute events.any? { |e| e.key?("array_length") }
    end
  end
end
