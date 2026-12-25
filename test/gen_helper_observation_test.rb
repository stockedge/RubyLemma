require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_audit"
require_relative "../lib/rails_formal/gen_helper_call"

class GenHelperObservationTest < Minitest::Test
  SOURCE = <<~'SPEC'
    RSpec::Matchers.define :higher_than do |limit|
      def gap(a,b)
        a - b
      end
      def enough(x,y)
        gap(y,x) < 0
      end
      match { enough(_1,limit) }
    end
    RSpec.describe "trace" do
      it do
        expect(4).to higher_than(2)
        expect(-1).not_to higher_than(0)
      end
    end
  SPEC

  def test_redefinition_during_an_active_call
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      source = SOURCE.sub("a - b", "define_singleton_method(:gap) { |x,y| x + y }; a - b")
      File.binwrite(File.join(dir,"spec","helper_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_helper_call" }
      assert_equal %w[enough gap enough gap],events.map { |e| e["method"] }
      assert_equal %w[same changed same changed],events.map { |e| e.dig("return","lookup") }
      assert_equal [true,-2,false,1],events.map { |e| e.dig("return","value") }
    end
  end

  def test_temporary_replacement_during_call
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      source = SOURCE.sub("a - b", <<~'BODY')
        saved = method(:gap)
        Thread.new do
          define_singleton_method(:unrelated) { 12 }
          if a > 0
            define_singleton_method(:gap) { |x,y| x + y }
          else
            singleton_class.send(:remove_method,:gap)
          end
          define_singleton_method(:gap,saved)
        end.value
        raise unless method(:gap) == saved
        a - b
      BODY
      File.binwrite(File.join(dir,"spec","helper_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      assert_equal 0,doc.dig("runtime","errors")
      events = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_helper_call" }
      assert_equal [true,-2,false,1],events.map { |e| e.dig("return","value") }
      assert_equal %w[same restored same restored],events.map { |e| e.dig("return","lookup") }
      assert_equal [nil,"changed",nil,"removed"],events.map { |e| e.dig("return","intermediate") }
    end
  end

  def test_removed_helper_and_noninteger_value
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      source = SOURCE.sub("a - b", "singleton_class.send(:remove_method,:gap); a - b")
      source.sub!("gap(y,x) < 0", "hidden; gap(y,x) < 0")
      source.sub!("def enough", "def hidden; 'private content'; end; def enough")
      File.binwrite(File.join(dir,"spec","helper_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      events = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_helper_call" }
      assert_equal %w[enough hidden gap]*2,events.map { |e| e["method"] }
      assert_equal %w[same same removed]*2,events.map { |e| e.dig("return","lookup") }
      refute events[1].fetch("return").key?("value")
    end
  end

  def test_trace_and_mutations
    Dir.mktmpdir do |dir|
      path = "spec/helper_spec.rb"
      Dir.mkdir(File.join(dir,"spec"))
      File.binwrite(File.join(dir,path),SOURCE)
      out = File.join(dir,"out")
      capture_io { RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      generate = ->(audit) { RailsFormal::GenHelperCall.new.generate(SOURCE,audit:audit,path:path) }
      result = generate.call(doc)
      assert_equal 2,result[:observations].size
      lean = File.join(dir,"calls.lean")
      File.write(lean,result[:lean])
      log,status = Open3.capture2e("lake","env","lean",lean)
      assert status.success?,log
      [->(r){ r["truncated"]=true }, ->(r){ r["errors"]=1 },
       ->(r){ r["events"].delete_at(r["events"].index { |e| e["kind"]=="matcher_helper_call" }) },
       *{"iseq_digest"=>"bad","sha256"=>"bad","caller_line"=>0,"arguments"=>[2,4],
         "thread"=>-1,"method"=>"other","path"=>"spec/other.rb"}.map do |k,v|
         ->(r){ r["events"].find { |e| e["kind"]=="matcher_helper_call" }[k]=v }
       end].each do |mutate|
        copy = Marshal.load(Marshal.dump(doc))
        mutate.call(copy["runtime"])
        assert_raises(ArgumentError) { generate.call(copy) }
      end
      gap = doc["runtime"]["events"].find { |e| e["method"]=="gap" }
      assert_equal({"lookup"=>"same","value"=>-2},gap["return"])
      gap.delete("mutation_watch")
      assert_raises(ArgumentError) { generate.call(doc) }
      gap["mutation_watch"]=true
      gap["return"]["intermediate"]="removed"
      assert_raises(ArgumentError) { generate.call(doc) }
      gap["return"].delete("intermediate")
      gap["return"]["lookup"]="restored"
      assert_raises(ArgumentError) { generate.call(doc) }
      gap["return"]["lookup"]="changed"
      assert_raises(ArgumentError) { generate.call(doc) }
      gap["return"]["lookup"]="same"
      gap["return"]["value"]=-3 # same sign and final truth value
      File.write(lean,generate.call(doc)[:lean])
      log,status = Open3.capture2e("lake","env","lean",lean)
      refute status.success?,log
      assert_match(/decide|false/i,log)
      gap["return"]["value"]=-2
      doc["runtime"]["events"].find { |e| e["kind"]=="matcher_body" }["result"]=false
      File.write(lean,generate.call(doc)[:lean])
      log,status = Open3.capture2e("lake","env","lean",lean)
      refute status.success?,log
      assert_match(/decide|false/i,log)
    end
  end
end
