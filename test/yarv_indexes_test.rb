require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_memory"

class YarvIndexesTest < Minitest::Test
  STALE = <<~'SPEC'
    RSpec.describe "versioned update" do
      it "overwrites an intervening update" do
        cell = {score: 10}
        calls = 0
        key = -> { calls += 1; :score }
        ready, resume = Queue.new, Queue.new
        delta = -> { ready << true; resume.pop; 3 }
        thread = Thread.new do
          cell[key.call] += delta.call
        end
        raise "timeout" unless ready.pop(timeout: 5)
        k = :score; cell[k] += 2; cell[k] += 2
        resume << true
        thread.value
        raise 'key evaluated again' unless calls == 1
        expect(cell[:score]).to eq(13)
      end
    end
  SPEC
  NESTED = <<~'SPEC'
    # frozen_string_literal: true
    RSpec.describe "nested" do
      it "looks up dynamic elements once" do
        data = [[-3,5]]
        guard = Mutex.new
        workers = [1,4].map do |n|
          Thread.new do
            key = -1
            guard.synchronize { data[0][key] += n }
          end
        end
        workers.each(&:value)
        expect(data[0][1]).to eq(10)
      end
    end
  SPEC

  def observe(source)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      path = File.join(root,"spec","memory_spec.rb")
      File.binwrite(path,source)
      result = RailsFormal::YarvMemory.analyze(root:root,dir:root,dynamic:true)
      assert_equal source.b,File.binread(path)
      result
    end
  end

  def test_key_side_effect_and_multiple_sites_on_same_line
    r = observe(STALE)
    assert_equal 0,r["rspec_exit"]
    assert_equal "refuted",r["status"],r.inspect
    assert_equal "unknown",r["project_proof"]
    cell = r.fetch("cells").first
    assert_equal [5],cell["stale"]
    rows = cell.fetch("accesses")
    assert_equal [10,10,12,12,14,13,13],rows.map { |e| e["value"] }
    assert_equal rows[1]["line"],rows[3]["line"]
    refute_equal rows[1]["offset"],rows[3]["offset"]
    assert_equal rows.first["invocation"],rows[5]["invocation"]
    rows.each { |e| assert_equal "[",STALE.byteslice(e["offset"],1) }
    assert_equal [Digest::SHA256.hexdigest(STALE)],rows.map { |e| e["file_sha256"] }.uniq
    rows[5]["invocation"] += 100
    Dir.mktmpdir do |dir|
      code = RailsFormal::YarvMemory.proof([cell])
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"invalid.lean",code)["status"]
    end
  end

  def test_nested_indexes_negative_alias_and_same_site
    r = observe(NESTED)
    assert_equal "observed",r["status"],r.inspect
    cell = r.fetch("cells").first
    assert_equal ["integer",1],cell["key"]
    rows = cell.fetch("accesses")
    assert_equal 10,rows.last["value"]
    assert_equal rows[0]["offset"],rows[2]["offset"]
    refute_equal rows[0]["invocation"],rows[2]["invocation"]
  end

  def test_key_changed_by_rhs_and_identity_hash
    changed = <<~'SPEC'
      RSpec.describe "change" do
        it do
          data = {"a"=>1,"b"=>3}
          k = "a".dup
          Thread.new { data[k] += (k.replace("b"); 2) }.value
          expect(data["b"]).to eq(3)
        end
      end
    SPEC
    [changed,STALE.sub("{score: 10}","{score: 10}.compare_by_identity")].each do |source|
      r = observe(source)
      assert_equal 0,r["rspec_exit"]
      assert_equal "unknown",r["status"],r.inspect
      refute r.key?("certificate")
    end
  end

  def test_typed_keys_and_non_ascii_prefix
    source = STALE.sub("k = :score;",'label = "\u{3042}"; k = :score;').sub("    cell = {score: 10}",'    cell = {"score"=>8, score: 10}')
    source = source.gsub('\\u{3042}',[0x3042].pack("U"))
    source = source.sub("    expect(cell[:score])",'    cell["score"] += 2; expect(cell[:score])')
    r = observe(source)
    assert_equal "refuted",r["status"],r.inspect
    assert_equal [["symbol","score"]],r["cells"].map { |cell| cell["key"] }
    r["cells"].first["accesses"].each { |e| assert_equal "[",source.byteslice(e["offset"],1) }
  end

  def test_rejects_source_changed_only_during_load
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      path = File.join(root,"spec","memory_spec.rb")
      File.binwrite(path,STALE)
      doc,code = RailsFormal::GenRuntime.execute(root,"spec",observe_memory: :indexes)
      assert_equal 0,code
      files = RailsFormal::YarvLocks.sources(root)
      doc.fetch("events").first["file_sha256"] = "0"*64
      error = assert_raises(ArgumentError) do
        RailsFormal::YarvMemory.bind(root,files,doc["events"],dynamic:true)
      end
      assert_equal "loaded source mismatch",error.message
    end
  end
end
