require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_memory"

class YarvMemoryTest < Minitest::Test
  STALE = <<~'SPEC'
    RSpec.describe "versioned update" do
      it "overwrites an intervening update" do
        cell = {score: 10}
        ready, resume = Queue.new, Queue.new
        delta = -> { ready << true; resume.pop; 3 }
        thread = Thread.new do
          cell[:score] += delta.call
        end
        raise "timeout" unless ready.pop(timeout: 5)
        cell[:score] += 4
        resume << true
        thread.value
        expect(cell[:score]).to eq(13)
      end
    end
  SPEC
  SAFE = <<~'SPEC'
    RSpec.describe "serialized array" do
      it "protects a shared element" do
        data = Array.new(1, -2)
        lock = Mutex.new
        workers = [4,7].map do |n|
          Thread.new { lock.synchronize { data[0] += n } }
        end
        workers.each(&:value)
        expect(data[0]).to eq(9)
      end
    end
  SPEC

  def observe(source)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","memory_spec.rb"),source)
      RailsFormal::YarvMemory.analyze(root:root,dir:root)
    end
  end

  def test_lost_update_despite_passing_example
    result = observe(STALE)
    assert_equal 0,result["rspec_exit"]
    assert_equal "refuted",result["status"],result.inspect
    assert_equal "unknown",result["project_proof"]
    cell = result.fetch("cells").first
    assert_equal [3],cell["stale"]
    assert_equal [10,10,14,13,13],cell["accesses"].map { |r| r["value"] }
    Dir.mktmpdir do |dir|
      [->(c) { c["stale"].clear },
       ->(c) { c["accesses"][1]["value"] = 9 },
       ->(c) { c["accesses"][3]["offset"] += 1 },
       ->(c) { c["accesses"][3]["actor"] = 1 },
       ->(c) { c["accesses"].delete_at(3) }].each do |change|
        copy = Marshal.load(Marshal.dump(cell))
        change.call(copy)
        code = RailsFormal::YarvMemory.proof([copy])
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",code)["status"]
      end
    end
  end

  def test_intervening_write_can_restore_same_value
    result = observe(STALE.sub("cell[:score] += 4","cell[:score] = 100\n    cell[:score] = 10"))
    assert_equal "refuted",result["status"],result.inspect
    assert_equal [3],result["cells"].first["stale"]
  end

  def test_mutex_protection_and_alias
    result = observe(SAFE.sub("lock = Mutex.new","other = data\n    lock = Mutex.new").sub("data[0] +=","other[0] +="))
    assert_equal "observed",result["status"],result.inspect
    assert_equal [],result["cells"].first["stale"]
    assert_equal 9,result["cells"].first["accesses"].last["value"]
    assert_equal "unknown",result["project_proof"]
  end

  def test_unbound_indices_and_mutations
    [STALE.sub("cell[:score] += 4","cell.store(:score,14)"),
     STALE.sub("cell[:score] += 4","key = :score; cell[key] += 4"),
     STALE.sub("cell[:score] += 4","cell[:score] += 2; cell[:score] += 2"),
     STALE.sub("eq(13)","eq(17)")].each do |source|
      result = observe(source)
      assert_equal "unknown",result["status"],result.inspect
      refute result.key?("certificate")
    end
  end
end
