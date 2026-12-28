require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_observed_laws"

class YarvDbPublicationsTest < Minitest::Test
  P = RailsFormal::YarvDbPublications
  MAP = %w[credits debits].to_h { |name| [name,["UPDATE","ledger",name,"id",7]] }
  SPEC = <<~'RUBY'
    require "active_record"
    class ReaderBase < ActiveRecord::Base
      self.abstract_class = true
      establish_connection adapter:"sqlite3",database:File.expand_path("ledger.sqlite3")
    end
    class WriterBase < ActiveRecord::Base
      self.abstract_class = true
      establish_connection adapter:"sqlite3",database:File.expand_path("ledger.sqlite3")
    end
    RSpec.describe "snapshots" do
      before(:all) do
        db = WriterBase.connection
        db.execute("PRAGMA journal_mode=WAL")
        db.execute("DROP TABLE IF EXISTS ledger")
        db.execute("CREATE TABLE ledger(id INTEGER PRIMARY KEY, credits INTEGER, debits INTEGER)")
        db.execute("INSERT INTO ledger VALUES(7,8,2)")
        ReaderBase.connection.execute("PRAGMA journal_mode=WAL")
      end
      def credits = ReaderBase.connection.select_value("SELECT credits FROM ledger WHERE id=7")
      def debits = ReaderBase.connection.select_value("SELECT debits FROM ledger WHERE id=7")
      it "keeps the read snapshot" do
        reader = ReaderBase.connection
        writer = WriterBase.connection
        reader.execute("BEGIN DEFERRED")
        expect(credits).to eq(8)
        expect(debits).to eq(2)
        writer.execute("BEGIN IMMEDIATE")
        writer.execute("UPDATE ledger SET credits=credits-3,debits=debits+3 WHERE id=7")
        expect(credits).to eq(8)
        writer.execute("COMMIT")
        expect(debits).to eq(2)
        reader.execute("COMMIT")
        expect(credits).to eq(5)
        expect(debits).to eq(5)
        reader.execute("BEGIN IMMEDIATE")
        reader.execute("UPDATE ledger SET credits=credits-1,debits=debits+1 WHERE id=7")
        reader.execute("ROLLBACK")
        expect(credits).to eq(5)
        expect(debits).to eq(5)
      end
    end
  RUBY

  def test_snapshot_and_publication_order
    check_publication(SPEC,false)
  end

  def test_pinned_read_during_writer_transaction
    spec = SPEC.sub(/    writer.execute\("BEGIN IMMEDIATE"\).*?    writer.execute\("COMMIT"\)/m,<<~'STEPS')
    ready, resume = Queue.new, Queue.new
    reader.raw_connection.create_function("pause_read",1) do |fn,value|
      ready << true
      raise "timeout" unless resume.pop(timeout:15)
      fn.result = value
    end
    worker = Thread.new do
      begin
        raise "timeout" unless ready.pop(timeout:15)
        WriterBase.connection_pool.with_connection do |db|
          db.execute("BEGIN IMMEDIATE")
          db.execute("UPDATE ledger SET credits=credits-3,debits=debits+3 WHERE id=7")
          db.execute("COMMIT")
        end
      ensure
        resume << true
      end
    end
    value = reader.select_value("SELECT pause_read(credits) FROM ledger WHERE id=7")
    worker.value
    raise "snapshot changed" unless value == 8
    expect(credits).to eq(8)
    STEPS
    refute_equal SPEC,spec
    check_publication(spec,true)
  end

  def check_publication(spec,overlap)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","ledger_spec.rb"),spec)
      provider = Object.new
      def provider.invoke(prompt)
        values = JSON.parse(prompt[/integers: (\[.*?\])/,1])
        lo,hi = values.minmax
        hi += 1 if lo == hi && !prompt.include?("equal endpoints")
        [JSON.generate(type:"text",part:{text:JSON.generate(lower:lo,upper:hi,step:1)}),
         JSON.generate(type:"step_finish",part:{reason:"stop"})].join("\n")
      end
      report = RailsFormal::YarvObservedLaws.new(provider:provider).analyze(
        root:root,dir:root,mapping:MAP,transactions:true)
      assert_equal "proved",report["status"],report["reason"] || report["certificate"].inspect
      assert_equal [1,0],report["writer_connections"]
      assert_equal [[0,1]],report["writer_chains"]
      assert_equal [8,2,8,2,5,5,5,5],report["sites"].map { |r| r["actual"] }
      traces = report.fetch("observation").fetch("traces")
      events = traces.values.first
      windows = report.dig("observation","intervals").values.first || []
      if overlap
        assert_equal 4,report["overlap_span_count"]
        assert_equal [true,false,false,false],windows.map { |s| s["read"] }
        assert_operator windows.first["stop"],:>,windows.last["stop"]
        assert_raises(ArgumentError) { P.writers("a"=>events) }
        invalid = windows.map(&:dup)
        invalid[1]["stop"] = invalid[2]["stop"]
        cert = RailsFormal::GenAudit.verify(root,"overlap.lean",P.interval_proof("a"=>invalid))
        assert_equal "unknown",cert["status"]
        assert_includes cert["diagnostic"],"strictlyOrdered"
      else
        assert_equal 0,report["overlap_span_count"]
      end
      _,chains = P.writers({"a"=>events,"b"=>events},{"a"=>windows,"b"=>windows})
      assert_equal [[0,1],[2,3]],chains
      proof = File.read(File.join(root,"observed_laws.lean"),encoding:"UTF-8")
      reversed = proof.sub(/(recordedTx\d+\[0\]'\(by decide\)),(recordedTx\d+\[1\]'\(by decide\))/,'\2,\1')
      refute_equal proof,reversed
      cert = RailsFormal::GenAudit.verify(root,"wrong.lean",reversed)
      assert_equal "unknown",cert["status"]
      assert_includes cert["diagnostic"],"chainOK"
      assert_raises(ArgumentError) { P.writers("a"=>events.take(6)) }
      assert_raises(ArgumentError) { P.writers("a"=>[events.first.merge("overlap_count"=>2)]) }
    end
  end
end
