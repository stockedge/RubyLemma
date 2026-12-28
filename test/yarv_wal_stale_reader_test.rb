# frozen_string_literal: true

require "minitest/autorun"
require "sqlite3"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/gen_audit"

class WalStaleReaderTest < Minitest::Test
  def setup
    @dir = Dir.mktmpdir("w133c-")
    @path = File.join(@dir, "wal.sqlite3")

    @db1 = open_connection
    assert_equal "wal", @db1.get_first_value("PRAGMA journal_mode = WAL").downcase
    @db1.execute("CREATE TABLE accounts (id INTEGER PRIMARY KEY, balance INTEGER NOT NULL)")
    @db1.execute("INSERT INTO accounts (id, balance) VALUES (1, 100)")

    @db2 = open_connection
  end

  def teardown
    @db1&.close
    @db2&.close
    FileUtils.rm_rf(@dir)
  end

  def test_stale_reader_rolls_back_then_committed_retry_applies_fresh_update
    @db1.execute("BEGIN")
    assert_equal 100, balance(@db1, 1)

    @db2.execute("BEGIN IMMEDIATE")
    @db2.execute("UPDATE accounts SET balance = balance + 50 WHERE id = 1")
    @db2.execute("COMMIT")
    assert_equal 150, balance(@db2, 1)

    assert_equal 100, balance(@db1, 1)
    error = assert_raises(SQLite3::BusyException) do
      @db1.execute("UPDATE accounts SET balance = balance + 25 WHERE id = 1")
    end
    assert_equal 517, error.code # SQLITE_BUSY_SNAPSHOT
    assert_equal 100, balance(@db1, 1)

    # Witness the antecedent of the schedule theorem with the two live views.
    old = balance(@db1, 1)
    current = balance(@db2, 1)
    source = RailsFormal::GenAudit.base("ObservedDbHistory") + <<~LEAN

      namespace DbHistory
      private def readerDb : Database :=
        { committed := some [some #{old}], active := [(0, ⟨[some #{old}],0,true,[]⟩)] }
      private def newerDb := readerDb.finish 1 [some #{current}] true
      example : ForeignSchedule [] 0 readerDb newerDb := by
        apply ForeignSchedule.next (id := 1) (op := .write) (cells := [some #{current}]) (mid := newerDb)
        · decide
        · rfl
        · exact .idle _
      example : step [] newerDb 0 .write [some #{old + 25}] = none := by rfl
      end DbHistory
    LEAN
    assert_equal "proved", RailsFormal::GenAudit.verify(@dir,"stale.lean",source)["status"]

    @db1.execute("ROLLBACK")
    assert_equal 150, balance(@db1, 1)

    @db1.execute("BEGIN IMMEDIATE")
    assert_equal 150, balance(@db1, 1)
    @db1.execute("UPDATE accounts SET balance = balance + 25 WHERE id = 1")
    @db1.execute("COMMIT")

    assert_equal 175, balance(@db1, 1)
    assert_equal 175, balance(@db2, 1)
  end

  def test_stale_reader_rolls_back_then_retry_can_be_rolled_back
    @db1.execute("BEGIN")
    assert_equal 100, balance(@db1, 1)

    @db2.execute("BEGIN IMMEDIATE")
    @db2.execute("UPDATE accounts SET balance = balance + 40 WHERE id = 1")
    @db2.execute("COMMIT")
    assert_equal 140, balance(@db2, 1)

    assert_equal 100, balance(@db1, 1)
    error = assert_raises(SQLite3::BusyException) do
      @db1.execute("UPDATE accounts SET balance = balance + 10 WHERE id = 1")
    end
    assert_equal 517, error.code # SQLITE_BUSY_SNAPSHOT
    assert_equal 100, balance(@db1, 1)

    @db1.execute("ROLLBACK")
    assert_equal 140, balance(@db1, 1)

    @db1.execute("BEGIN IMMEDIATE")
    assert_equal 140, balance(@db1, 1)
    @db1.execute("UPDATE accounts SET balance = balance + 10 WHERE id = 1")
    assert_equal 150, balance(@db1, 1)
    @db1.execute("ROLLBACK")

    assert_equal 140, balance(@db1, 1)
    assert_equal 140, balance(@db2, 1)
  end

  private

  def open_connection
    db = SQLite3::Database.new(@path)
    db.extended_result_codes = true
    db.execute("PRAGMA busy_timeout = 0")
    db
  end

  def balance(db, id)
    db.get_first_value("SELECT balance FROM accounts WHERE id = ?", id)
  end
end
