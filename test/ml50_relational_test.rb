# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_relational"

class ML50RelationalTest < Minitest::Test
  R = ML50::RelationalReplay

  def test_other_connection_sees_only_committed_bags
    Dir.mktmpdir do |dir|
      path = File.join(dir, "isolation.db")
      writer = SQLite3::Database.new(path)
      reader = SQLite3::Database.new(path)
      begin
        writer.execute_batch(R::SCHEMA)
        reader.execute("PRAGMA read_uncommitted = 0")
        writer.transaction(:immediate) do
          R.install(writer, [0, 1, 0, nil, 0, 0])
          assert_equal [4, 2, 2], R.query(writer, "").last
          assert_equal [0, 0, nil], R.query(reader, "").last
          assert_raises(SQLite3::BusyException) { reader.execute("BEGIN IMMEDIATE") }
        end
        assert_equal [4, 2, 2], R.query(reader, "").last
        assert_raises(SQLite3::ConstraintException) do
          writer.transaction(:immediate) do
            writer.execute("DELETE FROM tags")
            writer.execute("INSERT INTO items VALUES (1, NULL, NULL)")
          end
        end
        assert_equal [4, 2, 2], R.query(reader, "").last
      ensure
        reader.close
        writer.close
      end
    end
  end

  def test_duplicates_nulls_ties_and_empty_aggregate
    R.with_database do |db|
      R.install(db, [0, 1, 0, nil, 0, 0])
      assert_equal [[[2, 1, nil], [2, 2, nil], [1, 1, 1], [1, 2, 1]], [4, 2, 2]], R.query(db, "")
      assert_equal [[[1, 1, 1], [1, 2, 1]], [2, 2, 2]], R.query(db, R::PREDICATE)
      R.install(db, [nil, 1, nil, 2, nil, nil])
      assert_equal [[], [0, 0, nil]], R.query(db, "")
      R.install(db, [0, nil, 0, nil, 0, 0])
      assert_equal [4, 0, nil], R.query(db, "").last
      assert_equal [[], [0, 0, nil]], R.query(db, R::PREDICATE)
    end
  end

  def test_explicit_constraints
    R.with_database do |db|
      assert db.transaction_active?
      assert_equal 0, db.get_first_value("PRAGMA read_uncommitted")
      db.execute("INSERT INTO items VALUES (1, NULL, 0)")
      assert_raises(SQLite3::ConstraintException) { db.execute("INSERT INTO items VALUES (1, 0, 0)") }
      assert_raises(SQLite3::ConstraintException) { db.execute("INSERT INTO items VALUES (2, 0, 'not an integer')") }
    end
  end

  def test_rejects_empty_and_reordered_domain
    assert_raises(RuntimeError) { R.new.compare([]) }
    wrong = JSON.generate([[0, nil, nil, nil, nil, nil], [[], [0, 0, nil]], [[], [0, 0, nil]]])
    error = assert_raises(RuntimeError) { R.new.compare(Array.new(R::DOMAIN.size, wrong)) }
    assert_match(/query mismatch/, error.message)
  end

  def test_lean_and_sqlite_on_full_domain
    result = R.new.run
    assert_equal 1296, result[:inputs]
    assert_equal 9, result[:truth_table_pairs]
    assert_equal 8, result[:statements].size
    assert_equal 208, result[:cases]["duplicates"]
    assert_equal 84, result[:cases]["mixed_null_order"]
    assert_equal %w[distinct null_equal], result[:mutations].keys.sort
  end
end
