require "minitest/autorun"
require "sqlite3"
require_relative "../lib/rails_formal/gen_schedule"

class GenOutboxDifferentialTest < Minitest::Test
  class Crash < StandardError; end

  def setup
    @db = SQLite3::Database.new(":memory:")
    @db.execute_batch(<<~SQL)
      CREATE TABLE accounts(id INTEGER PRIMARY KEY, balance INTEGER NOT NULL CHECK(balance >= 0));
      CREATE TABLE outbox(id INTEGER PRIMARY KEY AUTOINCREMENT, event_id TEXT UNIQUE NOT NULL, payload TEXT NOT NULL, delivered INTEGER NOT NULL DEFAULT 0);
      CREATE TABLE deliveries(event_id TEXT PRIMARY KEY);
      CREATE TABLE audit(event_id TEXT PRIMARY KEY, payload TEXT NOT NULL);
      INSERT INTO accounts VALUES (1, 1000), (2, 0);
    SQL
  end
  def teardown = @db.close

  def transfer!(amount, crash: false)
    @db.transaction do
      @db.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1 AND balance >= ?", [amount, amount])
      raise "insufficient funds" unless @db.changes == 1
      @db.execute("UPDATE accounts SET balance = balance + ? WHERE id = 2", [amount])
      @db.execute("INSERT INTO outbox(event_id, payload) VALUES (?, ?)", ["evt-1", %({"amount":#{amount}})])
      raise Crash if crash
    end
    true
  rescue Crash
    false
  end

  def deliver!(event_id)
    applied = 0
    @db.transaction do
      @db.execute("INSERT OR IGNORE INTO deliveries(event_id) VALUES (?)", [event_id])
      if @db.changes == 1
        payload = @db.get_first_value("SELECT payload FROM outbox WHERE event_id = ?", event_id)
        @db.execute("INSERT INTO audit(event_id, payload) VALUES (?, ?)", [event_id, payload])
        applied = 1
      end
      @db.execute("UPDATE outbox SET delivered = 1 WHERE event_id = ?", [event_id])
    end
    applied
  end

  def state
    @db.execute("SELECT id, balance FROM accounts ORDER BY id").to_a + [
      @db.get_first_value("SELECT COUNT(*) FROM outbox"),
      @db.get_first_value("SELECT COUNT(*) FROM deliveries"),
      @db.get_first_value("SELECT COUNT(*) FROM audit")
    ]
  end

  def model(amount, crash:)
    program = [["begin"],["db_add","from",-amount],["db_add","to",amount],
               ["enqueue","evt-1"],[crash ? "rollback" : "commit"]]
    programs = [program]
    programs << [["once","evt-1",["crash","ok"]],["once","evt-1",["ok"]]] unless crash
    RailsFormal::GenSchedule.new({"threads"=>programs, "jobs"=>["evt-1"],
      "db"=>{"from"=>1000, "to"=>0}, "invariants"=>[[["from","to"],1000]],
      "final"=>{"db"=>{"from"=>state[0][1], "to"=>state[1][1]}}}).explore
  end

  def test_crash_rollback_and_idempotent_replay
    refute transfer!(250, crash: true)
    assert_equal [[1, 1000], [2, 0], 0, 0, 0], state
    rollback = model(250, crash: true)
    assert_equal "delivery_incomplete", rollback["reason"]
    assert_empty rollback.fetch("state").fetch(:queue)
    assert_equal({"from"=>1000, "to"=>0}, rollback["state"]["db"])
    assert transfer!(250)
    assert_equal 1, deliver!("evt-1")
    assert_equal 0, deliver!("evt-1")
    assert_equal [[1, 750], [2, 250], 1, 1, 1], state
    assert_equal "checked", model(250, crash: false)["status"]
    assert_equal 1000, @db.get_first_value("SELECT SUM(balance) FROM accounts")
    assert_equal 1, @db.get_first_value("SELECT COUNT(*) FROM outbox WHERE delivered = 1 AND event_id = 'evt-1'")
  end
end
