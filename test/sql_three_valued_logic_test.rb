# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"

class SqlThreeValuedLogicTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_activerecord_sql_capture_matches_lean_three_valued_logic_null_join_and_counts
    ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
    rails_dir = File.join(ROOT, "rails_example")
    script = <<~'RUBY'
      require "json"
      require "active_record"
      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
      ActiveRecord::Schema.define do
        suppress_messages do
          create_table :sql3vl_accounts do |t|
            t.string :name, null: false
          end
          create_table :sql3vl_invoices do |t|
            t.integer :account_id
            t.string :status
            t.integer :amount
          end
        end
      end
      class Sql3vlAccount < ActiveRecord::Base
        has_many :sql3vl_invoices, foreign_key: :account_id
      end
      class Sql3vlInvoice < ActiveRecord::Base
        belongs_to :sql3vl_account, foreign_key: :account_id, optional: true
      end

      a1 = Sql3vlAccount.create!(name: "Acme")
      a2 = Sql3vlAccount.create!(name: "Orphanless")
      Sql3vlInvoice.create!(account_id: a1.id, status: "paid", amount: 100)
      Sql3vlInvoice.create!(account_id: a1.id, status: "open", amount: 200)
      Sql3vlInvoice.create!(account_id: nil, status: nil, amount: nil)

      captured_sql = []
      sub = ActiveSupport::Notifications.subscribe("sql.active_record") do |_n, _s, _f, _id, payload|
        captured_sql << payload[:sql] unless payload[:name] == "SCHEMA"
      end

      paid = Sql3vlInvoice.where(status: "paid").count
      not_paid = Sql3vlInvoice.where.not(status: "paid").count
      total = Sql3vlInvoice.count
      non_null_amount = Sql3vlInvoice.count(:amount)
      inner_join_cnt = Sql3vlAccount.joins(:sql3vl_invoices).count
      left_join_cnt = Sql3vlAccount.left_joins(:sql3vl_invoices).count

      ActiveSupport::Notifications.unsubscribe(sub)
      puts JSON.generate({
        "paid" => paid,
        "not_paid" => not_paid,
        "total" => total,
        "non_null_amount" => non_null_amount,
        "inner_join_cnt" => inner_join_cnt,
        "left_join_cnt" => left_join_cnt,
        "captured_sql_count" => captured_sql.length,
        "has_left_outer_join_sql" => captured_sql.any? { |s| s.match?(/LEFT OUTER JOIN/i) },
        "has_not_eq_sql" => captured_sql.any? { |s| s.match?(/!=|<>/i) }
      })
    RUBY

    env = { "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile") }
    out, err, status = Open3.capture3(env, ruby34, "-rbundler/setup", "-e", script, chdir: rails_dir)
    assert status.success?, "ActiveRecord SQL3VL probe failed: #{err}\n#{out}"

    obs = JSON.parse(out.lines.last.to_s)
    # Matches Rails.SqlThreeValuedLogic.where_and_where_not_drops_null_rows
    assert_equal 1, obs["paid"]
    assert_equal 1, obs["not_paid"]
    assert_equal 3, obs["total"]
    assert obs["paid"] + obs["not_paid"] < obs["total"], "SQL 3VL must drop NULL row from both where and where.not"
    assert_equal 2, obs["non_null_amount"]
    assert obs["non_null_amount"] <= obs["total"]
    assert_equal 2, obs["inner_join_cnt"]
    assert_equal 3, obs["left_join_cnt"]
    assert obs["inner_join_cnt"] <= obs["left_join_cnt"]
    assert obs["captured_sql_count"] >= 6
    assert_equal true, obs["has_left_outer_join_sql"]
  end
end
