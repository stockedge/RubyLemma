# frozen_string_literal: true

require "json"
require "sqlite3"

db = SQLite3::Database.new(":memory:")
calls = 0
db.create_function("touch", 0) { |f| calls += 1; f.result = 1 }
lhs, rhs, zero, overflow, missing, short, unicode = db.get_first_row(<<~SQL)
  SELECT -3 / 2, 3 / -2, 1 / 0, 9223372036854775807 + 1,
         NULL, 0 AND touch(), '猫' || '🙂'
SQL
puts JSON.generate({ neg_lhs: lhs, neg_rhs: rhs, zero: zero, max_plus_one: overflow,
                     null: missing, short_circuit: [short, calls], unicode: unicode }, ascii_only: true)
