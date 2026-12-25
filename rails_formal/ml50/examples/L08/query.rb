require "sqlite3"
puts SQLite3::Database.new(":memory:").get_first_value(File.read("main.sql"))
