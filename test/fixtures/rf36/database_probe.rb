# frozen_string_literal: true

require "active_record"
require "sqlite3"
require "json"
require "digest"
require_relative "service"
require_relative "policy"

def snapshot(reader)
  { requests: reader.execute("SELECT * FROM leave_requests ORDER BY id"),
    employees: reader.execute("SELECT * FROM employees ORDER BY id"),
    audits: reader.execute("SELECT * FROM audits ORDER BY rowid") }
end

def observe(approved, request_id, employee_id, call: nil, index: nil)
  path = File.expand_path("leave-#{index || approved}-#{request_id}-#{employee_id}.sqlite3")
  ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: path)
  connection = ActiveRecord::Base.connection
  writer = connection.raw_connection
  writer.execute_batch(<<~SQL)
    CREATE TABLE leave_requests(id INTEGER PRIMARY KEY, approved INTEGER NOT NULL);
    CREATE TABLE employees(id INTEGER PRIMARY KEY);
    CREATE TABLE audits(request_id INTEGER NOT NULL, approved INTEGER NOT NULL);
    INSERT INTO leave_requests VALUES (17,0), (18,0);
    INSERT INTO employees VALUES (42), (43);
  SQL
  reader = SQLite3::Database.new(path, readonly: true)
  before = snapshot(reader)
  changes = writer.total_changes
  statements = []
  writer.trace { |sql| statements << sql }
  decision = nil
  if call
    begin
      approved = Rf36NeutralPolicy.approve?(**call.transform_keys(&:to_sym))
      raise "expected a boolean decision" unless approved.equal?(true) || approved.equal?(false)
      decision = { allowed: approved }
    rescue ArgumentError => error
      decision = { error_class: error.class.name }
      approved = nil
    end
  end
  unless approved.nil?
    Rf36LeaveService.call(connection: connection, approved: approved, request_id: request_id, employee_id: employee_id)
  end
  writer.trace
  raise "transaction left open" if writer.transaction_active?
  { request_id: request_id, employee_id: employee_id, before: before, durable: snapshot(reader),
    decision: decision, changes: writer.total_changes - changes, statements: statements }
ensure
  reader&.close
  ActiveRecord::Base.connection_pool.disconnect!
end

inputs = File.binread("calls.json")
if ARGV == ["--one-frame"]
  key, approved, request, employee = JSON.parse(inputs)
  frame = observe(approved, request, employee)
  puts JSON.generate(frames: { key => frame }, inputs_sha256: Digest::SHA256.hexdigest(inputs),
                     policy_sha256: Digest::SHA256.file("policy.rb").hexdigest,
                     service_sha256: Digest::SHA256.file("service.rb").hexdigest,
                     active_record: ActiveRecord.version.to_s, sqlite: SQLite3::SQLITE_VERSION)
  exit
end
cases = JSON.parse(inputs).each_with_index.map do |call, index|
  digest = Digest::SHA256.hexdigest(JSON.generate(call))
  observe(nil, 17, 42, call: call, index: index).merge(index: index, call_sha256: digest)
end
puts JSON.generate(cases: cases, inputs_sha256: Digest::SHA256.hexdigest(inputs),
                   policy_sha256: Digest::SHA256.file("policy.rb").hexdigest,
                   service_sha256: Digest::SHA256.file("service.rb").hexdigest,
                   active_record: ActiveRecord.version.to_s, sqlite: SQLite3::SQLITE_VERSION,
                   frames: { approved: observe(true, 17, 42), rejected: observe(false, 17, 42),
                             approved_other: observe(true, 18, 43), rejected_other: observe(false, 18, 43),
                             approved_17_43: observe(true, 17, 43), rejected_17_43: observe(false, 17, 43),
                             approved_18_42: observe(true, 18, 42), rejected_18_42: observe(false, 18, 42) })
