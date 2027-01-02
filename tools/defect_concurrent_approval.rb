# frozen_string_literal: true

require "sqlite3"
require_relative "defect_transaction_models"

module DefectConcurrentApproval
  module_function

  F = DefectRegressionFixture
  SCENARIO = "toctou_race"
  BASE = F::Base

  def worker(id, inbox, outbox)
    Thread.new do
      BASE.connection_pool.with_connection do |conn|
        state = { "worker_reads" => {} }
        outbox << [id, conn.raw_connection.object_id]
        while (step = inbox.pop)
          action = DefectTransactionModels.action(SCENARIO, step.fetch(:name))
          raise "wrong worker" unless action.fetch("worker") == id
          if step[:gate]
            outbox << [id, :ready]
            raise "release timeout" unless step[:gate].pop(timeout: 15)
          end
          args = { scenario: SCENARIO, action: action, state: state }
          result = if step[:name].start_with?("r")
                     F.read_check(**args)
                   else
                     F.commit_approve(**args, mode: step.fetch(:mode))
                   end
          raise "transaction left open" if conn.transaction_open?
          outbox << [id, result.merge("step" => step[:name])]
        end
      end
    rescue StandardError => error
      outbox << [id, error]
    end
  end

  def collect(queue, ids)
    replies = ids.size.times.map do
      response = queue.pop(timeout: 15)
      raise "worker timeout" unless response
      raise response.last if response.last.is_a?(Exception)

      response
    end.to_h
    raise "missing or repeated worker" unless replies.keys.sort == ids.sort

    replies.values_at(*ids)
  end

  def exercise(schedule, mode)
    queues = [Queue.new, Queue.new]
    replies = Queue.new
    threads = queues.each_index.map { |i| worker(i, queues[i], replies) }
    connections = collect(replies, [0, 1])
    raise "shared connection" unless connections.uniq.size == 2

    batches = schedule == "parallel" ? [%w[r0 r1], %w[c0 c1]] : schedule.map { |step| [step] }
    events = batches.flat_map do |batch|
      ids = batch.map { |name| Integer(name[1]) }
      gate = Queue.new if batch.size == 2
      ids.zip(batch).each { |id, name| queues[id] << { name: name, mode: mode, gate: gate } }
      if gate
        raise "missing barrier" unless collect(replies, ids) == [:ready, :ready]
        ids.size.times { gate << true }
      end
      collect(replies, ids)
    end
    [connections, events]
  ensure
    queues.each(&:close)
    stalled = threads.reject { |t| t.join(20) }
    stalled.each { |t| t.kill.join }
    raise "worker failed to stop" unless stalled.empty?
  end

  def durable(path)
    reader = SQLite3::Database.new(path, readonly: true)
    requests = reader.execute("SELECT id, approved_by_id, status FROM dr_leave_requests ORDER BY id")
    unless requests.map(&:first) == [1, 2] && requests.all? { |_, id, status| [[nil, "pending"], [3, "approved"]].include?([id, status]) }
      raise "invalid request rows"
    end
    raise "unexpected audit" unless reader.get_first_value(
      "SELECT COUNT(*) FROM dr_audit_entries WHERE event NOT IN ('leave_approved','leave_approval_rejected')"
    ).zero?
    { balance: reader.get_first_value("SELECT balance FROM dr_accounts WHERE id = 1"),
      approved: reader.execute("SELECT id FROM dr_leave_requests WHERE approved_by_id = 3 ORDER BY id").flatten,
      audited: reader.execute("SELECT request_id FROM dr_audit_entries WHERE event = 'leave_approved' ORDER BY request_id").flatten,
      rejected: reader.execute("SELECT request_id FROM dr_audit_entries WHERE event = 'leave_approval_rejected' ORDER BY request_id").flatten }
  ensure
    reader&.close
  end

  def check!(row, reference)
    mode, balance, schedule, events, state = row.fetch_values(:mode, :balance, :schedule, :events, :durable)
    steps = schedule == "parallel" ? %w[r0 r1 c0 c1] : schedule
    raise "wrong event order" unless events.map { |e| e.fetch("step") } == steps
    parallel = schedule == "parallel"
    if parallel
      raise "missing shared read" unless events.take(2).all? { |e| e["status"] == "read_ok" && e["observed_balance"] == balance }
      expected = mode == "fixed" && balance == 1 ? %w[approved rejected] : %w[approved approved]
      raise "wrong commit responses" unless events.last(2).map { |e| e.fetch("status") }.sort == expected
    else
      schedule.each_index do |i|
        prefix = reference.fetch(schedule.take(i + 1))
        code = DefectTransactionModels::CODES.index(events.fetch(i).fetch("status"))
        raise "prefix mismatch" unless code == prefix.fetch(mode.to_sym).first
      end
      outcome = reference.fetch(schedule).fetch(mode.to_sym)
      actual = [state[:balance], state[:approved].size, state[:audited].size]
      raise "durable state mismatch" unless actual == outcome.drop(1)
    end
    approved = events.select { |e| e["status"] == "approved" }
    ids = approved.map { |e| Integer(e.fetch("step")[1]) + 1 }.sort
    rejected = events.filter_map { |e| Integer(e["step"][1]) + 1 if e["step"].start_with?("c") && e["status"] == "rejected" }
    raise "wrong approval IDs" unless approved.all? { |e| e["request_id"] == Integer(e["step"][1]) + 1 }
    expected_state = { balance: balance - ids.length, approved: ids, audited: ids, rejected: rejected.sort }
    raise "wrong committed rows" unless state == expected_state
  end

  def run
    report = DefectTransactionModels.run
    reference = report[:cases].select { |r| r[:scenario] == SCENARIO }.to_h { |r| [r[:steps], r] }
    schedules = reference.keys.select { |steps| steps.length == 4 }
    raise "incomplete schedule set" unless schedules.size == 6

    runs = []
    Dir.mktmpdir("rf02-threads") do |dir|
      F.reset_data!
      template = File.join(dir, "schema.sqlite3")
      conn = BASE.connection
      conn.execute("VACUUM INTO #{conn.quote(template)}")
      cases = schedules.map { |seq| [seq, 1] } + [["parallel", 1], ["parallel", 2]]
      cases.product(%w[buggy fixed]).each do |(schedule, balance), mode|
        path = File.join(dir, "run-#{runs.size}.sqlite3")
        FileUtils.cp(template, path)
        BASE.establish_connection(adapter: "sqlite3", database: path, pool: 3, timeout: 5000)
        F.seed!(SCENARIO, "balance" => balance)
        connections, events = exercise(schedule, mode)
        row = { mode: mode, balance: balance, schedule: schedule, connections: connections,
                events: events, durable: durable(path) }
        check!(row, reference)
        runs << row
      ensure
        BASE.connection_pool.disconnect!
      end
    end
    report.slice(:task, :fixture_sha256, :evidence, :active_record, :sqlite, :ruby).merge(
      runs: runs, runner_sha256: Digest::SHA256.file(__FILE__).hexdigest,
      reference_sha256: report.fetch(:runner_sha256))
  end
end

puts JSON.pretty_generate(DefectConcurrentApproval.run) if $PROGRAM_NAME == __FILE__
