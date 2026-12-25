# frozen_string_literal: true
# Loaded only in an isolated replay subprocess.
require "active_job"
require "json"

module RailsFormal
  class GenDeliveryJob < ActiveJob::Base
    self.logger = Logger.new(nil)
    self.queue_adapter = :test

    def self.dispatch(conn,key,op,outcome,&effect)
      payload = conn.get_first_value("SELECT payload FROM envelopes WHERE name=?",[key])
      unless payload
        job = perform_later(key)
        entry = queue_adapter.enqueued_jobs.shift
        raise "enqueue mismatch" unless entry && entry["job_id"] == job.job_id
        payload = JSON.generate(entry.select { |k,_| String === k })
        conn.execute("INSERT INTO envelopes VALUES (?,?,?)",[key,job.job_id,payload])
      end
      data = JSON.parse(payload)
      raise "wrong job" unless data["job_class"] == name && data["arguments"] == [key]
      Thread.current[:delivery_probe] = [conn,key,op,outcome,effect]
      ActiveJob::Base.execute(data)
    ensure
      Thread.current[:delivery_probe] = nil
    end

    def perform(key)
      conn,expected,op,outcome,effect = Thread.current.fetch(:delivery_probe)
      raise "argument mismatch" unless key == expected
      conn.execute("INSERT INTO attempts VALUES (?,?,?,?)",[key,job_id,op,outcome])
      effect.call
    end
  end
end
