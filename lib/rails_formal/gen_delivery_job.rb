# frozen_string_literal: true
# Loaded only in an isolated replay subprocess.
require "active_job"
require "json"

module RailsFormal
  class GenDeliveryJob < ActiveJob::Base
    class BodyError < StandardError; end
    self.logger = Logger.new(nil)
    self.queue_adapter = :test

    def self.envelope(conn,key)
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
      data
    end

    def self.dispatch(conn,key,op,outcome,worker: nil,retry_limit: nil,&effect)
      data = nil
      if worker
        worker.with_claim(key) { data = envelope(conn,key) }
      else
        data = envelope(conn,key)
      end
      return execute_attempt(conn,key,op,outcome,data,worker,nil,effect) unless retry_limit

      # Keep the original envelope across rollbacks. All attempt-local changes
      # commit together, including either the acknowledgement or the next retry.
      conn.transaction(:immediate) do
        raise "not pending" unless conn.get_first_value("SELECT phase FROM jobs WHERE name=?",[key]) == "pending"
        execute_attempt(conn,key,op,outcome,data,worker,retry_limit,effect)
        if outcome == "ok"
          conn.execute("UPDATE jobs SET phase='ack' WHERE name=? AND phase='pending'",[key])
          raise "missing acknowledgement" unless conn.changes == 1
        end
      end
    end

    def self.execute_attempt(conn,key,op,outcome,data,worker,retry_limit,effect)
      if retry_limit
        prior = conn.get_first_value("SELECT count(*) FROM attempts WHERE name=?",[key])
        raise "retry limit exceeded" if prior > retry_limit
        if prior.positive?
          payload = conn.get_first_value("SELECT payload FROM retries WHERE name=?",[key])
          entry = JSON.parse(payload) if payload
          raise "missing retry" unless entry && entry["job_id"] == data["job_id"] &&
            entry["executions"] == prior && entry["arguments"] == [key] && entry["job_class"] == name
          data = entry.select { |k,_| String === k }
        end
      end
      Thread.current[:delivery_probe] = [conn,key,op,outcome,effect,worker,retry_limit,payload]
      result = ActiveJob::Base.execute(data)
      raise "missing body exception" if %w[raise_before raise_after].include?(outcome)
      result
    rescue BodyError => error
      raise unless error.message == outcome && %w[raise_before raise_after].include?(outcome)
      count = conn.get_first_value("SELECT count(*) FROM effects WHERE name=?",[key])
      conn.execute("INSERT INTO body_errors VALUES (?,?,?)",[key,outcome,count])
      if retry_limit && prior < retry_limit
        retry_data = queue_adapter.enqueued_jobs.shift
        raise "retry not enqueued" unless retry_data && retry_data["job_id"] == data["job_id"]
        payload = JSON.generate(retry_data.select { |k,_| String === k })
        conn.execute("INSERT INTO retries VALUES (?,?)",[key,payload])
      end
    ensure
      Thread.current[:delivery_probe] = nil
    end

    def perform(key)
      conn,expected,op,outcome,effect,worker,retry_limit,payload = Thread.current.fetch(:delivery_probe)
      raise "argument mismatch" unless key == expected
      record = -> { conn.execute("INSERT INTO attempts VALUES (?,?,?,?)",[key,job_id,op,outcome]) }
      if payload
        raise "missing retry transaction" unless conn.transaction_active?
        conn.execute("DELETE FROM retries WHERE name=? AND payload=?",[key,payload])
        raise "retry already consumed" unless conn.changes == 1
        raise "stale retry" unless conn.get_first_value("SELECT count(*) FROM attempts WHERE name=?",[key]) == executions-1
        conn.execute("INSERT INTO redeliveries VALUES (?,?)",[key,executions])
        record.call
      else
        worker ? worker.with_claim(key,&record) : record.call
      end
      raise BodyError, outcome if outcome == "raise_before"
      result = effect.call
      raise BodyError, outcome if outcome == "raise_after"
      result
    rescue BodyError => error
      retry_job(wait: 0,error:error) if retry_limit && executions <= retry_limit
      raise
    end
  end
end
