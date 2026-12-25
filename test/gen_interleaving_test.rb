# frozen_string_literal: true
require "minitest/autorun"
require "timeout"
require_relative "../lib/rails_formal/gen_schedule"

class GenInterleavingTest < Minitest::Test
  # Replay a shortest model trace on real Ruby threads. The coordinator controls
  # timing only. Thread-local registers and actual Mutex ownership are independent.
  def replay(programs, events)
    memory = {"n"=>0}
    locks = {"a"=>Mutex.new, "b"=>Mutex.new}
    inbox = programs.map { Queue.new }
    completed = Queue.new
    workers = inbox.map do |q|
      Thread.new do
        register = nil
        while (cmd = q.pop)
          op, key = cmd
          case op
          when "lock" then locks.fetch(key).lock
          when "unlock" then locks.fetch(key).unlock
          when "probe" then completed << locks.fetch(key).try_lock; next
          when "read" then register = memory.fetch(key)
          when "inc" then register += key
          when "write" then memory[key] = register
          else raise "bad replay command"
          end
          completed << true
        end
      ensure
        locks.each_value { |lock| lock.unlock if lock.owned? }
      end
    end
    Timeout.timeout(5) do
      events.each do |i,cmd|
        inbox.fetch(i) << cmd
        assert completed.pop
      end
      yield memory,inbox,completed
    end
  ensure
    inbox.each { |q| q << nil }
    workers.each { |w| w.join(1) || w.kill.join }
  end

  def test_stale_write_matches_real_execution
    body = [["read","n"],["inc",1],["write","n"]]
    programs = [body,body]
    result = RailsFormal::GenSchedule.new({"threads"=>programs,"memory"=>{"n"=>0}}).explore
    assert_equal "stale_write", result["reason"]
    replay(programs,result["trace"]) do |memory|
      assert_equal 1, memory.fetch("n")
      assert_equal memory, result["state"]["memory"]
    end
  end

  def test_both_waiters_are_blocked
    programs = [%w[a b],%w[b a]].map do |first,second|
      [["lock",first],["lock",second],["unlock",second],["unlock",first]]
    end
    result = RailsFormal::GenSchedule.new({"threads"=>programs}).explore
    assert_equal "deadlock", result["reason"]
    replay(programs,result["trace"]) do |_,inbox,completed|
      programs.each_with_index do |program,i|
        next_lock = program.fetch(result["state"][:pc][i]).last
        inbox[i] << ["probe",next_lock]
        refute completed.pop
      end
    end
  end
end
