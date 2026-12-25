# frozen_string_literal: true
require_relative "gen_delivery_sqlite"

module RailsFormal
  module GenDeliveryWitness
    DELIVERY = File.read(File.join(__dir__,"delivery_witness.lean"),encoding:"UTF-8")

    # A checked graph gets one concrete sample, preferring a crash when enabled.
    # Refutations must use the original witness, including its outcome choices.
    def delivery_path(result)
      state = initial_state
      trace = []
      if result["status"] == "checked"
        @threads.sum(&:length).times do
          choices = @threads.each_index.flat_map { |i| successors(state,i) }
          state,event = choices.find { |_,e| e[2] == "crash" } || choices.first
          return unless state
          trace << event
        end
        return if violation(state,true)
        reason = "delivered"
      else
        return unless %w[lost_job duplicate_effect delivery_incomplete].include?(result["reason"])
        trace = result.fetch("trace")
        trace.each do |event|
          i = event.first
          return unless Integer === i && i.between?(0,@threads.size-1)
          state,_ = successors(state,i).find { |_,e| e == event }
          return unless state
        end
        reason = result["reason"]
        return unless state == result["state"]
      end
      [trace,state,reason]
    end

    def delivery_witness(result,dir)
      unknown = {"status"=>"unknown","reason"=>"unsupported_delivery"}
      return unknown if @jobs.size > 32 || @threads.size > 32 || @threads.sum(&:length) > 128
      return unknown unless @initial["db"].size <= 128 && @initial["db"].keys.all?(String)
      jobs = @jobs.each_with_index.to_h
      keys = @initial["db"].keys
      programs = @threads.map do |program|
        ops = program.map do |op,key,value,*extra|
          return unknown unless extra.empty?
          case op
          when *GenTraceWitness::TX_OPS.keys then ".sql .#{GenTraceWitness::TX_OPS.fetch(op)}"
          when "db_add" then ".sql (.dbAdd #{keys.index(key)} (#{value}))"
          when "enqueue","recover" then ".#{op} #{jobs.fetch(key)}"
          when "once","attempt","publish"
            ".#{op} #{jobs.fetch(key)} [#{value.map { |v| "."+v }.join(',')}]"
          else return unknown
          end
        end
        "[#{ops.join(',')}]"
      end
      trace,state,reason = delivery_path(result)
      return unknown unless trace && !state[:tx]
      expected = {"db"=>state["db"],"effects"=>state[:effects],"queue"=>state[:queue]}
      events = trace.map { |i,_,r| "(#{i},#{r ? "some .#{r}" : "none"})" }
      mode = @publication || "pending"
      claim = case reason
      when "lost_job" then "s.queue.contains .lost"
      when "duplicate_effect" then "s.effects.any (fun n => n > 1)"
      when "delivered","delivery_incomplete"
        neg = reason == "delivered" ? "" : "!"
        "s.todo.all List.isEmpty && #{neg}(s.queue.all (fun p => p == .ack) && s.effects.all (fun n => n == 1))"
      end
      queue = @jobs.map { |k| "."+state[:queue].fetch(k,"absent") }
      proof = GenTraceWitness::MODEL + DELIVERY + <<~LEAN

        open Delivery
        def start := initial [#{programs.join(',')}] [#{@initial["db"].values.join(',')}] .#{mode} #{@jobs.size}
        theorem deliveryWitness :
            (run start [#{events.join(',')}]).map (fun s =>
              s.core.owner.isNone && s.core.db == [#{keys.map { |k| state["db"].fetch(k) }.join(',')}] &&
              s.queue == [#{queue.join(',')}] && s.effects == [#{@jobs.map { |k| state[:effects][k] }.join(',')}] &&
              (#{claim})) = some true := by decide
      LEAN
      return unknown if proof.bytesize > 131072
      {"reason"=>reason,"scope"=>"one_schedule","trace"=>trace,"expected"=>expected,
       "certificate"=>GenAudit.verify(dir,"delivery_witness.lean",proof),
       "sqlite"=>GenDeliverySqlite.replay(@initial["db"],@jobs,mode,trace,expected)}
    rescue KeyError,ArgumentError,TypeError
      unknown
    end
  end
end
