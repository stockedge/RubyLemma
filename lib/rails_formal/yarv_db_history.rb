# frozen_string_literal: true
require_relative "gen_db_delta"

module RailsFormal
  module YarvDbHistory
    module_function
    OPS = {"EMPTY_COMMIT"=>"endPending","EMPTY_ROLLBACK"=>"endPending",
           "DEFER"=>"deferStart","ACQUIRE"=>"acquire","BEGIN"=>"start","ROLLBACK"=>"rollback","COMMIT"=>"commit",
           "UPDATE"=>"write","INSERT"=>"write","DELETE"=>"write"}.freeze

    NAMED = {"IMPLICIT_START"=>"implicitStart","DEFER_SAVEPOINT"=>"deferSave",
             "DEFER_RELEASE"=>"deferRelease","DEFER_ROLLBACK_TO"=>"deferUndo",
             "SAVEPOINT"=>"savepoint","RELEASE"=>"release","ROLLBACK_TO"=>"rollbackTo"}.freeze

    def validate(mapping)
      GenDbDelta.snapshot_mapping(mapping)
      raise ArgumentError,"invalid accessor" unless mapping.keys.all? { |k| String === k && /\A[a-z_]\w*\z/.match?(k) }
    end

    def interval_check(events,sequence,spans)
      ticks = events.map { |e| e.fetch("tick") }
      nat = ->(n) { Integer === n && n >= 0 }
      raise ArgumentError,"invalid trace clock" unless ticks.all?(&nat) && ticks == ticks.sort
      connections = events.map { |e| e.fetch("connection") }.uniq
      stamps = ticks.dup
      windows = spans.map do |s|
        first,last,fiber,connection,read = s.values_at("start","stop","fiber","connection","read")
        unless [first,last,fiber,connection].all?(&nat) && connections.include?(connection) &&
               (true.equal?(read) || false.equal?(read))
          raise ArgumentError,"invalid SQL interval"
        end
        stamps.push(first,last)
        "⟨#{first},#{last},#{fiber},#{connection},#{read}⟩"
      end
      raise ArgumentError,"ambiguous SQL clock" unless stamps.uniq.size == stamps.size
      timed = ticks.zip(sequence).map { |t,op| "(#{t}, #{op})" }
      "DbHistory.checkOverlaps observedInts [#{timed.join(', ')}] [#{windows.join(', ')}]"
    end

    def proof(rows,doc,mapping)
      validate(mapping)
      raise ArgumentError,"incomplete SQL history" unless doc.fetch("db_errors").empty?
      traces = doc.fetch("traces")
      intervals = doc.fetch("intervals",{})
      raise ArgumentError,"unbound SQL intervals" unless Hash === intervals && (intervals.keys - traces.keys).empty?
      raise ArgumentError,"unbound DB example" unless traces.keys.sort == doc.fetch("examples").keys.sort
      keys = mapping.keys.sort
      linked = []
      seen = []
      workers = rows.any? { |row| row.key?("worker") } ||
        traces.values.any? { |events| events.any? { |e| e.key?("worker") } }
      actor = lambda do |entry|
        value = entry["worker"]
        raise ArgumentError,"invalid DB worker" unless Integer === value && value >= 0
        value
      end
      actors = rows.map(&actor) if workers
      links = []
      checks = []
      lists = traces.map do |id,events|
        spans = intervals.fetch(id,[])
        unless Array === spans && spans.size == events.first&.fetch("overlap_count",0) && spans.size != 1
          raise ArgumentError,"incomplete SQL intervals"
        end
        names = {}
        connections = events.map { |e| e["connection"] }.uniq
        unless events.none? { |e| e.key?("connection") } || connections == connections.each_index.to_a
          raise ArgumentError,"missing or noncanonical connection ID"
        end
        multiple = !spans.empty? || connections.size > 1 || events.any? do |e|
          %w[DEFER ACQUIRE EMPTY_COMMIT EMPTY_ROLLBACK IMPLICIT_START
             DEFER_SAVEPOINT DEFER_RELEASE DEFER_ROLLBACK_TO].include?(e["op"])
        end
        sequence = events.map do |event|
          worker = actor.call(event) if workers
          cells = event.fetch("state").map do |v|
            raise ArgumentError unless v.nil? || Integer === v
            v.nil? ? "none" : "some (#{v})"
          end
          if event["op"] == "observe"
            i = event.fetch("event")
            raise ArgumentError unless Integer === i && i >= 0
            row = rows.fetch(i)
            raise ArgumentError unless row["example"] == id && row["event"] == i
            seen << i
            links << "(#{i}, #{worker})" if workers
            slot = keys.index(row["accessor"])
            linked << row["accessor"] if slot
            op = ".observe #{i} #{slot ? "(some #{slot})" : "none"}"
          elsif NAMED.key?(event["op"])
            name = event.fetch("savepoint")
            raise ArgumentError unless String === name && /\A[a-z_]\w*\z/.match?(name)
            names[name] ||= names.size
            op = ".#{NAMED.fetch(event["op"])} #{names.fetch(name)}"
          else
            op = ".#{OPS.fetch(event.fetch('op'))}"
          end
          connection = event.fetch("connection",0)
          raise ArgumentError unless Integer === connection && connection >= 0
          prefix = multiple ? "#{connection}, " : ""
          "(#{prefix}#{op}, [#{cells.join(', ')}])"
        end
        indices = events.filter_map { |e| e["event"] }
        checks << interval_check(events,sequence,spans) unless spans.empty?
        raise ArgumentError if indices.empty? || indices != indices.sort
        checker = multiple ? "isolated observedInts #{keys.length} {}" : "check observedInts #{keys.length} none none"
        "DbHistory.#{checker} [#{sequence.join(",\n   ")}]"
      end
      raise ArgumentError,"incomplete DB observation binding" unless seen.sort == rows.each_index.to_a && linked.uniq.sort == keys
      binding_proof = if workers
        <<~LEAN
          theorem observedDbWorkers :
              DbHistory.workersMatch [#{actors.join(', ')}] [#{links.join(', ')}] = true := by rfl
        LEAN
      end
      GenAudit.base("ObservedDbHistory") + <<~LEAN

        -- Trace and mapping SHA-256: #{GenDbDelta.digest(mapping,traces)}
        def observedInts := observations.map fun (v,_,_) =>
          match v with
          | .int x => some x
          | _ => none
        #{binding_proof}
        def histories : List Bool :=
          [#{(lists + checks).join(",\n   ")}]
        theorem observedDbTransitions :
            histories.all id = true := by rfl
      LEAN
    end
  end
end
