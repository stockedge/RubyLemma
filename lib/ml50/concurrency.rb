# frozen_string_literal: true

require "timeout"

module ML50
  # Only one worker receives a command at a time. Queue handshakes implement
  # the test scheduler, not happens-before edges of the modeled program.
  class ConcurrentReplay
    PROFILES = {
      "plain" => { order: "program only", atomic: "none", locks: [] },
      "splitSC" => { order: "seq_cst", atomic: "load and store separately", locks: [] },
      "fetchAddSC" => { order: "seq_cst", atomic: "read-modify-write", locks: [] },
      "ordered" => { order: "acquire/release", atomic: "mutex", locks: [[0, 1], [0, 1]] },
      "inverted" => { order: "acquire/release", atomic: "mutex", locks: [[0, 1], [1, 0]] }
    }.freeze
    IDS = [0, 1].freeze

    def initialize(mode)
      @mode = mode
      profile = PROFILES.fetch(mode)
      @todo = IDS.map do |t|
        if mode == "fetchAddSC"
          [:increment]
        elsif profile[:locks].empty?
          %i[load store]
        else
          a, b = profile[:locks].fetch(t)
          [[:lock, a], [:lock, b], :load, :store, [:unlock, b], [:unlock, a]]
        end
      end
      @counter = 0
      @locals = [0, 0]
      @history = []
      @mutexes = [Mutex.new, Mutex.new]
      @owners = [nil, nil]
    end

    def execute(t, probe)
      op, k = @todo[t].first
      return false unless op
      if op == :lock
        return false unless @mutexes[k].try_lock
        if probe
          @mutexes[k].unlock
        else
          @owners[k] = t
        end
      elsif !probe
        case op
        when :unlock
          @mutexes[k].unlock
          @owners[k] = nil
        when :load
          @locals[t] = @counter
        when :store
          @counter = @locals[t] + 1
        when :increment
          @counter += 1
        else raise "unknown operation"
        end
      end
      unless probe
        @history << [t, op]
        @todo[t].shift
      end
      true
    end

    def race?
      @mode == "plain" && @history.combination(2).any? do |(i, a), (j, b)|
        i != j && [a, b].include?(:store)
      end
    end

    def replay(schedule)
      queues = IDS.map { Queue.new }
      replies = Queue.new
      workers = IDS.map do |t|
        Thread.new do
          while (cmd = queues[t].pop)
            replies << execute(t, cmd == :probe)
          end
        rescue StandardError => e
          replies << e
        ensure
          @mutexes.each { |m| m.unlock if m.owned? }
        end
      end
      ask = lambda do |t, cmd|
        queues.fetch(t) << cmd
        reply = replies.pop
        raise reply if reply.is_a?(Exception)
        reply
      end
      Timeout.timeout(5) do
        (0..schedule.length).map do |i|
          enabled = IDS.select { |t| ask.call(t, :probe) }
          blocked = enabled.empty? && @todo.any? { |ops| !ops.empty? }
          state = [*@todo.map(&:size), @counter, *@locals, *@owners, race?, blocked]
          yield schedule.take(i), enabled if block_given?
          if i == schedule.size
            raise "truncated schedule" unless enabled.empty?
          else
            t = schedule[i]
            raise "disabled transition" unless enabled.include?(t) && ask.call(t, :step)
          end
          state
        end
      end
    ensure
      queues.each(&:close)
      workers&.each { |thread| thread.join(1) || thread.kill.join }
    end

    def self.verify(records)
      expected = {}
      visited = {}
      results = {}
      records.each do |name, path, snapshots|
        mode = name.delete_prefix("ML50.Concurrency.Mode.")
        raise "bad profile" unless name == "ML50.Concurrency.Mode.#{mode}" && PROFILES.key?(mode)
        raise "bad path" unless path.is_a?(Array) && path.size.between?(1, 12) && path.all? { |t| IDS.include?(t) }
        key = [mode, path]
        raise "duplicate schedule" if results.key?(key)
        actual = new(mode).replay(path) do |prefix, enabled|
          enabled.each { |t| expected[[mode, prefix + [t]]] = true }
          visited[[mode, prefix]] = true unless prefix.empty?
        end
        raise "snapshot mismatch #{key}" unless actual.eql?(snapshots)
        last = actual.last
        results[key] = { profile: mode, schedule: path, states: actual,
                         safety: { race: last[-2], lost_update: !last.last && last[2] != 2 },
                         progress: last.last ? "deadlock" : "finished" }
      end
      raise "missing profile" unless results.keys.map(&:first).uniq.sort == PROFILES.keys.sort
      raise "unexplored transition" unless expected == visited
      results.values
    end
  end
end
