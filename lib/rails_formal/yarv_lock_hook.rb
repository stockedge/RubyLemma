# frozen_string_literal: true
require "json"

module RailsFormal
  # Runs only inside a disposable RSpec process. No lock acquisition is replaced.
  module YarvLockHook
    ROOT = File.realpath(Dir.pwd).tr("\\","/") + "/"
    OUT = ENV.fetch("GEN_RUNTIME_OUT")
    @guard = Mutex.new
    @locks = {}.compare_by_identity
    @threads = {}.compare_by_identity
    @waiting = {}
    @completed = 0
    @examples = {}
    module_function

    def example_started(notification)
      @guard.synchronize do
        @waiting.clear
        @example = notification.example.id
      end
    end

    def example_finished(notification)
      @guard.synchronize do
        @examples[notification.example.id] = notification.example.execution_result.status.to_s
        @example = nil
      end
    end

    def track(point)
      mutex = point.self
      return unless Mutex === mutex && !mutex.equal?(@guard) && @example
      method = point.method_id
      return unless %i[lock synchronize try_lock].include?(method)
      path = File.expand_path(point.path).tr("\\","/")
      return unless path.start_with?(ROOT)
      @guard.synchronize do
        id = @threads[Thread.current] ||= @threads.size
        key = @locks[mutex] ||= @locks.size
        next if method == :try_lock
        if point.event == :c_call
          held = @locks.filter_map { |lock,n| n if lock.owned? }
          (@waiting[Thread.current] ||= []) << {"thread"=>id,"requested"=>key,"held"=>held,
            "example"=>@example,"method"=>method.to_s,"path"=>path.delete_prefix(ROOT),"line"=>point.lineno}
        else
          stack = @waiting[Thread.current]
          request = stack&.pop
          @waiting.delete(Thread.current) if stack&.empty?
          @completed += 1 if request && request["requested"] == key && !request["held"].include?(key)
        end
      end
    end

    module Completion
      def join(*args)
        return super unless args.empty? || (args.size == 1 && nil.equal?(args.first))
        YarvLockHook.completion(self, "join", caller_locations(1,1).first) { super }
      end

      def value
        YarvLockHook.completion(self, "value", caller_locations(1,1).first) { super }
      end
    end

    def completion(target, method, site)
      return yield unless @example && site&.path
      path = File.expand_path(site.path).tr("\\","/")
      return yield unless path.start_with?(ROOT)
      thread = Thread.current
      row = nil
      @guard.synchronize do
        row = {"thread"=>(@threads[thread] ||= @threads.size),
          "target"=>(@threads[target] ||= @threads.size),
          "held"=>@locks.filter_map { |lock,n| n if lock.owned? },
          "example"=>@example,"method"=>method,"path"=>path.delete_prefix(ROOT),"line"=>site.lineno}
        (@waiting[thread] ||= []) << row
      end
      yield
    ensure
      if row
        @guard.synchronize do
          stack = @waiting[thread]
          stack.pop if stack&.last.equal?(row)
          @waiting.delete(thread) if stack&.empty?
        end
      end
    end

    def blocked
      @waiting.filter_map do |thread,stack|
        row = stack.last
        next unless thread.status == "sleep" && row["example"] == @example
        frame = thread.backtrace_locations(0,1)&.first
        if row.key?("target")
          next unless frame && frame.base_label == row["method"] && frame.path == __FILE__
          next row
        end
        next unless frame && frame.base_label == row["method"] && frame.lineno == row["line"]
        next unless File.expand_path(frame.path).tr("\\","/") == ROOT + row["path"]
        row
      end
    end

    def cycle(rows)
      actors = rows.to_h { |r| [r["thread"],r] }
      owners = {}
      rows.each do |r|
        r["held"].each do |key|
          return if owners.key?(key)
          owners[key] = r
        end
      end
      rows.each do |start|
        node, path, seen = start, [], {}
        while node
          id = node["thread"]
          if seen.key?(id)
            loop_rows = path.drop(seen[id])
            return loop_rows if loop_rows.size > 1
            break
          end
          seen[id] = path.size
          path << node
          node = node.key?("target") ? actors[node["target"]] : owners[node["requested"]]
        end
      end
      nil
    end

    def install
      Thread.prepend(Completion)
      @trace = TracePoint.new(:c_call,:c_return) { |point| track(point) }
      @trace.enable
      @watcher = Thread.new do
        previous = nil
        loop do
          sleep 0.025
          @guard.synchronize do
            found = @waiting.size >= 2 ? cycle(blocked) : nil
            if found && previous && found.size == previous.size &&
                found.zip(previous).all? { |a,b| a.equal?(b) }
              File.binwrite(OUT,JSON.generate("cycle"=>found,"completed"=>@completed))
              Process.exit!(86)
            end
            previous = found
          end
        end
      end
    end

    def close(_notification)
      @trace.disable
      @watcher.kill.join
      File.binwrite(OUT,JSON.generate("examples"=>@examples,"completed"=>@completed))
    end
  end
end

RSpec.configuration.reporter.register_listener(RailsFormal::YarvLockHook,:example_started,:example_finished,:close)
RailsFormal::YarvLockHook.install
