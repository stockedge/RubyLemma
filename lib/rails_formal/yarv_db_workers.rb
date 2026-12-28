# frozen_string_literal: true

module RailsFormal
  # Installed only in the opt-in RSpec observation subprocess.
  class YarvDbWorkers
    KEY = :__yarv_db_example

    def initialize(errors)
      @errors = errors
      @lock = Mutex.new
      @running = {}
      @threads = {}
      @inflight = {}.compare_by_identity
      @clock = 0
      @fibers = {}.compare_by_identity
      @crossing = {}
    end

    def install
      tracker = self
      wrapper = Module.new
      %i[new start fork].each do |method|
        wrapper.define_method(method) do |*args,**kwargs,&block|
          id = tracker.current
          next super(*args,**kwargs,&block) unless id && block
          child = super(*args,**kwargs) do |*values|
            Thread.current.thread_variable_set(KEY,id)
            block.call(*values)
          end
          tracker.register(id,child)
          child
        end
      end
      Thread.singleton_class.prepend(wrapper)
    end

    def begin_example(id)
      @lock.synchronize do
        @running[id] = true
        @threads[id] = {Thread.current=>0}.compare_by_identity
      end
    end

    def end_example(id)
      @lock.synchronize do
        @running.delete(id)
        threads = @threads.delete(id)
        if threads&.any? { |thread,n| n != 0 && thread.alive? } || @inflight.values.any? { |owner,_| owner == id }
          @errors << "unfinished worker or SQL for #{id}"
        end
      end
    end

    def current
      Thread.current.thread_variable_get(KEY) || RSpec.current_example&.id
    end

    def register(id,thread = Thread.current)
      @lock.synchronize do
        threads = @threads[id]
        return unless threads
        threads[thread] ||= threads.size
      end
    end

    # An interval spans SQL execution and its snapshot. Never serialize the
    # application's calls to manufacture an order for overlapping intervals.
    def enter(token,raw:nil,read:false,adapter:nil)
      id = current
      @lock.synchronize do
        unless id && @running[id]
          @errors << "unattributed or late SQL" if id || !@running.empty?
          return
        end
        # ActiveRecord can materialize BEGIN inside another SQL notification.
        # A nested call on the same fiber completes before its caller resumes.
        fiber = @fibers[Fiber.current] ||= @fibers.size
        span = {"start"=>(@clock += 1),"fiber"=>fiber,"read"=>read,"raw"=>raw,"adapter"=>adapter}
        @inflight.each_value do |owner,other|
          next if other["fiber"] == fiber
          if owner != id || (!raw && !adapter) || (raw && raw.equal?(other["raw"])) ||
             (adapter && adapter.equal?(other["adapter"]))
            @errors << "overlapping SQL for #{id}"
            next
          end
          list = (@crossing[id] ||= {}.compare_by_identity)
          list[other] = list[span] = true
        end
        @inflight[token] = [id,span]
        id
      end
    end

    def leave(token)
      @lock.synchronize do
        _,span = @inflight.delete(token)
        if span
          if (adapter = span.delete("adapter"))
            raw = adapter.instance_variable_get(:@raw_connection)
            @errors << "SQL connection changed" if span["raw"] && !raw.equal?(span["raw"])
            span["raw"] ||= raw
          end
          span["stop"] = (@clock += 1)
        end
      end
    end

    def append(trace,entry)
      @lock.synchronize { trace << entry.merge("tick"=>(@clock += 1)) }
    end

    def intervals(sessions)
      @lock.synchronize do
        @crossing.to_h do |id,index|
          spans = index.keys.map do |span|
            connection = sessions.dig(id,span["raw"])
            @errors << "unbound overlap for #{id}" unless connection && span["stop"]
            span.except("raw").merge("connection"=>connection)
          end
          [id,spans.sort_by { |s| s["start"] }]
        end
      end
    end
  end
end
