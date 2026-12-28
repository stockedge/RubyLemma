# frozen_string_literal: true
require "json"

module RailsFormal
  # Loaded only by the explicitly requested RSpec child process.
  module YarvMemoryHook
    ROOT = File.realpath(Dir.pwd).tr("\\","/") + "/"
    MUTATIONS = %i[store clear replace update merge! delete delete_at delete_if shift pop
      push append prepend concat insert unshift << fill keep_if rehash compare_by_identity
      default= default_proc= initialize initialize_copy].freeze
    @objects = {}.compare_by_identity
    @threads = {}.compare_by_identity
    @busy = {}
    @events = []
    @invocation = 0
    @examples = {}
    @lock = Mutex.new
    module_function

    def example_started(notification)
      @example = notification.example.id
    end

    def example_finished(notification)
      @lock.synchronize do
        @examples[notification.example.id] = notification.example.execution_result.status.to_s
        @example = nil
      end
    end

    def key_for(target,key)
      if Array === target
        return unless Integer === key
        key += target.length if key.negative?
        return if key.negative?
      elsif target.compare_by_identity?
        return
      end
      case key
      when Integer then ["integer",key]
      when Symbol then ["symbol",key.to_s]
      when String
        return unless key.instance_of?(String) && key.valid_encoding?
        return unless key.encoding == Encoding::UTF_8 || key.ascii_only?
        ["string",key.dup]
      end
    end

    def indexed(target,key,site,method)
      return yield unless @example
      path,offset,line,digest = site
      actor,id = @lock.synchronize do
        site[4] ||= (@invocation += 1)
        id = @objects[target] ||= @objects.size
        @invalid = true if @busy.key?(id)
        @busy[id] = Thread.current
        [@threads[Thread.current] ||= @threads.size,id]
      end
      begin
        index = key_for(target,key)
        value = yield
        done = true
        value
      ensure
        @lock.synchronize do
          @invalid = true unless @busy.delete(id).equal?(Thread.current) && done
          @events << {"object"=>id,"example"=>@example,"actor"=>actor,"method"=>method,
            "path"=>path,"line"=>line,"offset"=>offset,"key"=>index,"invocation"=>site[4],
            "file_sha256"=>digest,
            "container"=>target.class.name,"value"=>(value if Integer === value)}
        end
      end
    end

    def capture(tp)
      object = tp.self
      return unless @example && (Hash === object || Array === object)
      op = tp.callee_id
      access = op == :[] || op == :[]=
      return unless access || MUTATIONS.include?(op) || op.to_s.end_with?("!")
      path = File.expand_path(tp.path).tr("\\","/")
      return unless path.start_with?(ROOT)
      relative = path.delete_prefix(ROOT)
      return unless relative.start_with?("app/","lib/","spec/")
      @lock.synchronize do
        # Construction precedes the first observation. Reinitialization after
        # observing the receiver invalidates the history like any bulk write.
        next if %i[initialize initialize_copy].include?(op) && !@objects.key?(object)
        id = @objects[object] ||= @objects.size
        actor = @threads[Thread.current] ||= @threads.size
        if !access || !(tp.defined_class == Hash || tp.defined_class == Array)
          @events << {"object"=>id,"actor"=>actor,"example"=>@example,"unsupported"=>true} if tp.event == :c_call
        elsif tp.event == :c_call
          @invalid = true if @busy.key?(id)
          @busy[id] = [actor,op]
        else
          @invalid = true unless @busy.delete(id) == [actor,op]
          value = tp.return_value
          @events << {"object"=>id,"example"=>@example,"actor"=>actor,"method"=>op.to_s,
            "container"=>tp.defined_class.name,"path"=>relative,"line"=>tp.lineno,
            "value"=>(value if Integer === value)}
        end
      end
    end

    def install
      @trace = TracePoint.new(:c_call,:c_return) { |tp| capture(tp) }
      @trace.enable
    end

    def close(_notification)
      @trace.disable
      data = {"events"=>@events,"examples"=>@examples,"complete"=>!@invalid && @busy.empty?}
      data.merge!(YarvIndexHook.finish) if defined?(YarvIndexHook)
      File.binwrite(ENV.fetch("GEN_RUNTIME_OUT"),JSON.generate(data))
    end
  end
end

RSpec.configuration.reporter.register_listener(RailsFormal::YarvMemoryHook,:example_started,:example_finished,:close)
RailsFormal::YarvMemoryHook.install
