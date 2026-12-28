# frozen_string_literal: true
require "json"
require "rspec/expectations"

module RailsFormal
  # Loaded only in a trusted RSpec child. Do not call the matcher or target again.
  module YarvObservationHook
    @examples = {}
    @events = []
    @lock = Mutex.new
    if ENV["YARV_DB_TARGETS"]
      require_relative "yarv_db_trace"
      @db = YarvDbTrace.new(JSON.parse(ENV.fetch("YARV_DB_TARGETS")))
      observer = @db
      RSpec.configure { |config| config.before(:suite) { observer.install } }
    end
    module_function

    def record(location,verb,target,matcher)
      id = @db ? @db.workers.current : RSpec.current_example&.id
      path = location.absolute_path || location.path
      event = {"example"=>id,"path"=>path,"line"=>location.lineno,"verb"=>verb.to_s}
      if RSpec::Matchers::BuiltIn::Eq === matcher
        expected = matcher.instance_variable_get(:@expected)
        if [target,expected].all? { |x| Integer === x || true.equal?(x) || false.equal?(x) }
          event.merge!("matcher"=>"eq","actual"=>target,"expected"=>expected)
        end
      end
      @lock.synchronize do
        event["worker"] = @db.workers.register(id) if @db && id
        @db&.observe(id,@events.size)
        @events << event
      end
    end

    module Probe
      %i[to not_to to_not].each do |verb|
        define_method(verb) do |*args,&block|
          RailsFormal::YarvObservationHook.record(caller_locations(1,1).first,verb,@target,args.first)
          super(*args,&block)
        end
      end
    end

    def example_started(notification)
      @db&.workers&.begin_example(notification.example.id)
    end

    def example_finished(notification)
      example = notification.example
      @db&.workers&.end_example(example.id)
      @lock.synchronize { @examples[example.id] = example.execution_result.status.to_s }
    end

    def close(_notification)
      data = {"examples"=>@examples,"events"=>@events}
      data.merge!("traces"=>@db.traces,"intervals"=>@db.intervals,"db_errors"=>@db.errors) if @db
      File.binwrite(ENV.fetch("GEN_RUNTIME_OUT"),JSON.generate(data))
    end
  end
end

RSpec::Expectations::ValueExpectationTarget.prepend(RailsFormal::YarvObservationHook::Probe)
RSpec.configuration.reporter.register_listener(RailsFormal::YarvObservationHook,:example_started,:example_finished,:close)
