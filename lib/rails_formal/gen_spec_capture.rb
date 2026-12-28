# frozen_string_literal: true
require "rspec/expectations"
require "json"
require "digest"

target = File.realpath(ENV.fetch("GEN_SPEC_PATH"))
output = ENV.fetch("GEN_SPEC_EVENTS")
digest = Digest::SHA256.file(target).hexdigest
events = []
trace = TracePoint.new(:call) do |tp|
  next unless tp.method_id == :expect && tp.defined_class == RSpec::Matchers
  example = RSpec.current_example
  next unless example
  block = example.instance_variable_get(:@example_block)
  code = RubyVM::InstructionSequence.of(block)
  caller_site = caller_locations(2,1).first
  value = tp.binding.local_variable_get(:value)
  unless code && caller_site&.absolute_path && File.realpath(caller_site.absolute_path) == target &&
         code.absolute_path && File.realpath(code.absolute_path) == target && Integer === value
    events << nil
    next
  end
  frame = code.to_a
  events << [frame[4][:code_location],caller_site.lineno,value,
             Digest::SHA256.hexdigest(Marshal.dump(frame.values_at(10,12,13)))]
end
RSpec.configure do |config|
  config.before(:suite) { trace.enable }
  config.after(:suite) do
    trace.disable
    File.binwrite(output,JSON.generate([target,digest,events]))
  end
end
