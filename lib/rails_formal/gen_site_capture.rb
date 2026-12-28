# frozen_string_literal: true
require "rspec/core"
require "rspec/expectations"
require "json"

output = ARGV.fetch(1) + ".arguments"
calls = []
trace = TracePoint.new(:call) do |tp|
  next unless [:to,:not_to,:to_not].include?(tp.callee_id)
  target = RSpec::Expectations::ValueExpectationTarget
  next unless target === tp.self && tp.defined_class == target.instance_method(tp.callee_id).owner
  example = RSpec.current_example
  next unless example
  code = RubyVM::InstructionSequence.of(example.instance_variable_get(:@example_block))
  site = caller_locations(2,1).first
  matcher = tp.binding.local_variable_get(:matcher)
  actual = tp.self.instance_variable_get(:@target)
  args = matcher.instance_variable_get(:@expected_as_array)
  name = matcher.instance_variable_get(:@name)
  unless RSpec::Matchers::DSL::Matcher === matcher && Symbol === name &&
         Integer === actual && Array === args && args.all?(Integer) &&
         code&.absolute_path && site&.absolute_path && File.realpath(code.absolute_path) == File.realpath(site.absolute_path)
    calls << nil
    next
  end
  calls << [File.realpath(code.absolute_path),code.to_a[4][:code_location],
            site.lineno,name.to_s,tp.method_id == :to,[actual,*args]]
end
RSpec.configure do |config|
  config.before(:suite) { trace.enable }
  config.after(:suite) do
    trace.disable
    File.binwrite(output,JSON.generate(calls))
  end
end
