# frozen_string_literal: true

# Preloaded only in the generated RF36 child. Observe the original argument
# hash, which call_target copies before invoking the supplied implementation.
require "json"

destination = ENV.delete("RF36_CALLS_PATH")
program = File.expand_path($PROGRAM_NAME)
rows = []
shrinking = false
observer = TracePoint.new(:call, :return) do |event|
  next unless event.path == program

  case event.method_id
  when :shrink_failure
    shrinking = event.event == :call
  when :call_target
    next if shrinking || event.event != :return

    rows << { call: event.binding.local_variable_get(:args), result: event.return_value }
  end
end
at_exit do
  observer.disable
  File.open(destination, "wbx") { |file| file.write(JSON.generate(rows)) }
end
observer.enable
