# frozen_string_literal: true

require "json"
require "prism"

source_path, observations_path, output_path, method_only_path = ARGV
abort "usage: run_rubycore_probe.rb OSEM_EVENT_RB OBSERVATIONS_JSON OUTPUT_RB" unless output_path

source = File.read(source_path)
parse = Prism.parse(source)
abort "OSEM Event source has Prism parse errors" unless parse.success?

visitor = Class.new(Prism::Visitor) do
  attr_reader :method_node

  def visit_def_node(node)
    @method_node = node if node.name == :registration_possible?
    super
  end
end.new
parse.value.accept(visitor)
method_node = visitor.method_node
abort "Event#registration_possible? was not found" unless method_node&.body

body = method_node.body.location.slice
unless body.scan(/\bregistrations\.count\b/).length == 1
  abort "expected exactly one registrations.count dependency; refusing an incomplete projection"
end
body = body.sub(/\bregistrations\.count\b/, "registration_count")

observations = JSON.parse(File.read(observations_path))
abort "expected exactly 192 observations" unless observations.is_a?(Array) && observations.length == 192

def ruby_literal(value)
  case value
  when NilClass then "nil"
  when TrueClass then "true"
  when FalseClass then "false"
  when String then value.dump
  when Integer then value.to_s
  else abort "unsupported observation literal: #{value.class}"
  end
end

method_program = <<~RUBY
  def registration_possible?(require_registration, state, max_attendees, registration_count)
  #{body.lines.map { |line| "  #{line}" }.join.rstrip}
  end

RUBY
program = method_program.dup

observations.each do |row|
  expected_keys = %w[actual count limit required state]
  abort "unexpected observation fields" unless row.keys.sort == expected_keys
  abort "actual must be boolean" unless [true, false].include?(row.fetch("actual"))
  program << "puts registration_possible?(#{ruby_literal(row.fetch('required'))}, " \
            "#{ruby_literal(row.fetch('state'))}, #{ruby_literal(row.fetch('limit'))}, " \
            "#{ruby_literal(row.fetch('count'))})\n"
end

File.write(output_path, program)
File.write(method_only_path, method_program) if method_only_path
puts "Extracted OSEM method body into RubyCore probe (#{observations.length} calls): #{output_path}"
