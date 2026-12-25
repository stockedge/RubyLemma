# frozen_string_literal: true

# Runs the three real Lean obligation files and fails if any file fails.
require "open3"

lean = ENV["LEAN_BIN"] || "lean"
files = ARGV.empty? ? Dir[File.join(__dir__, "inductive", "*.lean")].sort : ARGV
statuses = files.map do |file|
  stdout, stderr, status = Open3.capture3(lean, file)
  puts stdout unless stdout.empty?
  warn stderr unless stderr.empty?
  status.exitstatus
end
exit(statuses.max || 1)
