#!/usr/bin/env ruby
# frozen_string_literal: true

# Test fixture, not a production adapter.  It implements the adapter CLI
# contract and deliberately misbehaves in one named way so the host's fail-closed
# classification can be exercised end to end.  Modes that mutate a response run
# the real Ruby adapter first, so every field except the mutation stays valid.
#
# usage: fake_adapter.rb MODE --protocol-version 1 --request REQ --response RES

require "json"
require "rbconfig"

mode = ARGV.shift
abort "missing mode" if mode.nil? || mode.empty?

options = {}
while ARGV.any?
  flag = ARGV.shift
  case flag
  when "--protocol-version" then options[:protocol] = ARGV.shift
  when "--request" then options[:request] = ARGV.shift
  when "--response" then options[:response] = ARGV.shift
  else
    warn "fake adapter: unknown flag #{flag.inspect}"
    exit 2
  end
end
abort "missing paths" unless options[:request] && options[:response]

case mode
when "timeout"
  sleep 30
  exit 0
when "crash"
  warn "fake adapter crash"
  exit 7
when "partial"
  File.binwrite(options[:response], "{\"schema_version\":\"ml50.ir/1\",\"protocol_version\":1")
  exit 0
end

request = JSON.parse(File.binread(options[:request]))
real_adapter = File.expand_path("../../../adapters/ml50/ruby/adapter.rb", __dir__)
success = system(RbConfig.ruby, "-W0", real_adapter,
                 "--protocol-version", options[:protocol].to_s,
                 "--request", options[:request],
                 "--response", options[:response])
exit 70 unless success

response = JSON.parse(File.binread(options[:response]))
program = response["program"]
node = Array(program && program["nodes"]).find { |candidate| candidate["kind"] != "program" }

case mode
when "wrong_language"
  response["language"] = "python"
  response["program"]["language"] = "python" if response["program"]
when "unknown_version"
  response["schema_version"] = "ml50.ir/999"
when "unknown_lir"
  response.fetch("program").fetch("lowered")["schema_version"] = "ml50.lir/2"
when "float_protocol"
  response["protocol_version"] = 1.0
when "unknown_node"
  node["kind"] = "mystery_node" if node
when "missing_span"
  node.delete("span") if node
when "missing_type"
  node.delete("type") if node
when "missing_symbol"
  node.delete("symbol") if node
when "missing_hash"
  node.delete("content_hash") if node
else
  warn "fake adapter: unknown mode #{mode.inspect}"
  exit 2
end

File.binwrite(options[:response], JSON.generate(response))
exit 0
