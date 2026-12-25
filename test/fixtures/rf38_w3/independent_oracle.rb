# frozen_string_literal: true

# Independent observation probe for the RF38.W3 neutral approval fixture.
# It executes the cases from the digest-bound expectation file against the
# target in a separate process and prints raw observations. It does not decide
# pass/fail; the verifier compares observations with the approved expectation.
# Usage: ruby independent_oracle.rb TARGET EXPECTATION_JSON
require "digest"
require "json"

target_path = File.expand_path(ARGV.fetch(0))
expectation_path = File.expand_path(ARGV.fetch(1))
target_path += ".rb" unless File.file?(target_path)
target_require = File.basename(target_path, ".rb")
require File.expand_path(target_require, File.dirname(target_path))

expectation = JSON.parse(File.read(expectation_path, encoding: "utf-8"))
cases = expectation.fetch("expectation").fetch("cases")
module_name = expectation.fetch("expectation").fetch("target_module")
method_name = expectation.fetch("expectation").fetch("target_method")

observations = cases.map do |row|
  args = row.fetch("args").transform_keys(&:to_sym)
  actual = begin
    Object.const_get(module_name).public_send(method_name.to_sym, **args)
  rescue StandardError => error
    { "error" => "#{error.class}: #{error.message}" }
  end
  { "id" => row.fetch("id"), "actual" => actual }
end

puts JSON.generate(
  "status" => "ok",
  "target_sha256" => Digest::SHA256.file(target_path).hexdigest,
  "observations" => observations
)
