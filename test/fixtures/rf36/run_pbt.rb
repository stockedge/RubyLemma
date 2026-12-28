# frozen_string_literal: true

# Runs a generated property test against the RF36 neutral policy fixture.
# Usage: ruby run_pbt.rb [TRUSTED_LOCAL_TARGET_RB]
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../../../lib/rails_formal/verification_portfolio"

root = File.expand_path("../../..", __dir__)
target = File.expand_path(ARGV[0] || File.join(__dir__, "neutral_policy.rb"), root)
contract_path = File.join(__dir__, "pbt_contract.json")
contract = JSON.parse(File.read(contract_path, encoding: "utf-8"))
source = RailsFormal::VerificationPortfolio.generate_property_test(contract)

Dir.mktmpdir("rf36-pbt") do |directory|
  FileUtils.cp(target, File.join(directory, "neutral_policy.rb"))
  generated = File.join(directory, "generated_test.rb")
  File.write(generated, source)
  options = []
  env = {}
  if ARGV[1] == "trace"
    options = ["-r", File.join(__dir__, "trace_calls.rb")]
    env["RF36_CALLS_PATH"] = File.join(__dir__, "pbt-calls.json")
  end
  stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, *options, generated, chdir: directory)
  puts stdout
  warn stderr unless stderr.empty?
  abort "property process ended by signal" unless status.exited?
  exit status.exitstatus
end
