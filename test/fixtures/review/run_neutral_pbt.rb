# frozen_string_literal: true

# Runs the real generated property test against a neutral target. The optional
# arguments make the same runner usable for a mutated copy:
#   ruby run_neutral_pbt.rb [target.rb] [contract.json]
require "json"
require "fileutils"
require "open3"
require "rbconfig"
require "tmpdir"

root = File.expand_path("../../..", __dir__)
require_relative "../../../lib/rails_formal/verification_portfolio"

target = File.expand_path(ARGV[0] || File.join(__dir__, "neutral_leave.rb"), root)
contract_path = File.expand_path(ARGV[1] || File.join(__dir__, "neutral_leave_pbt_contract.json"), root)
contract = JSON.parse(File.read(contract_path, encoding: "utf-8"))
source = RailsFormal::VerificationPortfolio.generate_property_test(contract)

Dir.mktmpdir("neutral-pbt") do |directory|
  FileUtils.cp(target, File.join(directory, "neutral_leave.rb"))
  generated = File.join(directory, "generated_test.rb")
  File.write(generated, source)
  stdout, stderr, status = Open3.capture3(RbConfig.ruby, generated, chdir: directory)
  puts stdout
  warn stderr unless stderr.empty?
  exit status.exitstatus
end
