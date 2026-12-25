# frozen_string_literal: true

# Runs the generated property test against a neutral target and contract.
# Usage: ruby test/fixtures/rf38_w3/run_pbt.rb TARGET CONTRACT
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../../../lib/rails_formal/verification_portfolio"

root = File.expand_path("../../..", __dir__)
target = File.expand_path(ARGV[0] || "test/fixtures/evaluation/neutral/approval.rb", root)
contract_path = File.expand_path(
  ARGV[1] || "test/fixtures/rf38_w3/neutral_approval_contract.json", root
)
contract = JSON.parse(File.read(contract_path, encoding: "utf-8"))
source = RailsFormal::VerificationPortfolio.generate_property_test(contract)
require_name = contract.dig("target", "require").to_s
basename = File.basename(require_name)
basename = "#{basename}.rb" unless basename.end_with?(".rb")

Dir.mktmpdir("rf38-w3-pbt") do |directory|
  FileUtils.cp(target, File.join(directory, basename))
  generated = File.join(directory, "generated_test.rb")
  File.write(generated, source)
  stdout, stderr, status = Open3.capture3(RbConfig.ruby, generated, chdir: directory)
  puts stdout
  warn stderr unless stderr.empty?
  exit status.exitstatus
end
