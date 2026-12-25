# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"

class RefinementContractPositiveTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_reviewed_refinement_contract_validates_and_binds_current_stateful_sequence_digest
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, File.join(ROOT, "tools", "check_refinement_contract.rb"),
      chdir: ROOT
    )
    stdout = stdout.dup.force_encoding(Encoding::UTF_8)
    stderr = stderr.dup.force_encoding(Encoding::UTF_8)
    assert status.success?, "refinement contract check failed: #{stdout}\n#{stderr}"

    doc = JSON.parse(stdout.lines.last.to_s)
    assert_equal "contract_valid", doc["status"]
    assert_equal "pinned", doc["binding_status"]

    source_path = File.join(ROOT, "rails_example", "test", "run_stateful_sequence.rb")
    normalized = File.binread(source_path).gsub("\r\n", "\n")
    expected_digest = Digest::SHA256.hexdigest(normalized)
    assert_equal expected_digest, doc.dig("bound_source_sha256", "rails_example/test/run_stateful_sequence.rb")
  end
end
