require "minitest/autorun"
require "tmpdir"
require_relative "../tools/verify_rspec_expectation_evidence"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

class Gen01BytesTest < Minitest::Test
  def test_newline_only_change_invalidates_runtime_evidence
    Dir.mktmpdir do |dir|
      path = File.join(dir, "line_spec.rb")
      spec = "class RateExample; def self.rate(n); n; end; end\n" \
             "RSpec.describe RateExample do\n  it { expect(RateExample.rate(3)).to eq(3) }\nend\n"
      File.binwrite(path, spec.gsub("\n", "\r\n"))
      result = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: path, target_class: "RateExample", target_method: "rate")
      assert_equal Digest::SHA256.file(path).hexdigest, result["source_digest"]
      evidence = File.join(dir, "evidence.json")
      File.binwrite(evidence, JSON.generate(result))
      verify = -> { RSpecEvidenceVerifier.new(evidence_path: evidence, repo_root: File.expand_path("..", __dir__)).verify }
      assert_empty verify.call.fetch("errors")
      File.binwrite(path, spec)
      assert_includes verify.call.fetch("errors"), "source_digest_mismatch"
    end
  end
end
