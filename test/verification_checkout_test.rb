# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"
require "tmpdir"

class VerificationCheckoutTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_local_evidence_ignores_an_inherited_repository
    Dir.mktmpdir do |other|
      git = lambda do |dir, *args|
        text, err, status = Open3.capture3("git", "-C", dir, *args)
        assert status.success?, err
        text.strip
      end
      git.call(other, "init", "-q")
      git.call(other, "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
               "commit", "--no-gpg-sign", "--allow-empty", "-qm", "unrelated")
      head = git.call(ROOT, "rev-parse", "HEAD")
      refute_equal head, git.call(other, "rev-parse", "HEAD")
      env = { "GIT_DIR" => File.join(other, ".git"), "GIT_WORK_TREE" => other,
              "GIT_INDEX_FILE" => File.join(other, ".git/index") }
      script = <<~'RUBY'
        require_relative "lib/rails_formal/request_portfolio"
        require_relative "tools/ml50_payment_boundary_evidence"
        portfolio = RailsFormal::VerificationPortfolio
        runner = portfolio.const_get(:RequestRunner).new
        puts JSON.generate([runner.snapshot.first, portfolio.repository_commit(Dir.pwd),
                            PaymentBoundaryEvidence.git("rev-parse", "HEAD")])
      RUBY
      out, err, status = Open3.capture3(env, RbConfig.ruby, "-e", script, chdir: ROOT)
      assert status.success?, err
      assert_equal [head] * 3, JSON.parse(out)

      # Even failed attempts must be attributed to the checkout that ran.
      env["ML50_DOGFOOD_PYTHON"] = File.join(other, "missing-python")
      packet, err, status = Open3.capture3(env, RbConfig.ruby, "tools/ml50_payment_packets.rb",
                                         "W95.2.rust", other, chdir: ROOT)
      assert_equal 1, status.exitstatus, err
      assert_equal [head, "failed"], JSON.parse(packet).fetch_values("head", "result")
    end
  end
end
