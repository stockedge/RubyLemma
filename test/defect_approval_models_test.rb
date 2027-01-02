# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/defect_approval_models"

class DefectApprovalModelsTest < Minitest::Test
  def test_independent_mutations_fail_closed
    original = File.expand_path("..", __dir__)
    Dir.mktmpdir do |root|
      dir = File.join(root, "test/fixtures/defect_regression")
      tools = File.join(root, "tools")
      FileUtils.mkdir_p([dir, tools])
      FileUtils.cp(File.join(original, "tools/defect_approval_models.rb"), tools)
      File.binwrite(File.join(tools, "rails_formal.rb"), "require " + File.join(original, "tools/rails_formal.rb").inspect)
      changes = [
        ["approval.qnt", "days > balance", "days >= balance", "quint disagreement"],
        ["Approval.lean", "0 < days", "0 \u2264 days", "unsolved goals"],
        ["neutral_buggy_fixed_app.rb", "account.balance < request.days", "account.balance <= request.days",
         "unexpected authorization_omission results"]
      ]
      changes.each do |name, before, after, reason|
        %w[Approval.lean approval.qnt neutral_buggy_fixed_app.rb].each do |file|
          FileUtils.cp(File.join(DefectApprovalModels::ROOT, file), dir)
        end
        path = File.join(dir, name)
        source = File.read(path, encoding: "UTF-8")
        assert source.sub!(before, after)
        File.binwrite(path, source)
        _, err, status = Open3.capture3(RbConfig.ruby, File.join(tools, "defect_approval_models.rb"))
        assert_equal 1, status.exitstatus
        assert_includes err, reason
      end
    end
  end

  def test_both_mutations_and_fixed_controls
    report = DefectApprovalModels.run
    assert_equal 60, report.fetch(:inputs).uniq.size
    assert_equal report[:expected], report.fetch(:lean)
    assert_equal report[:expected], report.fetch(:quint)
    assert_equal 2, report.fetch(:scenarios).size
    report[:scenarios].each do |name, row|
      assert_equal report[:expected], row.fetch(:fixed)
      assert_equal(name == "authorization_omission" ? 30 : 12, row.fetch(:differences).size)
      assert_equal 60, row.fetch(:buggy).size
    end
  end
end
