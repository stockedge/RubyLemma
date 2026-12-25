require "minitest/autorun"
require_relative "../tools/ml50_target_identity"

class TargetIdentityTest < Minitest::Test
  def test_profile
    assert_equal({"unchanged"=>8,"moved"=>35,"added"=>7,"dropped"=>7},
                 TargetIdentity160.check(*TargetIdentity160.inputs))
  end

  def test_no_rank_based_inheritance
    args = TargetIdentity160.inputs
    previous = args.first.fetch("languages").to_h { |row| [row.fetch("tiobe_rank"),row] }
    changes = args.last.fetch("languages").select { |r| %w[added moved].include?(r.fetch("change")) }
    assert_equal 42, changes.size
    changes.each do |r|
      donor = previous.fetch(r.fetch("observed_rank"))
      original = r.dup
      r["previous_id"] = donor.fetch("ml50_id")
      r["previous_issue"] = donor.fetch("issue")
      assert_raises(RuntimeError) { TargetIdentity160.check(*args) }
      r.replace(original)
    end
  end

  def test_reject_application
    [3,4].each do |i|
      args = TargetIdentity160.inputs
      args[i]["applied"] = true
      assert_raises(RuntimeError) { TargetIdentity160.check(*args) }
    end
  end

  def test_reject_swapped_dashboard_ids
    args = TargetIdentity160.inputs
    x,y = args[2].fetch("languages")
    x["id"],y["id"] = y["id"],x["id"]
    assert_raises(RuntimeError) { TargetIdentity160.check(*args) }
  end
end
