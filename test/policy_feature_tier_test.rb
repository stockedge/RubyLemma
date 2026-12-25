# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/policy_feature_tier"

class PolicyFeatureTierTest < Minitest::Test
  Tier = RailsFormal::PolicyFeatureTier
  SQL = "sql_role_rows_0a1b2c"

  def test_variables_without_sql_origin_are_domain_state
    assert_equal :domain_state, Tier.tier_of("tenant_user_user_employment_status")
    assert_equal :domain_state, Tier.tier_of("record_user_id")
  end

  def test_sql_result_columns_bind_values_and_row_counts_are_separate_tiers
    assert_equal :sql_result, Tier.tier_of("#{SQL}_role")
    assert_equal :sql_parameter, Tier.tier_of("#{SQL}_bind0")
    assert_equal :sql_parameter, Tier.tier_of("#{SQL}_row_count")
  end

  def test_nil_flags_and_existence_columns_of_sql_results_are_execution_traces
    assert_equal :execution_trace, Tier.tier_of("#{SQL}_granted_by_user_id_is_nil")
    assert_equal :execution_trace, Tier.tier_of("sql_datasource_collections_4eeb2c_one")
  end

  # 変数は sql_result でも、集合が空かどうかだけを見る原子命題は「行が返ったか」しか表さない。
  def test_emptiness_check_of_a_sql_result_set_is_an_execution_trace
    assert_equal :execution_trace, Tier.tier_of_atom(RailsFormal::PolicyExpression.parse("#{SQL}_granted_by_user_id.size() > 0"))
    assert_equal :sql_result, Tier.tier_of_atom(RailsFormal::PolicyExpression.parse("#{SQL}_role.contains(0)"))
  end

  def test_highest_tier_of_an_expression_is_the_highest_tier_of_its_atoms
    assert_equal :execution_trace, Tier.highest_tier("not(#{SQL}_granted_by_user_id_is_nil) and #{SQL}_role.contains(0)")
    assert_equal :domain_state, Tier.highest_tier("record_user_id == tenant_user_user_id")
  end
end
