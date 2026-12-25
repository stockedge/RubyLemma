# frozen_string_literal: true

require_relative "policy_expression"

module RailsFormal
  # 観測変数が「認可の理由」か「実行の痕跡」かを、由来で分ける。
  # 認可判定の結果で SQL が走る / 走らない、という実行経路は結果の予測に使えてしまう（近道学習）。
  # それは認可の理由ではないので、仕様の合成ではまず使わず、他に説明がないときだけ最後に許す。
  #
  # 名前の規則だけで決めるため、判別できるのは SQL 由来かどうかまで。判定後に作られた値（F 階層）は名前から区別できず、
  # ここでは扱わない。業務概念への最終的な分類は人（または LLM）が確認する。
  module PolicyFeatureTier
    # 小さいほど優先して使う。
    TIERS = %i[domain_state sql_result sql_parameter execution_trace].freeze
    SQL_VARIABLE = /\Asql_.+_[0-9a-f]{6}_(?<field>.+)\z/

    module_function

    def rank(tier) = TIERS.index(tier) || raise(ArgumentError, "unknown tier #{tier.inspect}")

    # domain_state    ロール・所属・在籍状態・所有関係など、実行前の状態（SQL を介さない射影）。
    # sql_result      SQL の結果列から導いた集合や値。
    # sql_parameter   SQL の bind 値と取得件数。式の条件としては使えるが、どの SQL が走ったかに依存する。
    # execution_trace SQL の結果列の nil 判定と存在確認（one）。「その SQL が行を返したか」という実行経路そのもの。
    def tier_of(name)
      match = SQL_VARIABLE.match(name)
      return :domain_state unless match

      field = match[:field]
      return :sql_parameter if field.start_with?("bind", "row_count")
      # `SELECT 1 AS one` は行の存在確認で、結果列の _is_nil と同じく「その SQL が行を返したか」しか表さない。
      return :execution_trace if field.end_with?("_is_nil") || field == "one"

      :sql_result
    end

    # 原子命題の階層。SQL 結果の集合の空・非空（granted_by_user_id.size() > 0）は、中身を見ずに「行が返ったか」だけを使うので、
    # 変数が sql_result でも実行の痕跡として扱う。
    def tier_of_atom(atom)
      return :execution_trace if existence_check_of_sql_result?(atom)

      PE.variables(atom).map { tier_of(_1) }.max_by { rank(_1) } || :domain_state
    end

    def existence_check_of_sql_result?(atom)
      case atom
      in PE::Compare(_, PE::Size(PE::Variable(name)), PE::Literal(Integer)) then SQL_VARIABLE.match?(name)
      else false
      end
    end

    def highest_tier(expression_source)
      PE.atoms(PE.parse(expression_source)).map { tier_of_atom(_1) }.max_by { rank(_1) } || :domain_state
    end

    PE = PolicyExpression
  end
end
