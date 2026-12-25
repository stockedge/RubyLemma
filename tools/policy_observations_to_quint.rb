#!/usr/bin/env ruby
# frozen_string_literal: true

# rspec_policy_observer.rb が出力した観測（JSONL）から、1 つの policy 述語について
#   facts:  観測 → Quint 変数表（入力の平坦化 + 判定中に読まれた oracle 値）
#   check:  式（Quint の真偽値式）が、観測した全例の結果と一致するかを quint test で検査
# を行う。式が観測と一致しても「仕様として正しい」ことは意味しない。観測した例の範囲の無矛盾性だけを保証する。
require "digest"
require "json"
require "open3"
require "optparse"
require "timeout"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression"

module PolicyObservationsToQuint
  class Error < StandardError; end

  # 判定の入力ではない自由記述・採番の列。
  EXCLUDED_KEYS = %w[description error_message code content_type sort_order rank last_synced_at created_at updated_at].freeze
  # 個人情報（対象アプリの従業員の氏名・連絡先など）は判定に関係せず、外部 LLM へ渡す事実表にも含めない。
  EXCLUDED_KEY_PATTERN = /name|yomi|email|emp_code|address|birth|zip|resume|gender|phone|profile_images|occupation|contract|salary/.freeze
  MAX_LIST_DEPTH = 3
  QUINT_RESERVED = %w[and or not all any if else val var def action run pure module import type assume init step true false int str bool Set List].freeze

  module_function

  def load_observations(path, policy:, predicate:)
    rows = []
    File.foreach(path) do |line|
      record = JSON.parse(line)
      record.fetch("observations").each do |observation|
        next unless observation.fetch("policy") == policy && observation.fetch("predicate") == predicate
        raise Error, "#{record.dig('example', 'location')}: non-boolean result #{observation['result'].inspect}" unless [true, false].include?(observation["result"])

        rows << { "example" => record.fetch("example").fetch("location"), "observation" => observation }
      end
    end
    raise Error, "no observations for #{policy}##{predicate} in #{path}" if rows.empty?

    rows
  end

  # 入力スナップショットを {path => 値} に平坦化する。レコードの配列は、フィールドごとの集合にする。
  def flatten_inputs(value, path, output, list_depth = 0)
    case value
    when Hash
      return if value.key?("_cycle") || value.key?("_unreadable")

      value.each do |key, child|
        # tenant_id は 1 テナントのテスト内では全レコードで同じ値になり、事実表を膨らませるだけで判定を区別しない。
        next if key.start_with?("_") || EXCLUDED_KEYS.include?(key) || key == "tenant_id" || key.match?(EXCLUDED_KEY_PATTERN)

        flatten_inputs(child, path + [key.delete_prefix("@")], output, list_depth)
      end
    when Array
      collect_list(value, path, output, list_depth)
    when String
      output[path.join("_")] = value unless value == "_truncated"
    else
      output[path.join("_")] = value
    end
  end

  def collect_list(list, path, output, list_depth)
    output["#{path.join('_')}_size"] = list.length
    return if list_depth >= MAX_LIST_DEPTH

    element_fields = list.each_with_object({}) do |element, fields|
      next unless element.is_a?(Hash)

      scratch = {}
      flatten_inputs(element, [], scratch, list_depth + 1)
      # 要素自身の PK と、全行共通のテナント FK は判定に関係せず、事実表を大きくするだけ。
      scratch.each { |name, scalar| (fields[name] ||= []) << scalar unless %w[id tenant_id].include?(name) }
    end
    element_fields.each { |name, scalars| output["#{path.join('_')}_#{name}"] = { "set" => scalars.compact.uniq } }
  end

  # 判定中に読まれた、引数なしの TenantUser / User の述語値。policy の入力から見た「事実」。
  # depth 1 の呼び出しは policy が直接委譲する先で、結果をそのまま言い換えるだけの説明になる。
  # oracle_min_depth 未満の呼び出しは事実に含めず、その中身（より深い事実・入力）で説明させる。
  def oracle_facts(call_tree, oracle_min_depth)
    facts = {}
    call_tree.each do |entry|
      next if entry.fetch("depth") < oracle_min_depth
      receiver = entry.fetch("receiver").sub(/\(uuid-\d+\)\z/, "")
      next unless %w[TenantUser User].include?(receiver)
      next unless entry.fetch("arguments").empty? && [true, false].include?(entry["return"])

      facts["oracle_#{receiver.downcase}_#{entry.fetch('method').delete_suffix('?')}"] ||= entry["return"]
    end
    facts
  end

  # 述語の実行中に実際に読まれた DB 行。クエリの構造（署名）ごとに、行数・バインド値・結果列を変数にする。
  # バインド値と結果の ID は入力と同じ別名で記録されているので、入力との等値関係も保たれる。
  def sql_facts(sql_reads)
    facts = {}
    sql_reads.each do |read|
      next if read.key?("unexpected_non_select")

      label = "sql_#{read.fetch('tables').join('_')}_#{read.fetch('signature')}"
      next if facts.key?("#{label}_row_count") # 同じ構造の再実行は最初の結果だけ使う

      row_count = read.fetch("row_count")
      next if row_count.is_a?(Hash) # 再読み込みに失敗した読み取りは事実にしない（unreadable_sql_reads で数える）

      facts["#{label}_row_count"] = row_count
      read.fetch("binds").each_with_index { |value, index| facts["#{label}_bind#{index}"] = value unless value.nil? }
      columns = read.fetch("rows").each_with_object({}) do |row, by_column|
        row.each { |column, value| (by_column[column] ||= []) << value unless value.nil? || column.match?(EXCLUDED_KEY_PATTERN) || column.match?(/\A(tenant_id|created_at|updated_at)\z/) }
      end
      columns.each { |column, values| facts["#{label}_#{column}"] = { "set" => values.uniq } }
    end
    facts
  end

  def row_facts(observation, oracle_min_depth: 2)
    facts = {}
    inputs = observation.fetch("inputs")
    flatten_inputs(inputs.fetch("tenant_user"), ["tenant_user"], facts)
    flatten_inputs(inputs.fetch("record"), ["record"], facts)
    inputs.fetch("arguments").each_with_index { |argument, index| flatten_inputs(argument, ["argument#{index}"], facts) }
    facts.merge(oracle_facts(observation.fetch("call_tree"), oracle_min_depth)).merge(sql_facts(observation.fetch("sql_reads", [])))
  end

  def alias_number(value)
    value.is_a?(String) && value.match(/\Auuid-(\d+)\z/) ? Regexp.last_match(1).to_i : nil
  end

  OPAQUE_ID_BASE = 1_000_000

  # UUID の別名（uuid-N）と、実アプリ由来の "1" のような非 UUID の ID が同じ列に混在する場合、
  # 非 UUID の文字列を別名と衝突しない整数に写す。等値関係（同じ文字列は同じ整数）だけを保つ。
  def normalize_opaque_ids!(rows)
    opaque_ids = {}
    rows.flat_map(&:keys).uniq.each do |name|
      values = rows.map { |row| row[name] }.compact
      kinds = values.map { |value| scalar_kind(value) }.uniq.sort
      next unless kinds == %w[int str]

      rows.each do |row|
        value = row[name]
        row[name] = OPAQUE_ID_BASE + (opaque_ids[value] ||= opaque_ids.length) if value.is_a?(String) && !alias_number(value)
      end
    end
  end

  # 変数の型を全観測から決める。観測ごとに型が食い違う変数は、黙って落とさず skipped として報告する。
  def build_variable_table(rows)
    names = rows.flat_map { |row| row.keys }.uniq.sort
    variables = []
    skipped = []
    names.each do |name|
      values = rows.map { |row| row[name] }
      present = values.reject(&:nil?)
      kinds = present.map { |value| scalar_kind(value) }.uniq
      if kinds.length > 1 || kinds.empty? || kinds == ["float"]
        # Quint に小数は無いので、混在・空・小数の変数は黙って落とさず skipped に理由を残す。
        skipped << { "name" => name, "reason" => kinds == ["float"] ? "float values are not representable in Quint" : "mixed or empty kinds: #{kinds.inspect}" }
        next
      end
      constant = present.uniq.length == 1 && present.length == values.length
      # 全観測で同じ bool/str の列は判定を区別しない。ID の別名（int・集合）は、他の ID 列と値を共有する
      # 行がなければ等値関係に効かないので落とす。共有があれば残す。
      next if constant && %w[bool str].include?(kinds.first) && !name.start_with?("oracle_")
      next if constant && %w[int set_int].include?(kinds.first) && !shares_alias_with_other_column?(rows, name)

      variables << { "name" => quint_name(name), "source" => name, "type" => kinds.first, "nullable" => values.any?(&:nil?) || values.length != rows.length }
    end
    { "variables" => variables, "skipped" => skipped }
  end

  def alias_values_of(value)
    case value
    when Hash then value.fetch("set").filter_map { |element| alias_number(element) }
    else [alias_number(value)].compact
    end
  end

  def shares_alias_with_other_column?(rows, name)
    rows.any? do |row|
      own = alias_values_of(row[name])
      next false if own.empty?

      row.any? { |other_name, other| other_name != name && !(own & alias_values_of(other)).empty? }
    end
  end

  def scalar_kind(value)
    case value
    when true, false then "bool"
    when Integer then "int"
    when Float then "float"
    when Hash then set_kind(value.fetch("set"))
    when String then alias_number(value) ? "int" : "str"
    else raise Error, "unsupported value #{value.inspect}"
    end
  end

  # 真偽値だけの集合（knowledges.is_published の射影など）を Set[str] と誤って分類しないよう、別の型にする。空集合は set_int のまま。
  def set_kind(elements)
    return "set_bool" if !elements.empty? && elements.all? { [true, false].include?(_1) }

    elements.all? { |element| alias_number(element) || element.is_a?(Integer) } ? "set_int" : "set_str"
  end

  def quint_name(source)
    name = source.gsub(/[^A-Za-z0-9_]/, "_").gsub(/_+/, "_").downcase
    name = "v_#{name}" if name.match?(/\A\d/) || QUINT_RESERVED.include?(name)
    name
  end

  def quint_literal(value, kind)
    case kind
    when "bool" then value.to_s
    when "int" then (alias_number(value) || value).to_s
    when "str" then JSON.generate(value)
    when "set_int" then "Set(#{value.fetch('set').map { |element| alias_number(element) || element }.join(', ')})"
    when "set_str" then "Set(#{value.fetch('set').map { |element| JSON.generate(element) }.join(', ')})"
    when "set_bool" then "Set(#{value.fetch('set').join(', ')})"
    end
  end

  def quint_default(kind)
    { "bool" => "false", "int" => "0", "str" => '""', "set_int" => "Set()", "set_str" => "Set()", "set_bool" => "Set()" }.fetch(kind)
  end

  def quint_type(kind)
    { "bool" => "bool", "int" => "int", "str" => "str", "set_int" => "Set[int]", "set_str" => "Set[str]", "set_bool" => "Set[bool]" }.fetch(kind)
  end

  def build_facts(input_path, policy:, predicate:, oracle_min_depth: 2)
    observations = load_observations(input_path, policy: policy, predicate: predicate)
    flattened = observations.map { |entry| row_facts(entry.fetch("observation"), oracle_min_depth: oracle_min_depth) }
    normalize_opaque_ids!(flattened)
    table = build_variable_table(flattened)
    variables = table.fetch("variables")
    # nullable 変数は「値が無い」を別の真偽値 <name>_is_nil で表す。
    rows = observations.each_with_index.map do |entry, index|
      values = {}
      variables.each do |variable|
        raw = flattened[index][variable.fetch("source")]
        values[variable.fetch("name")] = raw.nil? ? quint_default(variable.fetch("type")) : quint_literal(raw, variable.fetch("type"))
        values["#{variable.fetch('name')}_is_nil"] = raw.nil?.to_s if variable.fetch("nullable")
      end
      { "example" => entry.fetch("example"), "result" => entry.dig("observation", "result"), "values" => values }
    end
    unique_rows = rows.uniq { |row| [row.fetch("values"), row.fetch("result")] }
    contradictions = unique_rows.group_by { |row| row.fetch("values") }.select { |_values, group| group.map { |row| row.fetch("result") }.uniq.length > 1 }
    {
      "schema_version" => 1, "policy" => policy, "predicate" => predicate, "oracle_min_depth" => oracle_min_depth,
      "source_sha256" => Digest::SHA256.file(input_path).hexdigest,
      "observation_count" => rows.length, "distinct_row_count" => unique_rows.length,
      "variables" => variables.flat_map do |variable|
        base = [{ "name" => variable.fetch("name"), "type" => quint_type(variable.fetch("type")), "source" => variable.fetch("source") }]
        variable.fetch("nullable") ? base + [{ "name" => "#{variable.fetch('name')}_is_nil", "type" => "bool", "source" => variable.fetch("source") }] : base
      end,
      "skipped_variables" => table.fetch("skipped"),
      # 同じ入力で結果が割れる = 観測した入力が判定の根拠として不足している。
      "insufficient_observation_groups" => contradictions.values.map { |group| group.map { |row| row.slice("example", "result") } },
      "rows" => unique_rows
    }
  end

  def quint_module_source(facts, expression)
    modules = facts.fetch("rows").each_with_index.map do |row, index|
      definitions = row.fetch("values").map { |name, literal| "  pure val #{name} = #{literal}" }.join("\n")
      "module obs_#{index} {\n#{definitions}\n  pure val check = (#{expression})\n}\n"
    end
    imports = facts.fetch("rows").each_index.map { |index| "  import obs_#{index}" }.join("\n")
    assertions = facts.fetch("rows").each_with_index.map do |row, index|
      "  val matches_#{index} = (obs_#{index}::check == #{row.fetch('result')})"
    end.join("\n")
    all_matches = facts.fetch("rows").each_index.map { |index| "matches_#{index}" }.join(" and ")
    "#{modules.join("\n")}\nmodule main {\n#{imports}\n#{assertions}\n  var unused: int\n  action init = unused' = 0\n  action step = unused' = unused\n  run observationsMatchTest = init.then(all { assert(#{all_matches}), step })\n#{per_row_runs(facts)}}\n"
  end

  def per_row_runs(facts)
    facts.fetch("rows").each_index.map do |index|
      "  run row#{index}Test = init.then(all { assert(matches_#{index}), step })\n"
    end.join
  end

  # 式の注入を防ぐため、Quint の定義・モジュール構文を持ち込める文字は式から拒否する。
  def validate_expression!(expression)
    raise Error, "expression must be a single line" if expression.include?("\n")
    raise Error, "expression contains forbidden syntax" if expression.match?(/[{};]|\b(module|import|action|var|run|val|def|init|step)\b/)
  end

  # 判定の語彙。観測との照合結果と、検査基盤の異常を混同しないために分ける。
  #   consistent_with_observations / falsified_by_observations … 評価器が正常に動き、全行一致 / 実際に不一致
  #   quint_typecheck_failed … 式が Quint の型検査を通らない（未対応・誤り）
  #   evaluator_error        … Quint 評価器が異常終了した（recursion limit 等）。不一致の証拠にならない
  #   evaluator_disagreement … Quint と独立評価器（PolicyExpression）が同じ行で食い違った。どちらかが誤り
  #   timeout                … 時間切れ。一致とも不一致とも言えない
  INFRASTRUCTURE_FAILURE_STATUSES = %w[evaluator_error evaluator_disagreement timeout].freeze
  QUINT_ASSERTION_FAILED = /\d+\) (row\d+Test):\n\s+Error \[QNT508\]: Assertion failed/
  QUINT_ROW_FAILED = /\d+\) (row\d+Test):\n\s+(Error[^\n]*)/

  def quint_timeout_seconds = Integer(ENV.fetch("QUINT_TIMEOUT_SECONDS", "180"))

  # 検査基盤の異常を、観測との不一致として扱わせない（CEGIS・一般化が壊れた検査器の出力で式を直し続けるのを防ぐ）。
  def assert_judged!(verdict)
    return verdict unless INFRASTRUCTURE_FAILURE_STATUSES.include?(verdict.fetch("status"))

    raise Error, "#{verdict.fetch('status')}: #{verdict['detail']&.lines&.first(3)&.join&.strip}"
  end

  # Quint 評価器は 1 モジュールに行を詰めすぎると "recursion limit exceeded" で全テストが落ちる（144 行で確認）。
  # 実在しない不一致を報告しないよう、行をチャンクに分けて検査し結果を合算する。
  MAX_ROWS_PER_QUINT_MODULE = 40

  def check(facts, expression, quint_bin: ENV.fetch("QUINT_BIN", "quint"))
    rows = facts.fetch("rows")
    return check_chunk(facts, expression, quint_bin:) if rows.length <= MAX_ROWS_PER_QUINT_MODULE

    verdicts = rows.each_slice(MAX_ROWS_PER_QUINT_MODULE).with_index.map do |chunk, chunk_index|
      [chunk_index * MAX_ROWS_PER_QUINT_MODULE, check_chunk(facts.merge("rows" => chunk), expression, quint_bin:)]
    end
    abnormal = verdicts.map(&:last).find { _1.fetch("status") != "consistent_with_observations" && _1.fetch("status") != "falsified_by_observations" }
    return abnormal if abnormal

    failing_rows = verdicts.flat_map do |offset, verdict|
      verdict.fetch("failing_rows").map { _1.merge("row_index" => _1.fetch("row_index") + offset) }
    end
    consistent = verdicts.all? { |_offset, verdict| verdict.fetch("status") == "consistent_with_observations" }
    { "status" => consistent ? "consistent_with_observations" : "falsified_by_observations", "rows_checked" => rows.length,
      "failing_rows" => failing_rows, "cross_check" => verdicts.map { _2["cross_check"] }.uniq.join(","), "detail" => consistent ? nil : verdicts.map { _2["detail"] }.compact.first }
  end

  def check_chunk(facts, expression, quint_bin:)
    validate_expression!(expression)
    Dir.mktmpdir("policy-obs-quint") do |directory|
      path = File.join(directory, "observations.qnt")
      File.write(path, quint_module_source(facts, expression))
      type_out, type_status = Open3.capture2e(quint_bin, "typecheck", path)
      return { "status" => "quint_typecheck_failed", "detail" => type_out.lines.first(12).join } unless type_status.success?

      test_out, test_status = capture_with_timeout(quint_bin, "test", path, "--main", "main", "--match", "Test$", "--seed", "1")
      return { "status" => "timeout", "rows_checked" => facts.fetch("rows").length, "detail" => "quint test exceeded #{quint_timeout_seconds}s" } if test_status == :timeout

      judge_quint_run(facts, expression, test_out, test_status.success?)
    end
  end

  def capture_with_timeout(*command)
    Open3.popen2e(*command, pgroup: true) do |stdin, output, wait_thread|
      stdin.close
      reader = Thread.new { output.read }
      begin
        Timeout.timeout(quint_timeout_seconds) { wait_thread.join }
      rescue Timeout::Error
        Process.kill("KILL", -wait_thread.pid) rescue nil
        reader.kill
        return ["", :timeout]
      end
      [reader.value, wait_thread.value]
    end
  end

  # Quint の行ごとの結果を、独立評価器（Ruby）の評価と突き合わせて判定する。
  # 行が落ちた理由が QNT508（assert 不成立）以外なら評価器の異常であり、不一致の根拠にしない。
  def judge_quint_run(facts, expression, test_out, quint_succeeded)
    rows = facts.fetch("rows")
    assertion_failures = test_out.scan(QUINT_ASSERTION_FAILED).flatten.uniq
    other_failures = test_out.scan(QUINT_ROW_FAILED).reject { |_name, message| message.include?("QNT508") }.map(&:first).uniq
    row_failure_count = test_out.scan(/\d+\) row\d+Test failed/).length
    unless quint_succeeded
      if other_failures.any? || (row_failure_count.positive? && assertion_failures.empty?) || row_failure_count.zero?
        return { "status" => "evaluator_error", "rows_checked" => rows.length, "detail" => test_out.lines.grep(/Error/).first(3).join.then { _1.empty? ? test_out.lines.first(10).join : _1 } }
      end
    end

    quint_failing = assertion_failures.map { _1[/\d+/].to_i }.sort
    cross_check, disagreements = cross_check_with_independent_evaluator(rows, expression, quint_failing)
    return { "status" => "evaluator_disagreement", "rows_checked" => rows.length, "cross_check" => cross_check, "disagreeing_rows" => disagreements,
             "detail" => "Quint and the independent evaluator disagree on rows #{disagreements.first(10).inspect}" } if disagreements.any?

    { "status" => quint_failing.empty? ? "consistent_with_observations" : "falsified_by_observations", "rows_checked" => rows.length, "cross_check" => cross_check,
      "failing_rows" => quint_failing.map { |row_index| rows.fetch(row_index).slice("example", "result").merge("row_index" => row_index) },
      "detail" => quint_failing.empty? ? nil : test_out.lines.first(20).join }
  end

  def cross_check_with_independent_evaluator(rows, expression, quint_failing)
    tree = RailsFormal::PolicyExpression.parse(expression)
    disagreements = rows.each_index.select do |index|
      independent_match = RailsFormal::PolicyExpression.evaluate_row(tree, rows.fetch(index).fetch("values")) == rows.fetch(index).fetch("result")
      independent_match == quint_failing.include?(index)
    end
    ["agreed", disagreements]
  rescue RailsFormal::PolicyExpression::UnsupportedSyntax, RailsFormal::PolicyExpression::EvaluationError => error
    ["unchecked: #{error.message}", []]
  end

  def run(argv)
    command = argv.shift
    options = {}
    OptionParser.new do |parser|
      parser.on("--input PATH") { |value| options[:input] = value }
      parser.on("--policy NAME") { |value| options[:policy] = value }
      parser.on("--predicate NAME") { |value| options[:predicate] = value }
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--expression EXPR") { |value| options[:expression] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--oracle-min-depth N", Integer) { |value| options[:oracle_min_depth] = value }
    end.parse!(argv)
    output =
      case command
      when "facts" then build_facts(options.fetch(:input), policy: options.fetch(:policy), predicate: options.fetch(:predicate), oracle_min_depth: options.fetch(:oracle_min_depth, 2))
      when "check" then check(JSON.parse(File.read(options.fetch(:facts))), options.fetch(:expression))
      else raise Error, "usage: policy_observations_to_quint.rb {facts|check} [options]"
      end
    text = JSON.pretty_generate(output)
    options[:output] ? File.write(options[:output], text) : puts(text)
    command == "check" && output["status"] != "consistent_with_observations" ? 1 : 0
  rescue Error, KeyError, OptionParser::ParseError => error
    warn "policy_observations_to_quint: #{error.message}"
    2
  end
end

exit PolicyObservationsToQuint.run(ARGV) if $PROGRAM_NAME == __FILE__
