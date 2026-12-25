# frozen_string_literal: true

# RSpec 実行中に、Pundit 風 policy の述語（`show?` など）の「入力 → 結果」を観測して JSONL に書く。
#
# spec の中身（let / subject / FactoryBot / before / モック）は解釈せず、実際に実行して得た値だけを使う。
# 対象アプリのコードは変更しない。次のように `-r` で読み込む:
#
#   RSPEC_POLICY_OBSERVATIONS_PATH=out.jsonl bundle exec rspec -r /path/to/rspec_policy_observer.rb spec/policies/x_spec.rb
#
# 観測の単位は 1 回の述語呼び出し（最上位のみ。policy 内の別 policy 呼び出しは記録しない）。
require "digest"
require "json"
require "set"

module RSpecPolicyObserver
  MAX_SNAPSHOT_DEPTH = 2
  # has_many は、これ以上深い入れ子では展開しない（Tenant 直下のコレクションまでは展開する）。
  MIN_DEPTH_TO_EXPAND_COLLECTIONS = 2
  MAX_COLLECTION_SIZE = 20
  # AR 以外の素のオブジェクト（Example::Member とその roles など）は、判定の入力が
  # 入れ子の配列に入っているため、AR の深さ上限を超えて 2 段まで追う。
  PLAIN_OBJECT_MIN_DEPTH = -2
  MAX_STRING_LENGTH = 200
  UUID_PATTERN = /\A\h{8}-\h{4}-\h{4}-\h{4}-\h{12}\z/
  # 値そのものが実行ごとに変わり、policy の判定に関係しない列。
  VOLATILE_ATTRIBUTES = %w[created_at updated_at].freeze

  OUTPUT_PATH_ENV = "RSPEC_POLICY_OBSERVATIONS_PATH"
  # バリデーション・保存の途中状態を持つ ActiveModel/ActiveRecord の内部 ivar。判定の入力ではない。
  ACTIVE_MODEL_INTERNAL_INSTANCE_VARIABLES = %i[@context_for_validation @errors @validation_context @new_record_before_save
     @active_storage_attached @attachment_changes @_touch_time @validating_belongs_to_for @autosaving_belongs_to_for].freeze

  # 述語呼び出しをフックするため ApplicationPolicy の initialize に差し込む。
  # policy クラスは autoload されるので、最初のインスタンス化時にそのクラスの述語を包む。
  module InstrumentOnInitialize
    def initialize(*arguments, **keyword_arguments, &block)
      super
      RSpecPolicyObserver.instrument_predicates(self.class)
    end
  end

  class SnapshotState
    def initialize
      @alias_by_uuid = {}
      @records_on_current_path = Set.new
    end

    # 同じ UUID は同じ別名にする。判定が ID の一致・不一致に依存するため、等値関係だけを残す。
    def alias_for(uuid)
      @alias_by_uuid[uuid] ||= "uuid-#{@alias_by_uuid.length + 1}"
    end

    # 親へ戻る関連（permission.knowledge など）で循環しないよう、いま辿っている経路上のレコードを覚える。
    def visiting?(record)
      @records_on_current_path.include?(record.object_id)
    end

    def visit(record)
      @records_on_current_path << record.object_id
      yield
    ensure
      @records_on_current_path.delete(record.object_id)
    end
  end

  class << self
    def output_path
      ENV.fetch(OUTPUT_PATH_ENV) { raise KeyError, "#{OUTPUT_PATH_ENV} must name the JSONL file to write" }
    end

    def install!
      raise "ApplicationPolicy is not loaded; Rails must be booted before observation starts" unless defined?(::ApplicationPolicy)
      return if ::ApplicationPolicy.ancestors.include?(InstrumentOnInitialize)

      ::ApplicationPolicy.prepend(InstrumentOnInitialize)
    end

    def instrument_predicates(policy_class)
      @instrumented ||= Set.new
      return if @instrumented.include?(policy_class)

      @instrumented << policy_class
      predicate_names = policy_class.public_instance_methods.select do |name|
        name.end_with?("?") && (policy_class.instance_method(name).owner <= ::ApplicationPolicy)
      end
      observer = self
      wrapper = Module.new do
        predicate_names.each do |predicate_name|
          define_method(predicate_name) do |*arguments, **keyword_arguments, &block|
            observer.observe_call(self, predicate_name, arguments) { super(*arguments, **keyword_arguments, &block) }
          end
        end
      end
      policy_class.prepend(wrapper)
    end

    def observe_call(policy, predicate_name, arguments)
      return yield if nesting_depth.positive?

      self.nesting_depth += 1
      aliases = SnapshotState.new
      call_tree = []
      executed_queries = []
      begin
        returned = capture_sql(executed_queries) { trace_application_calls(call_tree, aliases) { yield } }
      ensure
        self.nesting_depth -= 1
      end
      sql_reads = record_sql_reads(executed_queries, aliases)
      current_example_observations << {
        "policy" => policy.class.name,
        "predicate" => predicate_name.to_s,
        "inputs" => {
          "tenant_user" => snapshot(policy.tenant_user, MAX_SNAPSHOT_DEPTH, aliases),
          "record" => snapshot(policy.record, MAX_SNAPSHOT_DEPTH, aliases),
          "arguments" => arguments.map { |argument| snapshot(argument, MAX_SNAPSHOT_DEPTH, aliases) }
        },
        "call_tree" => call_tree,
        "sql_reads" => sql_reads,
        "result" => snapshot(returned, MAX_SNAPSHOT_DEPTH, aliases)
      }
      returned
    end

    SQL_NAMES_NOT_APPLICATION_READS = %w[SCHEMA TRANSACTION].freeze
    MAX_SQL_ROWS = 5

    # 述語の実行中に発行された SQL を集める。結果行は通知に含まれないため、述語の終了後に
    # 同じ SELECT を同じ接続・同じトランザクション内で再実行して取得する（述語は読み取りのみ）。
    def capture_sql(executed_queries)
      callback = lambda do |_name, _start, _finish, _id, payload|
        next if SQL_NAMES_NOT_APPLICATION_READS.include?(payload[:name]) || payload[:cached]

        executed_queries << payload.slice(:sql, :name, :binds, :type_casted_binds, :connection)
      end
      ::ActiveSupport::Notifications.subscribed(callback, "sql.active_record") { return yield }
    end

    TABLE_PATTERN = /\b(?:FROM|JOIN)\s+"?([a-z_]+)"?/i

    # SELECT 以外が述語の中で発行された場合は黙って無視せず、writes に残して観測の前提違反を明示する。
    def record_sql_reads(executed_queries, aliases)
      executed_queries.map do |query|
        sql = query.fetch(:sql)
        unless sql.lstrip.match?(/\A(SELECT|WITH)\b/i)
          next { "unexpected_non_select" => sql[0, 80] }
        end

        rows = reread_rows(query)
        { "name" => query[:name], "tables" => sql.scan(TABLE_PATTERN).flatten.uniq,
          "signature" => Digest::SHA1.hexdigest(normalize_sql(sql))[0, 6],
          "binds" => Array(query[:type_casted_binds]).map { |value| snapshot(value, 0, aliases) },
          "row_count" => rows.is_a?(Hash) ? rows : rows.length,
          "rows" => rows.is_a?(Hash) ? [] : rows.first(MAX_SQL_ROWS).map { |row| row.reject { |column, _| VOLATILE_ATTRIBUTES.include?(column) }.to_h { |column, value| [column, snapshot(value, 0, aliases)] } } }
      end
    end

    # 観測をまたいで同じ構造のクエリを同じ変数にするため、リテラルと IN 句の個数を畳んだ形で署名を取る。
    def normalize_sql(sql)
      sql.gsub(/'[^']*'/, "?").gsub(/\b\d+\b/, "?").gsub(/\((?:\?,\s*)+\?\)/, "(?)")
    end

    def reread_rows(query)
      connection = query.fetch(:connection)
      connection.select_all(query.fetch(:sql), "observer reread", query[:binds] || []).to_a
    rescue StandardError => error
      { "_unreadable" => error.class.name }
    end

    # policy 述語の実行中に呼ばれたアプリ内メソッド（app/ 配下）の「呼び出し → 戻り値」を記録する。
    # 入力スナップショットだけでは、判定が依存する暗黙の状態（DB クエリ・メモリ上の委譲先）を
    # 取りこぼすため、実際に読まれた値を判定の根拠として残す。
    def trace_application_calls(call_tree, aliases)
      application_directory = "#{::Rails.root}/app/"
      open_entries = []
      summarizing = false
      trace = TracePoint.new(:call, :return) do |event|
        next if summarizing || !event.path.start_with?(application_directory)

        summarizing = true
        begin
          if event.event == :call
            entry = { "depth" => open_entries.length, "receiver" => summarize(event.self, aliases),
                      "method" => event.method_id.to_s, "arguments" => summarize_arguments(event, aliases) }
            call_tree << entry
            open_entries.push(entry)
          else
            entry = open_entries.pop
            entry["return"] = summarize(event.return_value, aliases) if entry
          end
        ensure
          summarizing = false
        end
      end
      trace.enable { return yield }
    end

    def summarize_arguments(event, aliases)
      event.parameters.filter_map do |_kind, name|
        # delegate が生成するメソッドの匿名引数（`*` `**` `&`）は束縛名がなく読めない。
        next unless name.to_s.match?(/\A[A-Za-z_]\w*\z/)

        [name.to_s, summarize(event.binding.local_variable_get(name), aliases)]
      end.to_h
    end

    # クエリを発行せずに値を要約する（Relation は評価しない）。
    def summarize(value, aliases)
      case value
      when nil, true, false, Integer, Float then value
      when Symbol then value.to_s
      when String then snapshot_string(value, aliases)
      when Array then "Array[#{value.length}]"
      else
        if defined?(::ActiveRecord::Relation) && value.is_a?(::ActiveRecord::Relation)
          "Relation<#{value.klass.name}>"
        elsif defined?(::ActiveRecord::Base) && value.is_a?(::ActiveRecord::Base)
          "#{value.class.name}(#{aliases.alias_for(value.id.to_s)})"
        else
          value.class.name
        end
      end
    end

    def nesting_depth
      Thread.current[:rspec_policy_observer_depth] || 0
    end

    def nesting_depth=(value)
      Thread.current[:rspec_policy_observer_depth] = value
    end

    def current_example_observations
      @current_example_observations ||= []
    end

    def flush_example(example)
      observations = current_example_observations.dup
      current_example_observations.clear
      return if observations.empty?

      record = {
        "example" => {
          "location" => example.location,
          "description" => example.full_description,
          "status" => example.exception ? "failed" : "passed"
        },
        "observations" => observations
      }
      File.open(output_path, "a") { |file| file.puts(JSON.generate(record)) }
    end

    # 値を JSON 化可能な構造にする。読めない関連は黙って捨てず `_unreadable` として明示する。
    def snapshot(object, depth, aliases)
      case object
      when nil, true, false, Integer, Float then object
      when Symbol then object.to_s
      when String then snapshot_string(object, aliases)
      when Array then object.first(MAX_COLLECTION_SIZE).map { |element| snapshot(element, depth, aliases) }
      when Hash then object.to_h { |key, value| [key.to_s, snapshot(value, depth, aliases)] }
      else snapshot_object(object, depth, aliases)
      end
    end

    def scalar?(value)
      value.nil? || value == true || value == false || value.is_a?(Numeric) || value.is_a?(Symbol) || value.is_a?(String)
    end

    def snapshot_string(string, aliases)
      return aliases.alias_for(string) if string.match?(UUID_PATTERN)

      string.length > MAX_STRING_LENGTH ? "#{string[0, MAX_STRING_LENGTH]}…" : string
    end

    def snapshot_object(object, depth, aliases)
      if defined?(::ActiveRecord::Base) && object.is_a?(::ActiveRecord::Base)
        snapshot_record(object, depth, aliases)
      elsif defined?(::ActiveRecord::Relation) && object.is_a?(::ActiveRecord::Relation)
        { "_relation" => object.klass.name, "records" => snapshot(object.to_a, depth - 1, aliases) }
      elsif defined?(::ActiveModel::Attributes) && object.is_a?(::ActiveModel::Attributes)
        # ActiveModel::Attributes を使う PORO（TenantUser など）。判定に効くのは宣言された属性。
        # memo_wise などの内部 ivar は実行順で変わるので含めない。
        attributes = object.attributes.transform_values { |value| depth > PLAIN_OBJECT_MIN_DEPTH || scalar?(value) ? snapshot(value, depth - 1, aliases) : "_truncated" }
        { "_class" => object.class.name }.merge(attributes)
      else
        instance_values = object.instance_variables.to_h do |name|
          value = object.instance_variable_get(name)
          [name.to_s.delete_prefix("@"), depth > PLAIN_OBJECT_MIN_DEPTH || scalar?(value) ? snapshot(value, depth - 1, aliases) : "_truncated"]
        end
        { "_class" => object.class.name }.merge(instance_values)
      end
    end

    # AR のレコードに attr_accessor で載せたメモリ上の状態（User#example_member など）は列にも関連にもならない。
    # 新規インスタンスの ivar を基準にして、その差分だけを追加で記録する。
    def extra_instance_variables(record)
      @baseline_instance_variables ||= {}
      baseline = (@baseline_instance_variables[record.class] ||= record.class.new.instance_variables)
      record.instance_variables - baseline - ACTIVE_MODEL_INTERNAL_INSTANCE_VARIABLES
    end

    def snapshot_record(record, depth, aliases)
      return { "_class" => record.class.name, "_cycle" => aliases.alias_for(record.id.to_s) } if aliases.visiting?(record)

      aliases.visit(record) { snapshot_record_body(record, depth, aliases) }
    end

    def snapshot_record_body(record, depth, aliases)
      attributes = record.attributes.reject { |name, _| VOLATILE_ATTRIBUTES.include?(name) }
      result = { "_class" => record.class.name, "_persisted" => record.persisted? }
      attributes.each { |name, value| result[name] = snapshot(value, depth, aliases) }
      return result unless depth.positive?

      extra_instance_variables(record).each do |name|
        result[name.to_s] = snapshot(record.instance_variable_get(name), depth - 1, aliases)
      end
      record.class.reflect_on_all_associations.each do |reflection|
        next if reflection.polymorphic? || reflection.options[:through]
        # 添付ファイル本体は policy の判定に関係せず、巨大で循環する。
        next if reflection.name.to_s.match?(/attachment|blob|variant_records|preview_image/)
        # has_many の展開は浅い層だけにする。入れ子の奥では兄弟レコードが大量に混ざるため。
        # DB から読まれた行は、入力の推測ではなく sql_reads（実際に発行された SELECT の結果）で記録する。
        next if reflection.collection? && depth < MIN_DEPTH_TO_EXPAND_COLLECTIONS

        result["@#{reflection.name}"] =
          begin
            target = record.public_send(reflection.name)
            reflection.collection? ? snapshot(target.to_a, depth - 1, aliases) : snapshot(target, depth - 1, aliases)
          rescue StandardError => error
            { "_unreadable" => error.class.name }
          end
      end
      result
    end
  end
end

RSpec.configure do |config|
  config.before(:suite) do
    RSpecPolicyObserver.output_path
    RSpecPolicyObserver.install!
  end
  config.after(:each) { |example| RSpecPolicyObserver.flush_example(example) }
end
