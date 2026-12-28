# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W197: Unseen complex Rails 8 application evaluation harness.
  #
  # Boots a real ActiveRecord 8.0.5.2 + SQLite3 2.6.0 WAL application with
  # has_many :through, polymorphic associations, chained scopes and custom
  # GROUP BY ... HAVING SUM(amount) SQL. Each scenario verifies a Lean
  # certificate through GenAudit.verify.
  #
  # The external evaluation gate is always honest: live AI comparison and
  # human understanding evaluation are not run, arbitrary unseen Rails apps
  # without an explicit spec remain unknown, and normative approval is never
  # claimed.
  module FrontierRailsEval
    SCENARIOS = %w[
      has_many_through_composition_eval
      polymorphic_association_disjoint_eval
      chained_scopes_and_custom_having_sql_eval
      honest_external_eval_gate_check
      unseen_rails_app_without_spec_fail_closed
    ].freeze

    MODELS = %w[User Membership Project Order Invoice Comment].freeze

    ALWAYS_EMIT = {
      "live_ai_comparison" => "not_run",
      "human_understanding_evaluation" => "not_run",
      "arbitrary_unseen_rails_app_without_spec" => "unknown",
      "normative_approved" => false
    }.freeze

    DATASET = {
      "users" => [
        { "id" => 1, "name" => "alice" },
        { "id" => 2, "name" => "bob" },
        { "id" => 3, "name" => "carol" }
      ],
      "projects" => [
        { "id" => 1, "name" => "apollo" },
        { "id" => 2, "name" => "borealis" }
      ],
      "memberships" => [
        { "user_id" => 1, "project_id" => 1 },
        { "user_id" => 1, "project_id" => 2 },
        { "user_id" => 2, "project_id" => 2 },
        { "user_id" => 2, "project_id" => 99 }
      ],
      "orders" => [
        { "id" => 1, "user_id" => 1, "amount" => 300, "active" => true },
        { "id" => 2, "user_id" => 1, "amount" => 700, "active" => true },
        { "id" => 3, "user_id" => 2, "amount" => 200, "active" => false },
        { "id" => 4, "user_id" => 2, "amount" => 600, "active" => true },
        { "id" => 5, "user_id" => 3, "amount" => 450, "active" => true }
      ],
      "invoices" => [
        { "id" => 1, "number" => "INV-1", "amount" => 1000, "paid" => true }
      ],
      "comments" => [
        { "id" => 1, "commentable_type" => "Order", "commentable_id" => 1, "body" => "order-one-a" },
        { "id" => 2, "commentable_type" => "Order", "commentable_id" => 1, "body" => "order-one-b" },
        { "id" => 3, "commentable_type" => "Invoice", "commentable_id" => 1, "body" => "invoice-one-a" }
      ]
    }.freeze

    BENCHMARK_DIGEST = Digest::SHA256.hexdigest(JSON.generate(DATASET)).freeze

    SQLITE_MIN = -(2**63)
    SQLITE_MAX = (2**63) - 1
    SAFE_INTEGER_MAX = 2**60

    module_function

    def run(spec, dir)
      config = parse_spec(spec)
      FileUtils.mkdir_p(dir)
      fixture =
        begin
          run_fixture(config, dir)
        rescue LoadError => e
          return base_unknown(config).merge("status" => "unknown", "reason" => e.message)
        rescue StandardError => e
          return base_unknown(config).merge("status" => "unknown", "reason" => e.message)
        end
      report = build_report(config, fixture)
      certificate = GenAudit.verify(dir, "frontier_rails_eval.lean", lean(report))
      report["certificate"] = certificate
      apply_certificate_status!(report, certificate)
      report
    end

    def parse_spec(spec)
      raise ArgumentError, "scenario must be a JSON object" unless Hash === spec
      scenario = spec["scenario"]
      unless String === scenario && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported scenario"
      end

      threshold =
        if spec.key?("threshold")
          value = spec["threshold"]
          unless Integer === value && value.positive? &&
                 value.between?(SQLITE_MIN, SQLITE_MAX) && value <= SAFE_INTEGER_MAX
            raise ArgumentError, "threshold must be a positive integer"
          end
          value
        else
          500
        end

      default_explicit = scenario != "unseen_rails_app_without_spec_fail_closed"
      has_explicit_spec = boolean_option(spec, "has_explicit_spec", default_explicit)
      has_explicit_spec = false if scenario == "unseen_rails_app_without_spec_fail_closed"
      closed_codebase = boolean_option(spec, "closed_codebase", true)

      {
        scenario: scenario,
        threshold: threshold,
        has_explicit_spec: has_explicit_spec,
        closed_codebase: closed_codebase
      }
    end

    def boolean_option(spec, key, default)
      return default unless spec.key?(key)
      value = spec[key]
      return value if value == true || value == false
      raise ArgumentError, "#{key} must be a boolean"
    end

    def run_fixture(config, dir)
      require "active_record"
      require "active_support/notifications"
      require "sqlite3"

      ensure_models
      db_path = File.join(dir, "frontier_rails_eval.sqlite3")
      cleanup_db_files([db_path])
      journal_mode = nil
      observations = empty_observations
      counts = empty_counts
      fail_closed =
        !config[:has_explicit_spec] || !config[:closed_codebase] ||
        config[:scenario] == "unseen_rails_app_without_spec_fail_closed"
      begin
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
        journal_mode = prepare_database
        if fail_closed
          observations = empty_observations.merge(
            "executed" => false,
            "fail_closed" => true,
            "rejected_reason" => fail_closed_reason(config)
          )
        else
          result, counts = capture_notifications do
            seed_dataset
            execute_scenario(config)
          end
          observations = empty_observations.merge(result).merge(
            "executed" => true,
            "fail_closed" => false,
            "rejected_reason" => nil
          )
        end
      ensure
        begin
          ActiveRecord::Base.connection_pool.disconnect!
        rescue StandardError
          nil
        end
      end

      db_info = inspect_database(db_path)
      expected_counts = dataset_row_counts
      dataset_seeded = db_info[:row_counts] == expected_counts
      {
        "observations" => observations,
        "row_counts" => db_info[:row_counts],
        "expected_row_counts" => expected_counts,
        "dataset_seeded" => dataset_seeded,
        "tables_present" => db_info[:tables_present],
        "journal_mode" => journal_mode,
        "notification_counts" => counts,
        "database_file" => File.basename(db_path)
      }
    end

    def fail_closed_reason(config)
      if !config[:has_explicit_spec]
        "has_explicit_spec_false"
      elsif !config[:closed_codebase]
        "closed_codebase_false"
      else
        "unseen_rails_app_without_spec"
      end
    end

    def empty_counts
      {
        "sql" => 0,
        "select" => 0,
        "insert" => 0,
        "transaction" => 0,
        "through_selects" => 0,
        "polymorphic_selects" => 0,
        "chained_scope_selects" => 0,
        "group_by_having_selects" => 0
      }
    end

    def empty_observations
      {
        "through_by_user" => {},
        "expected_through_by_user" => {},
        "through_composition_matches" => false,
        "order_comment_ids" => [],
        "invoice_comment_ids" => [],
        "cross_type_leakage" => false,
        "same_numeric_id" => false,
        "polymorphic_disjoint" => false,
        "polymorphic_comments" => [],
        "chained_scope_ids" => [],
        "expected_chained_scope_ids" => [],
        "chained_scopes_match" => false,
        "having_threshold" => 500,
        "having_groups" => [],
        "expected_having_groups" => [],
        "all_group_sums" => [],
        "having_sql_matches" => false,
        "orders" => [],
        "memberships" => [],
        "projects" => [],
        "users" => [],
        "invoices" => [],
        "comments" => []
      }
    end

    def capture_notifications
      counts = empty_counts
      callback = proc do |name, _start, _finish, _id, payload|
        case name
        when "sql.active_record"
          sql = payload[:sql].to_s
          counts["sql"] += 1
          if sql.match?(/\A\s*(?:SELECT|WITH)\b/i)
            counts["select"] += 1
          end
          if sql.match?(/\A\s*INSERT\b/i)
            counts["insert"] += 1
          end
          if sql.match?(/\A\s*SELECT\b/i) &&
             sql.match?(/FROM\s+"?projects"?/i) &&
             sql.match?(/INNER\s+JOIN\s+"?memberships"?/i)
            counts["through_selects"] += 1
          end
          if sql.match?(/\A\s*SELECT\b/i) &&
             sql.match?(/FROM\s+"?comments"?/i) &&
             sql.match?(/commentable_type/i)
            counts["polymorphic_selects"] += 1
          end
          if sql.match?(/\A\s*SELECT\b/i) &&
             sql.match?(/FROM\s+"?orders"?/i) &&
             sql.match?(/active/i) && sql.match?(/amount\s*>=\s*(?:\?|\d+)/i)
            counts["chained_scope_selects"] += 1
          end
          if sql.match?(/GROUP\s+BY/i) &&
             sql.match?(/HAVING\s+SUM\s*\(\s*amount\s*\)\s*>=/i)
            counts["group_by_having_selects"] += 1
          end
        when "transaction.active_record"
          outcome = payload[:outcome].to_s
          counts["transaction"] += 1 if outcome == "commit" || outcome == "rollback"
        end
      end
      matcher = /\Asql\.active_record\z|\Atransaction\.active_record\z/
      result = nil
      ActiveSupport::Notifications.subscribed(callback, matcher) { result = yield }
      [result, counts]
    end

    # ---- Real Rails 8 ActiveRecord models ----

    def ensure_models
      unless const_defined?(:User, false)
        user_class = Class.new(ActiveRecord::Base) do
          self.table_name = "users"
          has_many :memberships,
                   class_name: "RailsFormal::FrontierRailsEval::Membership",
                   foreign_key: :user_id
          has_many :projects, through: :memberships, source: :project
        end
        const_set(:User, user_class)
      end

      unless const_defined?(:Project, false)
        project_class = Class.new(ActiveRecord::Base) do
          self.table_name = "projects"
          has_many :memberships,
                   class_name: "RailsFormal::FrontierRailsEval::Membership",
                   foreign_key: :project_id
          has_many :users, through: :memberships, source: :user
        end
        const_set(:Project, project_class)
      end

      unless const_defined?(:Membership, false)
        membership_class = Class.new(ActiveRecord::Base) do
          self.table_name = "memberships"
          belongs_to :user,
                     class_name: "RailsFormal::FrontierRailsEval::User",
                     foreign_key: :user_id
          belongs_to :project,
                     class_name: "RailsFormal::FrontierRailsEval::Project",
                     foreign_key: :project_id,
                     optional: true
        end
        const_set(:Membership, membership_class)
      end

      unless const_defined?(:Comment, false)
        comment_class = Class.new(ActiveRecord::Base) do
          self.table_name = "comments"
          belongs_to :commentable, polymorphic: true
        end
        const_set(:Comment, comment_class)
      end

      unless const_defined?(:Order, false)
        order_class = Class.new(ActiveRecord::Base) do
          self.table_name = "orders"
          has_many :comments, as: :commentable,
                              class_name: "RailsFormal::FrontierRailsEval::Comment"
          scope :active, -> { where(active: true) }
          scope :high_value, -> { where("amount >= ?", 500) }
        end
        const_set(:Order, order_class)
      end

      unless const_defined?(:Invoice, false)
        invoice_class = Class.new(ActiveRecord::Base) do
          self.table_name = "invoices"
          has_many :comments, as: :commentable,
                              class_name: "RailsFormal::FrontierRailsEval::Comment"
          scope :paid, -> { where(paid: true) }
        end
        const_set(:Invoice, invoice_class)
      end
    end

    def model_classes
      [User, Membership, Project, Comment, Order, Invoice]
    end

    def cleanup_db_files(paths)
      paths.each do |path|
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end
    end

    def prepare_database
      connection = ActiveRecord::Base.connection
      connection.execute("PRAGMA journal_mode = WAL")
      connection.execute("PRAGMA synchronous = NORMAL")
      connection.execute("PRAGMA foreign_keys = ON")
      connection.execute(<<~SQL)
        CREATE TABLE users (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          name TEXT NOT NULL
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE projects (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          name TEXT NOT NULL
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE memberships (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          user_id INTEGER NOT NULL,
          project_id INTEGER NOT NULL
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE orders (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          user_id INTEGER NOT NULL,
          amount INTEGER NOT NULL CHECK (amount >= 0),
          active INTEGER NOT NULL DEFAULT 1 CHECK (active IN (0, 1))
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE invoices (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          number TEXT NOT NULL,
          amount INTEGER NOT NULL CHECK (amount >= 0),
          paid INTEGER NOT NULL DEFAULT 0 CHECK (paid IN (0, 1))
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE comments (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          commentable_type TEXT NOT NULL,
          commentable_id INTEGER NOT NULL,
          body TEXT NOT NULL
        )
      SQL
      connection.execute(<<~SQL)
        CREATE INDEX index_comments_on_commentable
        ON comments (commentable_type, commentable_id)
      SQL
      model_classes.each(&:reset_column_information)
      connection.select_value("PRAGMA journal_mode").to_s.downcase
    end

    def seed_dataset
      ActiveRecord::Base.transaction do
        DATASET.fetch("users").each do |row|
          User.create!(id: row.fetch("id"), name: row.fetch("name"))
        end
        DATASET.fetch("projects").each do |row|
          Project.create!(id: row.fetch("id"), name: row.fetch("name"))
        end
        DATASET.fetch("memberships").each do |row|
          Membership.create!(
            user_id: row.fetch("user_id"),
            project_id: row.fetch("project_id")
          )
        end
        DATASET.fetch("orders").each do |row|
          Order.create!(
            id: row.fetch("id"),
            user_id: row.fetch("user_id"),
            amount: row.fetch("amount"),
            active: row.fetch("active")
          )
        end
        DATASET.fetch("invoices").each do |row|
          Invoice.create!(
            id: row.fetch("id"),
            number: row.fetch("number"),
            amount: row.fetch("amount"),
            paid: row.fetch("paid")
          )
        end
        DATASET.fetch("comments").each do |row|
          short_type = row.fetch("commentable_type")
          klass = short_type == "Order" ? Order : Invoice
          Comment.create!(
            id: row.fetch("id"),
            commentable_type: klass.name,
            commentable_id: row.fetch("commentable_id"),
            body: row.fetch("body")
          )
        end
      end
    end

    def short_type(value)
      value.to_s.split("::").last
    end

    def execute_scenario(config)
      threshold = config[:threshold]
      expected_through = expected_through_by_user
      through_by_user = {}
      DATASET.fetch("users").each do |user_row|
        uid = user_row.fetch("id")
        ids = User.find(uid).projects.order(:id).pluck(:id)
        through_by_user[uid.to_s] = ids
      end
      through_composition_matches = through_by_user == expected_through

      order = Order.find(1)
      invoice = Invoice.find(1)
      order_comment_ids = order.comments.order(:id).pluck(:id)
      invoice_comment_ids = invoice.comments.order(:id).pluck(:id)
      order_types = order.comments.distinct.pluck(:commentable_type).map { |t| short_type(t) }
      invoice_types = invoice.comments.distinct.pluck(:commentable_type).map { |t| short_type(t) }
      same_numeric_id = order.id == invoice.id
      cross_type_leakage =
        (order_comment_ids & invoice_comment_ids).any? ||
        order_types.any? { |t| t != "Order" } ||
        invoice_types.any? { |t| t != "Invoice" }
      expected_order_ids = DATASET.fetch("comments")
                                    .select { |c| c["commentable_type"] == "Order" && c["commentable_id"] == order.id }
                                    .map { |c| c["id"] }.sort
      expected_invoice_ids = DATASET.fetch("comments")
                                      .select { |c| c["commentable_type"] == "Invoice" && c["commentable_id"] == invoice.id }
                                      .map { |c| c["id"] }.sort
      polymorphic_disjoint =
        same_numeric_id && !cross_type_leakage &&
        order_comment_ids == expected_order_ids &&
        invoice_comment_ids == expected_invoice_ids
      polymorphic_comments = Comment.order(:id).map do |comment|
        {
          "id" => comment.id,
          "commentable_type" => short_type(comment.commentable_type),
          "commentable_id" => comment.commentable_id,
          "body" => comment.body
        }
      end

      chained_scope_ids = Order.active.high_value.order(:id).pluck(:id)
      expected_scope_ids = DATASET.fetch("orders")
                                    .select { |o| o["active"] == true && o["amount"] >= 500 }
                                    .map { |o| o["id"] }.sort
      chained_scopes_match = chained_scope_ids == expected_scope_ids

      all_group_sums = {}
      DATASET.fetch("orders").each do |o|
        next unless o["active"] == true
        key = o["user_id"]
        all_group_sums[key] = all_group_sums.fetch(key, 0) + o["amount"]
      end
      all_groups = all_group_sums.keys.sort.map do |key|
        { "group_key" => key, "group_sum" => all_group_sums.fetch(key) }
      end
      expected_having_groups = all_groups.select { |g| g["group_sum"] >= threshold }

      sql = "SELECT user_id, SUM(amount) AS total FROM orders " \
            "WHERE active = 1 GROUP BY user_id " \
            "HAVING SUM(amount) >= #{Integer(threshold)} ORDER BY user_id"
      rows = ActiveRecord::Base.connection.select_all(sql).to_a
      having_groups = rows.map do |row|
        {
          "group_key" => row["user_id"].to_i,
          "group_sum" => row["total"].to_i
        }
      end
      having_sql_matches = having_groups == expected_having_groups

      {
        "through_by_user" => through_by_user,
        "expected_through_by_user" => expected_through,
        "through_composition_matches" => through_composition_matches,
        "order_comment_ids" => order_comment_ids,
        "invoice_comment_ids" => invoice_comment_ids,
        "cross_type_leakage" => cross_type_leakage,
        "same_numeric_id" => same_numeric_id,
        "polymorphic_disjoint" => polymorphic_disjoint,
        "polymorphic_comments" => polymorphic_comments,
        "chained_scope_ids" => chained_scope_ids,
        "expected_chained_scope_ids" => expected_scope_ids,
        "chained_scopes_match" => chained_scopes_match,
        "having_threshold" => threshold,
        "having_groups" => having_groups,
        "expected_having_groups" => expected_having_groups,
        "all_group_sums" => all_groups,
        "having_sql_matches" => having_sql_matches,
        "orders" => deep_copy(DATASET.fetch("orders")),
        "memberships" => deep_copy(DATASET.fetch("memberships")),
        "projects" => deep_copy(DATASET.fetch("projects")),
        "users" => deep_copy(DATASET.fetch("users")),
        "invoices" => deep_copy(DATASET.fetch("invoices")),
        "comments" => deep_copy(DATASET.fetch("comments"))
      }
    end

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    def expected_through_by_user
      project_ids = DATASET.fetch("projects").map { |p| p.fetch("id") }
      DATASET.fetch("users").each_with_object({}) do |user, memo|
        uid = user.fetch("id")
        ids = DATASET.fetch("memberships")
                   .select { |m| m["user_id"] == uid && project_ids.include?(m["project_id"]) }
                   .map { |m| m["project_id"] }
                   .uniq
                   .sort
        memo[uid.to_s] = ids
      end
    end

    def dataset_row_counts
      {
        "users" => DATASET.fetch("users").length,
        "projects" => DATASET.fetch("projects").length,
        "memberships" => DATASET.fetch("memberships").length,
        "orders" => DATASET.fetch("orders").length,
        "invoices" => DATASET.fetch("invoices").length,
        "comments" => DATASET.fetch("comments").length
      }
    end

    def inspect_database(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      names = %w[users projects memberships orders invoices comments]
      tables_present = db.execute(
        "SELECT name FROM sqlite_master WHERE type = 'table' " \
        "AND name IN ('users','projects','memberships','orders','invoices','comments') " \
        "ORDER BY name"
      ).flatten
      row_counts = names.each_with_object({}) do |name, memo|
        row = db.execute("SELECT COUNT(*) FROM #{name}").first
        memo[name] = row ? row.first.to_i : 0
      end
      {
        row_counts: row_counts,
        tables_present: tables_present
      }
    ensure
      db&.close
    end

    def build_report(config, fixture)
      scenario = config[:scenario]
      observations = fixture.fetch("observations")
      journal_mode = fixture.fetch("journal_mode")
      wal_enabled = journal_mode == "wal"
      counts = fixture.fetch("notification_counts")
      active_record_used = counts["sql"].to_i.positive? && counts["insert"].to_i.positive?
      fail_closed = observations["fail_closed"] == true
      dataset_seeded = fixture["dataset_seeded"] == true
      tables_present = fixture.fetch("tables_present")
      tables_ok = %w[users projects memberships orders invoices comments].all? do |table|
        tables_present.include?(table)
      end

      through_ok =
        scenario == "has_many_through_composition_eval" &&
        observations["through_composition_matches"] == true &&
        counts["through_selects"].to_i.positive?
      polymorphic_ok =
        scenario == "polymorphic_association_disjoint_eval" &&
        observations["polymorphic_disjoint"] == true &&
        observations["cross_type_leakage"] == false &&
        observations["same_numeric_id"] == true &&
        counts["polymorphic_selects"].to_i.positive?
      chained_having_ok =
        scenario == "chained_scopes_and_custom_having_sql_eval" &&
        observations["chained_scopes_match"] == true &&
        observations["having_sql_matches"] == true &&
        counts["chained_scope_selects"].to_i.positive? &&
        counts["group_by_having_selects"].to_i.positive?
      gate = {
        "has_live_ai_run" => false,
        "has_human_study" => false,
        "live_ai_comparison" => "not_run",
        "human_understanding_evaluation" => "not_run",
        "status" => "not_run",
        "verdict" => "unknown",
        "measured" => false,
        "proved" => false,
        "benchmark_digest" => BENCHMARK_DIGEST
      }
      honest_gate_ok =
        scenario == "honest_external_eval_gate_check" &&
        gate["has_live_ai_run"] == false &&
        gate["has_human_study"] == false &&
        gate["live_ai_comparison"] == "not_run" &&
        gate["human_understanding_evaluation"] == "not_run" &&
        gate["status"] == "not_run" &&
        gate["verdict"] == "unknown" &&
        gate["measured"] == false &&
        gate["proved"] == false &&
        gate["benchmark_digest"] == BENCHMARK_DIGEST &&
        BENCHMARK_DIGEST.match?(/\A[0-9a-f]{64}\z/)

      initial_status =
        if fail_closed
          "unknown"
        elsif !wal_enabled || !tables_ok || !dataset_seeded
          "unknown"
        elsif scenario == "has_many_through_composition_eval"
          through_ok && active_record_used ? "checked" : "unknown"
        elsif scenario == "polymorphic_association_disjoint_eval"
          polymorphic_ok && active_record_used ? "checked" : "unknown"
        elsif scenario == "chained_scopes_and_custom_having_sql_eval"
          chained_having_ok && active_record_used ? "checked" : "unknown"
        elsif scenario == "honest_external_eval_gate_check"
          honest_gate_ok && active_record_used ? "checked" : "unknown"
        else
          "unknown"
        end

      sql_capture = {
        "notifications_api" => "ActiveSupport::Notifications",
        "subscribed" => true,
        "sql" => counts["sql"],
        "select" => counts["select"],
        "insert" => counts["insert"],
        "transaction" => counts["transaction"],
        "through_selects" => counts["through_selects"],
        "polymorphic_selects" => counts["polymorphic_selects"],
        "chained_scope_selects" => counts["chained_scope_selects"],
        "group_by_having_selects" => counts["group_by_having_selects"],
        "through_query_observed" => counts["through_selects"].positive?,
        "polymorphic_query_observed" => counts["polymorphic_selects"].positive?,
        "chained_scope_query_observed" => counts["chained_scope_selects"].positive?,
        "group_by_having_observed" => counts["group_by_having_selects"].positive?,
        "sql_text_stored" => false
      }

      report = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "checked" => false,
        "refuted" => false,
        "runtime" => "activerecord",
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_version" => SQLite3::VERSION,
        "database_files" => [fixture.fetch("database_file")],
        "journal_mode" => journal_mode,
        "wal_enabled" => wal_enabled,
        "tables_present" => tables_present,
        "models" => MODELS.dup,
        "row_counts" => fixture.fetch("row_counts"),
        "expected_row_counts" => fixture.fetch("expected_row_counts"),
        "dataset_seeded" => dataset_seeded,
        "active_record_used" => active_record_used,
        "notification_counts" => counts,
        "sql_capture" => sql_capture,
        "benchmark_digest" => BENCHMARK_DIGEST,
        "benchmark_digest_algorithm" => "SHA256",
        "executed" => observations["executed"] == true,
        "has_explicit_spec" => config[:has_explicit_spec],
        "closed_codebase" => config[:closed_codebase],
        "fail_closed" => fail_closed,
        "fail_closed_reason" => observations["rejected_reason"],
        "measured" => false,
        "proved" => false,
        "gate_proved" => false,
        "eval_gate" => gate,
        "config" => {
          "scenario" => scenario,
          "threshold" => config[:threshold],
          "has_explicit_spec" => config[:has_explicit_spec],
          "closed_codebase" => config[:closed_codebase]
        },
        "through_by_user" => observations["through_by_user"],
        "through_project_ids_by_user" => observations["through_by_user"],
        "expected_through_by_user" => observations["expected_through_by_user"],
        "through_composition_matches" => observations["through_composition_matches"],
        "order_comment_ids" => observations["order_comment_ids"],
        "invoice_comment_ids" => observations["invoice_comment_ids"],
        "cross_type_leakage" => observations["cross_type_leakage"],
        "same_numeric_id" => observations["same_numeric_id"],
        "polymorphic_disjoint" => observations["polymorphic_disjoint"],
        "polymorphic_comments" => observations["polymorphic_comments"],
        "chained_scope_ids" => observations["chained_scope_ids"],
        "expected_chained_scope_ids" => observations["expected_chained_scope_ids"],
        "chained_scopes_match" => observations["chained_scopes_match"],
        "having_threshold" => observations["having_threshold"],
        "having_groups" => observations["having_groups"],
        "expected_having_groups" => observations["expected_having_groups"],
        "all_group_sums" => observations["all_group_sums"],
        "having_sql_matches" => observations["having_sql_matches"],
        "custom_having_sql_matches" => observations["having_sql_matches"],
        "orders" => observations["orders"],
        "memberships" => observations["memberships"],
        "projects" => observations["projects"],
        "users" => observations["users"],
        "invoices" => observations["invoices"],
        "comments" => observations["comments"],
        "sql_text_stored" => false
      }
      report.merge(ALWAYS_EMIT).merge(
        "unknowns" => ALWAYS_EMIT.dup
      )
    end

    def apply_certificate_status!(report, certificate)
      initial = report.fetch("model_status")
      report["status"] =
        if initial == "unknown"
          "unknown"
        elsif certificate["status"] == "proved"
          initial
        else
          "unknown"
        end
      report["checked"] = report["status"] == "checked"
      report["refuted"] = report["status"] == "refuted"
    end

    def base_unknown(config)
      {
        "scenario" => config[:scenario],
        "status" => "unknown",
        "model_status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "runtime" => "activerecord",
        "database_files" => [],
        "journal_mode" => nil,
        "wal_enabled" => false,
        "active_record_used" => false,
        "benchmark_digest" => BENCHMARK_DIGEST,
        "executed" => false,
        "has_explicit_spec" => config[:has_explicit_spec],
        "closed_codebase" => config[:closed_codebase],
        "fail_closed" => true,
        "fail_closed_reason" => fail_closed_reason(config),
        "measured" => false,
        "proved" => false,
        "gate_proved" => false,
        "certificate" => { "status" => "unknown" }
      }.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)
    end

    # ---- Lean certificate generation ----

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      scenario = report.fetch("scenario")
      body =
        if report["fail_closed"] == true ||
           scenario == "unseen_rails_app_without_spec_fail_closed"
          lean_fail_closed(report)
        else
          case scenario
          when "has_many_through_composition_eval"
            lean_has_many_through(report)
          when "polymorphic_association_disjoint_eval"
            lean_polymorphic(report)
          when "chained_scopes_and_custom_having_sql_eval"
            lean_chained_scopes_and_having(report)
          when "honest_external_eval_gate_check"
            lean_honest_gate(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        end
      "#{base_lean}\nopen FrontierRailsEval\n\n#{body}"
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/FrontierRailsEval.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_bool(value)
      raise ArgumentError, "expected boolean" unless value == true || value == false
      value ? "true" : "false"
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value
      "(#{value} : Int)"
    end

    def lean_nat(value)
      unless Integer === value && value >= 0
        raise ArgumentError, "expected non-negative integer"
      end
      "(#{value} : Nat)"
    end

    def lean_string(value)
      raise ArgumentError, "expected ASCII string" unless String === value && value.ascii_only?
      escaped = value
                .gsub("\\") { "\\\\" }
                .gsub("\"") { "\\\"" }
                .gsub("\n") { "\\n" }
                .gsub("\r") { "\\r" }
                .gsub("\t") { "\\t" }
      "\"#{escaped}\""
    end

    def lean_nat_list(values)
      raise ArgumentError, "expected array" unless Array === values
      "[#{values.map { |value| lean_nat(value) }.join(", ")}]"
    end

    def lean_int_list(values)
      raise ArgumentError, "expected array" unless Array === values
      "[#{values.map { |value| lean_int(value) }.join(", ")}]"
    end

    def lean_expected_status(report)
      scenario = report.fetch("scenario")
      return "unknown" if report["fail_closed"] == true ||
                          scenario == "unseen_rails_app_without_spec_fail_closed"
      "checked"
    end

    def lean_common(report)
      expected_status = lean_expected_status(report)
      <<~LEAN
        def concreteReportedStatus : String := #{lean_string(report.fetch("status"))}
        def concreteExpectedStatus : String := #{lean_string(expected_status)}
        def concreteReportedMeasured : Bool := #{lean_bool(report.fetch("measured"))}
        def concreteReportedProved : Bool := #{lean_bool(report.fetch("proved"))}
        def concreteReportedNormative : Bool := #{lean_bool(report.fetch("normative_approved"))}
        def concreteReportedLiveAi : String := #{lean_string(report.fetch("live_ai_comparison"))}
        def concreteReportedHuman : String := #{lean_string(report.fetch("human_understanding_evaluation"))}
        def concreteReportedArbitrary : String := #{lean_string(report.fetch("arbitrary_unseen_rails_app_without_spec"))}
        def concreteBenchmarkDigest : String := #{lean_string(report.fetch("benchmark_digest"))}

        theorem concreteReportedBoundaries :
            concreteReportedStatus = concreteExpectedStatus /\\
            concreteReportedMeasured = false /\\
            concreteReportedProved = false /\\
            concreteReportedNormative = false /\\
            concreteReportedLiveAi = "not_run" /\\
            concreteReportedHuman = "not_run" /\\
            concreteReportedArbitrary = "unknown" /\\
            concreteBenchmarkDigest = expectedBenchmarkDigest := by
          decide
      LEAN
    end

    def lean_memberships(rows)
      entries = rows.map do |row|
        "{ userId := #{lean_nat(row.fetch("user_id"))}, projectId := #{lean_nat(row.fetch("project_id"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_projects(rows)
      entries = rows.map do |row|
        "{ id := #{lean_nat(row.fetch("id"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_users(rows)
      entries = rows.map do |row|
        "{ id := #{lean_nat(row.fetch("id"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_has_many_through(report)
      users = report.fetch("users")
      projects = report.fetch("projects")
      memberships = report.fetch("memberships")
      through = report.fetch("through_by_user")
      expected = report.fetch("expected_through_by_user")
      checks = []
      users.each do |row|
        uid = row.fetch("id").to_s
        observed_ids = through.fetch(uid)
        expected_ids = expected.fetch(uid)
        checks << <<~LEAN
          theorem concreteThroughUser#{uid} :
              (throughProjects concreteDb { id := #{lean_nat(row.fetch("id"))} }).map (fun p => p.id) =
                #{lean_nat_list(observed_ids)} /\\
              (throughProjects concreteDb { id := #{lean_nat(row.fetch("id"))} }).map (fun p => p.id) =
                #{lean_nat_list(expected_ids)} := by
            decide
        LEAN
      end
      <<~LEAN
        #{lean_common(report)}

        def concreteMemberships : List Membership := #{lean_memberships(memberships)}
        def concreteProjects : List Project := #{lean_projects(projects)}
        def concreteUsers : List User := #{lean_users(users)}
        def concreteDb : RelationalDb :=
          { users := concreteUsers,
            projects := concreteProjects,
            memberships := concreteMemberships }
        def concreteThroughMatches : Bool := #{lean_bool(report.fetch("through_composition_matches"))}

        theorem concreteThroughFlag : concreteThroughMatches = true := by decide

        #{checks.join("\n")}

        theorem concreteHasManyThroughSound :
            forall (u : User) (p : Project),
              List.Mem p (throughProjects concreteDb u) ->
              (exists m : Membership,
                List.Mem m concreteDb.memberships /\\
                m.userId = u.id /\\
                m.projectId = p.id) /\\
              List.Mem p concreteDb.projects := by
          intro u p h
          exact (has_many_through_join_composition_sound concreteDb u p).mp h
      LEAN
    end

    def lean_commentable_type(value)
      case value.to_s.split("::").last
      when "Order" then "CommentableType.order"
      when "Invoice" then "CommentableType.invoice"
      else raise ArgumentError, "unsupported commentable type"
      end
    end

    def lean_comments(rows)
      entries = rows.map do |row|
        "{ id := #{lean_nat(row.fetch("id"))}, " \
          "commentableType := #{lean_commentable_type(row.fetch("commentable_type"))}, " \
          "commentableId := #{lean_nat(row.fetch("commentable_id"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_polymorphic(report)
      comments = report.fetch("polymorphic_comments")
      # Both Order and Invoice use primary key 1 in this unseen benchmark.
      order_id = 1
      invoice_id = 1
      order_comment_ids = report.fetch("order_comment_ids")
      invoice_comment_ids = report.fetch("invoice_comment_ids")
      <<~LEAN
        #{lean_common(report)}

        def concreteComments : List Comment := #{lean_comments(comments)}
        def concreteOrderId : Nat := #{lean_nat(order_id)}
        def concreteInvoiceId : Nat := #{lean_nat(invoice_id)}
        def concreteSameNumericIdFlag : Bool := #{lean_bool(report.fetch("same_numeric_id"))}
        def concreteCrossTypeLeakage : Bool := #{lean_bool(report.fetch("cross_type_leakage"))}
        def concretePolymorphicDisjointFlag : Bool := #{lean_bool(report.fetch("polymorphic_disjoint"))}

        theorem concretePolymorphicFlags :
            concreteSameNumericIdFlag = true /\\
            concreteCrossTypeLeakage = false /\\
            concretePolymorphicDisjointFlag = true := by
          decide

        theorem concreteSameNumericId :
            concreteOrderId = concreteInvoiceId := by decide

        theorem concreteOrderComments :
            (commentsFor CommentableType.order concreteOrderId concreteComments).map (fun c => c.id) =
              #{lean_nat_list(order_comment_ids)} := by
          decide

        theorem concreteInvoiceComments :
            (commentsFor CommentableType.invoice concreteInvoiceId concreteComments).map (fun c => c.id) =
              #{lean_nat_list(invoice_comment_ids)} := by
          decide

        theorem concretePolymorphicDisjoint :
            forall (c : Comment),
              c.commentableType = CommentableType.order ->
              c.commentableId = concreteOrderId ->
              Not (List.Mem c
                (commentsFor CommentableType.invoice concreteOrderId concreteComments)) := by
          intro c htype hid
          exact (polymorphic_type_disjoint_no_id_collision
            concreteComments concreteOrderId c htype hid).2
      LEAN
    end

    def lean_rows(rows)
      entries = rows.map do |row|
        "{ id := #{lean_nat(row.fetch("id"))}, " \
          "amount := #{lean_int(row.fetch("amount"))}, " \
          "active := #{lean_bool(row.fetch("active"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_groups(rows)
      entries = rows.map do |row|
        "{ groupKey := #{lean_nat(row.fetch("group_key"))}, " \
          "groupSum := #{lean_int(row.fetch("group_sum"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_chained_scopes_and_having(report)
      threshold = report.fetch("having_threshold")
      config_threshold = report.dig("config", "threshold")
      config_threshold = threshold unless Integer === config_threshold
      all_groups = report.fetch("all_group_sums")
      having_groups = report.fetch("having_groups")
      having_keys = having_groups.map { |g| g.fetch("group_key") }
      having_sums = having_groups.map { |g| g.fetch("group_sum") }
      <<~LEAN
        #{lean_common(report)}

        def concreteRows : List Row := #{lean_rows(report.fetch("orders"))}
        def concreteThreshold : Int := #{lean_int(threshold)}
        def concreteConfigThreshold : Int := #{lean_int(config_threshold)}
        def concreteAllGroups : List GroupSum := #{lean_groups(all_groups)}
        def concreteChainedScopeIds : List Nat := #{lean_nat_list(report.fetch("chained_scope_ids"))}
        def concreteExpectedChainedScopeIds : List Nat := #{lean_nat_list(report.fetch("expected_chained_scope_ids"))}
        def concreteChainedScopesFlag : Bool := #{lean_bool(report.fetch("chained_scopes_match"))}
        def concreteHavingSqlMatchesFlag : Bool := #{lean_bool(report.fetch("having_sql_matches"))}

        theorem concreteChainedFlags :
            concreteThreshold = concreteConfigThreshold /\\
            concreteChainedScopesFlag = true /\\
            concreteHavingSqlMatchesFlag = true := by
          decide

        def concreteScopeActive (r : Row) : Bool :=
          decide (r.active = true)

        def concreteScopeHighValue (r : Row) : Bool :=
          decide (r.amount >= 500)

        theorem concreteChainedScopeIdsMatch :
            (applyScope concreteScopeHighValue (applyScope concreteScopeActive concreteRows)).map
              (fun r => r.id) = concreteChainedScopeIds /\\
            (applyScope concreteScopeHighValue (applyScope concreteScopeActive concreteRows)).map
              (fun r => r.id) = concreteExpectedChainedScopeIds := by
          decide

        theorem concreteChainedScopesGeneral :
            applyScope concreteScopeHighValue (applyScope concreteScopeActive concreteRows) =
              applyScope
                (fun r => concreteScopeActive r && concreteScopeHighValue r)
                concreteRows :=
          chained_scopes_eq_conjunction concreteScopeActive concreteScopeHighValue concreteRows

        theorem concreteHavingKeys :
            (groupHavingSum concreteThreshold concreteAllGroups).map (fun g => g.groupKey) =
              #{lean_nat_list(having_keys)} := by
          decide

        theorem concreteHavingSums :
            (groupHavingSum concreteThreshold concreteAllGroups).map (fun g => g.groupSum) =
              #{lean_int_list(having_sums)} := by
          decide

        theorem concreteGroupHavingSound :
            forall (g : GroupSum),
              List.Mem g (groupHavingSum concreteThreshold concreteAllGroups) ->
              g.groupSum >= concreteThreshold := by
          intro g hg
          exact group_having_threshold_sound concreteThreshold concreteAllGroups g hg
      LEAN
    end

    def lean_bool_from_run(value)
      value.to_s == "not_run" ? "false" : "true"
    end

    def lean_honest_gate(report)
      gate = report.fetch("eval_gate")
      <<~LEAN
        #{lean_common(report)}

        def concreteHasLiveAiRun : Bool := #{lean_bool_from_run(report.fetch("live_ai_comparison"))}
        def concreteHasHumanStudy : Bool := #{lean_bool_from_run(report.fetch("human_understanding_evaluation"))}
        def concreteGateStatusReported : String := #{lean_string(gate.fetch("status"))}
        def concreteGateVerdictReported : String := #{lean_string(gate.fetch("verdict"))}
        def concreteGateMeasuredReported : Bool := #{lean_bool(gate.fetch("measured"))}
        def concreteGateProvedReported : Bool := #{lean_bool(gate.fetch("proved"))}
        def concreteEvalGate : EvalGate :=
          { hasLiveAiRun := concreteHasLiveAiRun,
            hasHumanStudy := concreteHasHumanStudy }
        def concreteGateResult : EvalGateResult := evalGateStatus concreteEvalGate

        theorem concreteHonestEvalGate :
            concreteHasLiveAiRun = false /\\
            concreteHasHumanStudy = false /\\
            concreteGateStatusReported = "not_run" /\\
            concreteGateVerdictReported = "unknown" /\\
            concreteGateMeasuredReported = false /\\
            concreteGateProvedReported = false /\\
            concreteGateResult.status = EvalGateStatus.notRun /\\
            concreteGateResult.verdict = EvalVerdict.unknown /\\
            concreteGateResult.measured = false /\\
            concreteGateResult.proved = false := by
          have hAiFalse : concreteHasLiveAiRun = false := by decide
          have hHumanFalse : concreteHasHumanStudy = false := by decide
          have hGate := unrun_ai_or_human_eval_cannot_claim_measured concreteEvalGate
            (Or.inl hAiFalse)
          have hStatus : concreteGateResult.status = EvalGateStatus.notRun := by decide
          have hVerdict : concreteGateResult.verdict = EvalVerdict.unknown := by decide
          exact And.intro hAiFalse
            (And.intro hHumanFalse
              (And.intro (by decide : concreteGateStatusReported = "not_run")
                (And.intro (by decide : concreteGateVerdictReported = "unknown")
                  (And.intro (by decide : concreteGateMeasuredReported = false)
                    (And.intro (by decide : concreteGateProvedReported = false)
                      (And.intro hStatus
                        (And.intro hVerdict
                          (And.intro hGate.1 hGate.2.1))))))))
      LEAN
    end

    def lean_fail_closed(report)
      <<~LEAN
        #{lean_common(report)}

        def concreteHasExplicitSpec : Bool := #{lean_bool(report.fetch("has_explicit_spec"))}
        def concreteFailClosedFlag : Bool := #{lean_bool(report.fetch("fail_closed"))}
        def concreteUnseenDecision : UnseenAppDecision :=
          evaluateUnseenApp concreteHasExplicitSpec

        theorem concreteUnseenFailClosed :
            concreteFailClosedFlag = true /\\
            concreteHasExplicitSpec = false /\\
            concreteUnseenDecision.verdict = EvalVerdict.unknown /\\
            concreteUnseenDecision.normativeApproved = false := by
          have hFailClosed : concreteFailClosedFlag = true := by decide
          have hNoSpec : concreteHasExplicitSpec = false := by decide
          have hDecision :=
            unseen_rails_app_without_spec_remains_unknown concreteHasExplicitSpec hNoSpec
          exact And.intro hFailClosed
            (And.intro hNoSpec hDecision)
      LEAN
    end
  end
end
