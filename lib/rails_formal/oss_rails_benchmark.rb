# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "prism"
require_relative "gen_audit"

module RailsFormal
  # W208: Cleanroom OSS-architecture Rails 8 extraction and ActiveRecord replay
  # benchmark.
  #
  # Covers three independent MIT-compatible cleanroom Rails architectural
  # domains inspired by real-world OSS Rails applications:
  #   1. Discourse-pattern TrustLevelPolicy (User/Topic/Post + TL0->TL1
  #      monotonic promotion & daily post rate limit guard)
  #   2. Mastodon-pattern StatusVisibilityPolicy (Account/Follow/Status +
  #      4-tier visibility & suspended-account fail-closed access control)
  #   3. Redmine-pattern IssueWorkflowPolicy (Project/Membership/Issue/
  #      WorkflowTransition + role-gated status transitions)
  #
  # Extracts policy ASTs via live Prism 2.1.0, replays behaviors on live
  # ActiveRecord 8.0.5.2 + SQLite3 WAL with migrations, associations,
  # validations, and callbacks, and verifies Lean certificates through
  # RailsFormal::GenAudit.verify.
  module OssRailsBenchmark
    SCENARIOS = %w[
      discourse_trust_level_benchmark
      mastodon_status_visibility_benchmark
      redmine_issue_workflow_benchmark
      oss_policy_ambiguity_and_regression_witness
      unseen_oss_rails_app_without_spec_fail_closed
    ].freeze

    MODELS_BY_DOMAIN = {
      "discourse" => %w[DiscourseUser DiscourseTopic DiscoursePost],
      "mastodon" => %w[MastodonAccount MastodonFollow MastodonStatus],
      "redmine" => %w[RedmineProject RedmineMembership RedmineIssue RedmineWorkflowTransition]
    }.freeze

    ALL_TABLES = %w[
      discourse_users
      discourse_topics
      discourse_posts
      mastodon_accounts
      mastodon_follows
      mastodon_statuses
      redmine_projects
      redmine_memberships
      redmine_issues
      redmine_workflow_transitions
    ].freeze

    ALWAYS_EMIT = {
      "human_understanding_evaluation" => "not_run",
      "normative_approved" => false,
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown"
    }.freeze

    CLEANROOM_SOURCES = {
      "discourse_trust_level_policy" => <<~'RUBY',
        class TrustLevelPolicy
          TL1_TOPICS_ENTERED = 5
          TL1_POSTS_READ = 30
          TL1_TIME_READ_SEC = 600
          TL0_DAILY_POST_LIMIT = 3
          TL1_DAILY_POST_LIMIT = 20

          def eligible_for_tl1?(topics_entered:, posts_read:, time_read_sec:)
            topics_entered >= 5 && posts_read >= 30 && time_read_sec >= 600
          end

          def promoted_level(current_level:, topics_entered:, posts_read:, time_read_sec:)
            if current_level == 0 && eligible_for_tl1?(
              topics_entered: topics_entered,
              posts_read: posts_read,
              time_read_sec: time_read_sec
            )
              1
            else
              current_level
            end
          end

          def daily_post_limit(trust_level)
            trust_level == 0 ? 3 : 20
          end

          def can_create_post?(trust_level:, posts_today:)
            posts_today < daily_post_limit(trust_level)
          end
        end
      RUBY
      "discourse_trust_level_strict_candidate" => <<~'RUBY',
        class StrictTrustLevelPolicyCandidate
          def eligible_for_tl1?(topics_entered:, posts_read:, time_read_sec:)
            topics_entered > 5 && posts_read >= 30 && time_read_sec >= 600
          end
        end
      RUBY
      "mastodon_status_visibility_policy" => <<~'RUBY',
        class StatusVisibilityPolicy
          VISIBILITIES = %w[public unlisted private direct].freeze

          def can_view?(viewer_id:, viewer_suspended:, author_id:, author_suspended:, visibility:, follower:, mentioned:)
            return false if viewer_suspended || author_suspended
            return true if viewer_id == author_id

            case visibility
            when "public"
              true
            when "unlisted"
              true
            when "private"
              follower
            when "direct"
              mentioned
            else
              false
            end
          end
        end
      RUBY
      "mastodon_status_visibility_regressed" => <<~'RUBY',
        class RegressedStatusVisibilityPolicy
          VISIBILITIES = %w[public unlisted private direct].freeze

          def can_view?(viewer_id:, viewer_suspended:, author_id:, author_suspended:, visibility:, follower:, mentioned:)
            return true if viewer_id == author_id

            case visibility
            when "public"
              true
            when "unlisted"
              true
            when "private"
              follower
            when "direct"
              mentioned
            else
              false
            end
          end
        end
      RUBY
      "redmine_issue_workflow_policy" => <<~'RUBY'
        class IssueWorkflowPolicy
          STATUSES = %w[new in_progress resolved closed].freeze
          ROLES = %w[reporter developer manager].freeze

          def can_transition?(is_member:, role:, from_status:, to_status:, transitions:)
            return false unless is_member

            transitions.any? do |rule|
              rule[:role] == role && rule[:from_status] == from_status && rule[:to_status] == to_status
            end
          end
        end
      RUBY
    }.freeze

    DATASET = {
      "discourse_users" => [
        { "id" => 1, "username" => "alice", "trust_level" => 0, "topics_entered" => 4, "posts_read" => 30, "time_read_sec" => 600 },
        { "id" => 2, "username" => "bob",   "trust_level" => 0, "topics_entered" => 5, "posts_read" => 30, "time_read_sec" => 600 },
        { "id" => 3, "username" => "carol", "trust_level" => 2, "topics_entered" => 1, "posts_read" => 5,  "time_read_sec" => 120 }
      ],
      "mastodon_accounts" => [
        { "id" => 1, "username" => "alice", "suspended" => false },
        { "id" => 2, "username" => "bob",   "suspended" => false },
        { "id" => 3, "username" => "carol", "suspended" => false },
        { "id" => 4, "username" => "dave",  "suspended" => false },
        { "id" => 5, "username" => "eve",   "suspended" => true  },
        { "id" => 6, "username" => "frank", "suspended" => true  }
      ],
      "mastodon_follows" => [
        { "follower_id" => 2, "target_id" => 1, "accepted" => true },
        { "follower_id" => 4, "target_id" => 1, "accepted" => false }
      ],
      "mastodon_statuses" => [
        { "id" => 1, "author_id" => 1, "visibility" => "public",   "mentioned_ids" => [],  "body" => "hello public" },
        { "id" => 2, "author_id" => 1, "visibility" => "unlisted", "mentioned_ids" => [],  "body" => "quiet unlisted" },
        { "id" => 3, "author_id" => 1, "visibility" => "private",  "mentioned_ids" => [],  "body" => "followers only" },
        { "id" => 4, "author_id" => 1, "visibility" => "direct",   "mentioned_ids" => [3], "body" => "direct to carol" },
        { "id" => 5, "author_id" => 6, "visibility" => "public",   "mentioned_ids" => [],  "body" => "suspended author post" }
      ],
      "redmine_workflow_transitions" => [
        { "role" => "reporter",  "from_status" => "new",         "to_status" => "in_progress" },
        { "role" => "reporter",  "from_status" => "resolved",    "to_status" => "in_progress" },
        { "role" => "developer", "from_status" => "new",         "to_status" => "in_progress" },
        { "role" => "developer", "from_status" => "in_progress", "to_status" => "resolved" },
        { "role" => "developer", "from_status" => "resolved",    "to_status" => "in_progress" },
        { "role" => "manager",   "from_status" => "new",         "to_status" => "in_progress" },
        { "role" => "manager",   "from_status" => "in_progress", "to_status" => "resolved" },
        { "role" => "manager",   "from_status" => "resolved",    "to_status" => "closed" },
        { "role" => "manager",   "from_status" => "resolved",    "to_status" => "in_progress" },
        { "role" => "manager",   "from_status" => "closed",      "to_status" => "in_progress" }
      ]
    }.freeze

    BENCHMARK_DIGEST = Digest::SHA256.hexdigest(
      JSON.generate("sources" => CLEANROOM_SOURCES, "dataset" => DATASET)
    ).freeze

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
      certificate = GenAudit.verify(dir, "oss_rails_benchmark.lean", lean(report))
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

      default_explicit = scenario != "unseen_oss_rails_app_without_spec_fail_closed"
      has_explicit_spec = boolean_option(spec, "has_explicit_spec", default_explicit)
      has_explicit_spec = false if scenario == "unseen_oss_rails_app_without_spec_fail_closed"
      closed_codebase = boolean_option(spec, "closed_codebase", true)

      {
        scenario: scenario,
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

    # ---- Live Prism 2.1.0 AST extraction ----

    def extract_policy_ast(name, source)
      parsed = Prism.parse(source)
      classes = []
      methods = []
      comparisons = []
      when_literals = []
      and_count = 0
      or_count = 0
      has_suspension_guard = false
      has_membership_guard = false

      walk = lambda do |node|
        return unless node
        case node
        when Prism::ClassNode
          classes << node.constant_path.slice
        when Prism::DefNode
          methods << node.name.to_s
        when Prism::AndNode
          and_count += 1
        when Prism::OrNode
          or_count += 1
        when Prism::CallNode
          op = node.name.to_s
          if %w[>= > <= < == !=].include?(op) &&
             node.receiver.is_a?(Prism::LocalVariableReadNode) &&
             node.arguments && node.arguments.arguments.size == 1 &&
             node.arguments.arguments.first.is_a?(Prism::IntegerNode)
            comparisons << {
              "lhs" => node.receiver.name.to_s,
              "op" => op,
              "rhs" => node.arguments.arguments.first.value
            }
          end
        when Prism::WhenNode
          node.conditions.each do |cond|
            when_literals << cond.unescaped if cond.is_a?(Prism::StringNode)
          end
        when Prism::IfNode
          if returns_false_node?(node.statements) && or_checks_suspended?(node.predicate)
            has_suspension_guard = true
          end
        when Prism::UnlessNode
          if returns_false_node?(node.statements) &&
             node.predicate.is_a?(Prism::LocalVariableReadNode) &&
             node.predicate.name.to_s == "is_member"
            has_membership_guard = true
          end
        end
        node.compact_child_nodes.each { |child| walk.call(child) }
      end

      walk.call(parsed.value)

      {
        "source_key" => name,
        "prism_version" => Prism::VERSION,
        "parse_success" => parsed.success?,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "classes" => classes,
        "methods" => methods,
        "comparisons" => comparisons,
        "logical_and_count" => and_count,
        "logical_or_count" => or_count,
        "case_when_literals" => when_literals,
        "has_suspension_guard" => has_suspension_guard,
        "has_membership_guard" => has_membership_guard
      }
    end

    def returns_false_node?(statements)
      return false unless statements.is_a?(Prism::StatementsNode)
      statements.body.any? do |stmt|
        stmt.is_a?(Prism::ReturnNode) &&
          stmt.arguments &&
          stmt.arguments.arguments.size == 1 &&
          stmt.arguments.arguments.first.is_a?(Prism::FalseNode)
      end
    end

    def or_checks_suspended?(predicate)
      return false unless predicate.is_a?(Prism::OrNode)
      names = [predicate.left, predicate.right].filter_map do |side|
        side.name.to_s if side.is_a?(Prism::LocalVariableReadNode)
      end
      names.sort == %w[author_suspended viewer_suspended]
    end

    # ---- Live Rails 8.0.5.2 ActiveRecord + SQLite3 WAL models ----

    def ensure_models
      unless const_defined?(:DiscourseUser, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "discourse_users"
          has_many :topics,
                   class_name: "RailsFormal::OssRailsBenchmark::DiscourseTopic",
                   foreign_key: :user_id
          has_many :posts,
                   class_name: "RailsFormal::OssRailsBenchmark::DiscoursePost",
                   foreign_key: :user_id
          validates :username, presence: true, uniqueness: true
          validates :trust_level, numericality: { only_integer: true, greater_than_or_equal_to: 0 }
          validates :topics_entered, :posts_read, :time_read_sec,
                    numericality: { only_integer: true, greater_than_or_equal_to: 0 }
          before_save :promote_trust_level_monotonically

          def eligible_for_tl1?
            topics_entered >= 5 && posts_read >= 30 && time_read_sec >= 600
          end

          def daily_post_limit
            trust_level == 0 ? 3 : 20
          end

          def promote_trust_level_monotonically
            if trust_level == 0 && eligible_for_tl1?
              self.trust_level = 1
            end
          end
        end
        const_set(:DiscourseUser, klass)
      end

      unless const_defined?(:DiscourseTopic, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "discourse_topics"
          belongs_to :user,
                     class_name: "RailsFormal::OssRailsBenchmark::DiscourseUser",
                     foreign_key: :user_id
          has_many :posts,
                   class_name: "RailsFormal::OssRailsBenchmark::DiscoursePost",
                   foreign_key: :topic_id
          validates :title, presence: true
        end
        const_set(:DiscourseTopic, klass)
      end

      unless const_defined?(:DiscoursePost, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "discourse_posts"
          belongs_to :user,
                     class_name: "RailsFormal::OssRailsBenchmark::DiscourseUser",
                     foreign_key: :user_id
          belongs_to :topic,
                     class_name: "RailsFormal::OssRailsBenchmark::DiscourseTopic",
                     foreign_key: :topic_id
          validates :body, presence: true
          validate :enforce_daily_post_rate_limit, on: :create

          def enforce_daily_post_rate_limit
            return unless user
            existing_today = self.class.where(user_id: user.id).count
            if existing_today >= user.daily_post_limit
              errors.add(:base, "daily_post_rate_limit_exceeded")
            end
          end
        end
        const_set(:DiscoursePost, klass)
      end

      unless const_defined?(:MastodonAccount, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "mastodon_accounts"
          has_many :statuses,
                   class_name: "RailsFormal::OssRailsBenchmark::MastodonStatus",
                   foreign_key: :author_id
          has_many :active_follows,
                   class_name: "RailsFormal::OssRailsBenchmark::MastodonFollow",
                   foreign_key: :follower_id
          has_many :passive_follows,
                   class_name: "RailsFormal::OssRailsBenchmark::MastodonFollow",
                   foreign_key: :target_id
          validates :username, presence: true, uniqueness: true
        end
        const_set(:MastodonAccount, klass)
      end

      unless const_defined?(:MastodonFollow, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "mastodon_follows"
          belongs_to :follower,
                     class_name: "RailsFormal::OssRailsBenchmark::MastodonAccount",
                     foreign_key: :follower_id
          belongs_to :target,
                     class_name: "RailsFormal::OssRailsBenchmark::MastodonAccount",
                     foreign_key: :target_id
        end
        const_set(:MastodonFollow, klass)
      end

      unless const_defined?(:MastodonStatus, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "mastodon_statuses"
          belongs_to :author,
                     class_name: "RailsFormal::OssRailsBenchmark::MastodonAccount",
                     foreign_key: :author_id
          validates :body, presence: true
          validates :visibility, inclusion: { in: %w[public unlisted private direct] }
          before_validation :normalize_mentioned_ids

          def normalize_mentioned_ids
            self.mentioned_ids_json = "[]" if mentioned_ids_json.nil? || mentioned_ids_json.empty?
          end

          def mentioned_ids
            JSON.parse(mentioned_ids_json)
          end

          def viewable_by?(viewer)
            return false if viewer.suspended? || author.suspended?
            return true if viewer.id == author_id

            case visibility
            when "public", "unlisted"
              true
            when "private"
              RailsFormal::OssRailsBenchmark::MastodonFollow.exists?(
                follower_id: viewer.id,
                target_id: author_id,
                accepted: true
              )
            when "direct"
              mentioned_ids.include?(viewer.id)
            else
              false
            end
          end

          def regressed_viewable_by?(viewer)
            return true if viewer.id == author_id

            case visibility
            when "public", "unlisted"
              true
            when "private"
              RailsFormal::OssRailsBenchmark::MastodonFollow.exists?(
                follower_id: viewer.id,
                target_id: author_id,
                accepted: true
              )
            when "direct"
              mentioned_ids.include?(viewer.id)
            else
              false
            end
          end
        end
        const_set(:MastodonStatus, klass)
      end

      unless const_defined?(:RedmineProject, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "redmine_projects"
          has_many :memberships,
                   class_name: "RailsFormal::OssRailsBenchmark::RedmineMembership",
                   foreign_key: :project_id
          has_many :issues,
                   class_name: "RailsFormal::OssRailsBenchmark::RedmineIssue",
                   foreign_key: :project_id
          validates :identifier, presence: true, uniqueness: true
        end
        const_set(:RedmineProject, klass)
      end

      unless const_defined?(:RedmineMembership, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "redmine_memberships"
          belongs_to :project,
                     class_name: "RailsFormal::OssRailsBenchmark::RedmineProject",
                     foreign_key: :project_id
          validates :role, inclusion: { in: %w[reporter developer manager] }
        end
        const_set(:RedmineMembership, klass)
      end

      unless const_defined?(:RedmineWorkflowTransition, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "redmine_workflow_transitions"
          validates :role, inclusion: { in: %w[reporter developer manager] }
          validates :from_status, :to_status,
                    inclusion: { in: %w[new in_progress resolved closed] }
        end
        const_set(:RedmineWorkflowTransition, klass)
      end

      unless const_defined?(:RedmineIssue, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "redmine_issues"
          belongs_to :project,
                     class_name: "RailsFormal::OssRailsBenchmark::RedmineProject",
                     foreign_key: :project_id
          attr_accessor :actor_user_id

          validates :subject, presence: true
          validates :status, inclusion: { in: %w[new in_progress resolved closed] }
          before_validation :assign_default_status, on: :create
          validate :enforce_workflow_transition_guard, on: :update

          def assign_default_status
            self.status = "new" if status.nil? || status.empty?
          end

          def enforce_workflow_transition_guard
            return unless will_save_change_to_status?
            membership = RailsFormal::OssRailsBenchmark::RedmineMembership.find_by(
              project_id: project_id,
              user_id: actor_user_id
            )
            unless membership
              errors.add(:status, "actor_not_project_member")
              return
            end
            allowed = RailsFormal::OssRailsBenchmark::RedmineWorkflowTransition.exists?(
              role: membership.role,
              from_status: status_in_database,
              to_status: status
            )
            unless allowed
              errors.add(:status, "workflow_transition_forbidden")
            end
          end
        end
        const_set(:RedmineIssue, klass)
      end
    end

    def model_classes
      [
        DiscourseUser, DiscourseTopic, DiscoursePost,
        MastodonAccount, MastodonFollow, MastodonStatus,
        RedmineProject, RedmineMembership, RedmineWorkflowTransition, RedmineIssue
      ]
    end

    def cleanup_db_files(paths)
      paths.each do |path|
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end
    end

    def prepare_database
      conn = ActiveRecord::Base.connection
      conn.execute("PRAGMA journal_mode = WAL")
      conn.execute("PRAGMA synchronous = NORMAL")
      conn.execute("PRAGMA foreign_keys = ON")

      conn.execute(<<~SQL)
        CREATE TABLE discourse_users (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          username TEXT NOT NULL UNIQUE,
          trust_level INTEGER NOT NULL DEFAULT 0 CHECK (trust_level >= 0),
          topics_entered INTEGER NOT NULL DEFAULT 0 CHECK (topics_entered >= 0),
          posts_read INTEGER NOT NULL DEFAULT 0 CHECK (posts_read >= 0),
          time_read_sec INTEGER NOT NULL DEFAULT 0 CHECK (time_read_sec >= 0)
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE discourse_topics (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          user_id INTEGER NOT NULL REFERENCES discourse_users(id),
          title TEXT NOT NULL
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE discourse_posts (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          user_id INTEGER NOT NULL REFERENCES discourse_users(id),
          topic_id INTEGER NOT NULL REFERENCES discourse_topics(id),
          body TEXT NOT NULL
        )
      SQL

      conn.execute(<<~SQL)
        CREATE TABLE mastodon_accounts (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          username TEXT NOT NULL UNIQUE,
          suspended INTEGER NOT NULL DEFAULT 0 CHECK (suspended IN (0, 1))
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE mastodon_follows (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          follower_id INTEGER NOT NULL REFERENCES mastodon_accounts(id),
          target_id INTEGER NOT NULL REFERENCES mastodon_accounts(id),
          accepted INTEGER NOT NULL DEFAULT 0 CHECK (accepted IN (0, 1))
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE mastodon_statuses (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          author_id INTEGER NOT NULL REFERENCES mastodon_accounts(id),
          visibility TEXT NOT NULL CHECK (visibility IN ('public', 'unlisted', 'private', 'direct')),
          mentioned_ids_json TEXT NOT NULL DEFAULT '[]',
          body TEXT NOT NULL
        )
      SQL

      conn.execute(<<~SQL)
        CREATE TABLE redmine_projects (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          identifier TEXT NOT NULL UNIQUE,
          name TEXT NOT NULL
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE redmine_memberships (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          project_id INTEGER NOT NULL REFERENCES redmine_projects(id),
          user_id INTEGER NOT NULL,
          role TEXT NOT NULL CHECK (role IN ('reporter', 'developer', 'manager'))
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE redmine_workflow_transitions (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          role TEXT NOT NULL CHECK (role IN ('reporter', 'developer', 'manager')),
          from_status TEXT NOT NULL CHECK (from_status IN ('new', 'in_progress', 'resolved', 'closed')),
          to_status TEXT NOT NULL CHECK (to_status IN ('new', 'in_progress', 'resolved', 'closed'))
        )
      SQL
      conn.execute(<<~SQL)
        CREATE TABLE redmine_issues (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          project_id INTEGER NOT NULL REFERENCES redmine_projects(id),
          subject TEXT NOT NULL,
          status TEXT NOT NULL DEFAULT 'new' CHECK (status IN ('new', 'in_progress', 'resolved', 'closed'))
        )
      SQL

      model_classes.each(&:reset_column_information)
      conn.select_value("PRAGMA journal_mode").to_s.downcase
    end

    def empty_counts
      {
        "sql" => 0,
        "select" => 0,
        "insert" => 0,
        "update" => 0,
        "transaction" => 0
      }
    end

    def capture_notifications
      counts = empty_counts
      callback = proc do |name, _start, _finish, _id, payload|
        case name
        when "sql.active_record"
          sql = payload[:sql].to_s
          counts["sql"] += 1
          counts["select"] += 1 if sql.match?(/\A\s*(?:SELECT|WITH)\b/i)
          counts["insert"] += 1 if sql.match?(/\A\s*INSERT\b/i)
          counts["update"] += 1 if sql.match?(/\A\s*UPDATE\b/i)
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

    def run_fixture(config, dir)
      require "active_record"
      require "active_support/notifications"
      require "sqlite3"

      ensure_models
      db_path = File.join(dir, "oss_rails_benchmark.sqlite3")
      cleanup_db_files([db_path])
      journal_mode = nil
      counts = empty_counts
      fail_closed =
        !config[:has_explicit_spec] || !config[:closed_codebase] ||
        config[:scenario] == "unseen_oss_rails_app_without_spec_fail_closed"

      observations = {}
      begin
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
        journal_mode = prepare_database
        if fail_closed
          observations = {
            "executed" => false,
            "fail_closed" => true,
            "rejected_reason" => fail_closed_reason(config),
            "ast_extractions" => {}
          }
        else
          result, counts = capture_notifications do
            execute_scenario(config[:scenario])
          end
          observations = result.merge(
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
      {
        "observations" => observations,
        "row_counts" => db_info[:row_counts],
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
        "unseen_oss_rails_app_without_spec"
      end
    end

    def inspect_database(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      tables_present = db.execute(
        "SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name"
      ).flatten
      row_counts = ALL_TABLES.each_with_object({}) do |name, memo|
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

    # ---- Scenario execution ----

    def execute_scenario(scenario)
      case scenario
      when "discourse_trust_level_benchmark"
        run_discourse_benchmark
      when "mastodon_status_visibility_benchmark"
        run_mastodon_benchmark
      when "redmine_issue_workflow_benchmark"
        run_redmine_benchmark
      when "oss_policy_ambiguity_and_regression_witness"
        run_ambiguity_and_regression_benchmark
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    def run_discourse_benchmark
      ast = extract_policy_ast(
        "discourse_trust_level_policy",
        CLEANROOM_SOURCES.fetch("discourse_trust_level_policy")
      )

      user_results = []
      topic = nil
      ActiveRecord::Base.transaction do
        DATASET.fetch("discourse_users").each do |row|
          u = DiscourseUser.create!(
            id: row["id"],
            username: row["username"],
            trust_level: row["trust_level"],
            topics_entered: row["topics_entered"],
            posts_read: row["posts_read"],
            time_read_sec: row["time_read_sec"]
          )
          topic ||= DiscourseTopic.create!(user: u, title: "Welcome to cleanroom Discourse")
          user_results << {
            "id" => u.id,
            "username" => u.username,
            "initial_level" => row["trust_level"],
            "topics_entered" => row["topics_entered"],
            "posts_read" => row["posts_read"],
            "time_read_sec" => row["time_read_sec"],
            "promoted_level" => u.reload.trust_level,
            "daily_post_limit" => u.daily_post_limit
          }
        end
      end

      alice = DiscourseUser.find(1)
      bob = DiscourseUser.find(2)

      alice_post_saves = (1..4).map do |idx|
        post = DiscoursePost.new(user: alice, topic: topic, body: "alice post #{idx}")
        post.save
      end
      bob_post_saves = (1..4).map do |idx|
        post = DiscoursePost.new(user: bob, topic: topic, body: "bob post #{idx}")
        post.save
      end

      alice_rate_limit_enforced =
        alice_post_saves == [true, true, true, false] &&
        DiscoursePost.where(user_id: alice.id).count == 3
      bob_tl1_allows_fourth_post =
        bob_post_saves == [true, true, true, true] &&
        DiscoursePost.where(user_id: bob.id).count == 4

      {
        "domain" => "discourse",
        "models_exercised" => MODELS_BY_DOMAIN.fetch("discourse"),
        "ast_extractions" => { "discourse_trust_level_policy" => ast },
        "discourse" => {
          "users" => user_results,
          "alice_post_saves" => alice_post_saves,
          "bob_post_saves" => bob_post_saves,
          "alice_rate_limit_enforced" => alice_rate_limit_enforced,
          "bob_tl1_allows_fourth_post" => bob_tl1_allows_fourth_post,
          "monotonic_no_demotion" => user_results.all? { |u| u["promoted_level"] >= u["initial_level"] }
        }
      }
    end

    def run_mastodon_benchmark
      ast = extract_policy_ast(
        "mastodon_status_visibility_policy",
        CLEANROOM_SOURCES.fetch("mastodon_status_visibility_policy")
      )

      ActiveRecord::Base.transaction do
        DATASET.fetch("mastodon_accounts").each do |row|
          MastodonAccount.create!(
            id: row["id"],
            username: row["username"],
            suspended: row["suspended"]
          )
        end
        DATASET.fetch("mastodon_follows").each do |row|
          MastodonFollow.create!(
            follower_id: row["follower_id"],
            target_id: row["target_id"],
            accepted: row["accepted"]
          )
        end
        DATASET.fetch("mastodon_statuses").each do |row|
          MastodonStatus.create!(
            id: row["id"],
            author_id: row["author_id"],
            visibility: row["visibility"],
            mentioned_ids_json: JSON.generate(row["mentioned_ids"]),
            body: row["body"]
          )
        end
      end

      checks_spec = [
        [1, 1], # author views own public
        [2, 1], # follower views public
        [4, 1], # stranger views public
        [5, 1], # suspended viewer denied public
        [1, 5], # active viewer denied suspended author's public
        [4, 2], # stranger views unlisted
        [5, 2], # suspended viewer denied unlisted
        [1, 3], # author views own private
        [2, 3], # accepted follower views private
        [3, 3], # non-follower denied private
        [4, 3], # unaccepted follower denied private
        [5, 3], # suspended viewer denied private
        [1, 4], # author views own direct
        [3, 4], # mentioned account views direct
        [2, 4], # unmentioned follower denied direct
        [4, 4], # unmentioned stranger denied direct
        [5, 4]  # suspended viewer denied direct
      ]

      checks = checks_spec.map do |viewer_id, status_id|
        viewer = MastodonAccount.find(viewer_id)
        status = MastodonStatus.includes(:author).find(status_id)
        {
          "viewer_id" => viewer.id,
          "viewer_suspended" => viewer.suspended?,
          "author_id" => status.author.id,
          "author_suspended" => status.author.suspended?,
          "status_id" => status.id,
          "visibility" => status.visibility,
          "mentioned_ids" => status.mentioned_ids,
          "allowed" => status.viewable_by?(viewer)
        }
      end

      invalid_visibility = MastodonStatus.new(
        author_id: 1,
        visibility: "secret_tier",
        body: "invalid tier"
      )
      invalid_visibility_rejected = !invalid_visibility.save

      suspended_fail_closed = checks
                              .select { |c| c["viewer_suspended"] || c["author_suspended"] }
                              .all? { |c| c["allowed"] == false }

      {
        "domain" => "mastodon",
        "models_exercised" => MODELS_BY_DOMAIN.fetch("mastodon"),
        "ast_extractions" => { "mastodon_status_visibility_policy" => ast },
        "mastodon" => {
          "follows" => DATASET.fetch("mastodon_follows"),
          "visibility_checks" => checks,
          "suspended_fail_closed" => suspended_fail_closed,
          "invalid_visibility_rejected" => invalid_visibility_rejected
        }
      }
    end

    def run_redmine_benchmark
      ast = extract_policy_ast(
        "redmine_issue_workflow_policy",
        CLEANROOM_SOURCES.fetch("redmine_issue_workflow_policy")
      )

      project = nil
      ActiveRecord::Base.transaction do
        project = RedmineProject.create!(identifier: "oss-core", name: "OSS Core")
        RedmineMembership.create!(project: project, user_id: 1, role: "reporter")
        RedmineMembership.create!(project: project, user_id: 2, role: "developer")
        RedmineMembership.create!(project: project, user_id: 3, role: "manager")
        DATASET.fetch("redmine_workflow_transitions").each do |row|
          RedmineWorkflowTransition.create!(
            role: row["role"],
            from_status: row["from_status"],
            to_status: row["to_status"]
          )
        end
      end

      issue = RedmineIssue.create!(project: project, subject: "Fix workflow guard")
      transitions_log = []

      attempt = lambda do |actor_user_id, is_member, role, target_status|
        from_status = issue.reload.status
        issue.actor_user_id = actor_user_id
        issue.status = target_status
        saved = issue.save
        after_status = issue.reload.status
        transitions_log << {
          "actor_user_id" => actor_user_id,
          "is_member" => is_member,
          "role" => role,
          "from_status" => from_status,
          "to_status" => target_status,
          "allowed" => saved,
          "persisted_status" => after_status
        }
      end

      # 1. Reporter tries to jump new -> closed (MUST BE BLOCKED)
      attempt.call(1, true, "reporter", "closed")
      # 2. Non-member tries new -> in_progress (MUST BE BLOCKED)
      attempt.call(4, false, "reporter", "in_progress")
      # 3. Reporter moves new -> in_progress (ALLOWED)
      attempt.call(1, true, "reporter", "in_progress")
      # 4. Developer moves in_progress -> resolved (ALLOWED)
      attempt.call(2, true, "developer", "resolved")
      # 5. Developer tries resolved -> closed (MUST BE BLOCKED)
      attempt.call(2, true, "developer", "closed")
      # 6. Manager moves resolved -> closed (ALLOWED)
      attempt.call(3, true, "manager", "closed")

      reporter_jump_blocked = transitions_log.any? do |t|
        t["role"] == "reporter" && t["from_status"] == "new" &&
          t["to_status"] == "closed" && t["allowed"] == false &&
          t["persisted_status"] == "new"
      end
      non_member_blocked = transitions_log.any? do |t|
        t["is_member"] == false && t["allowed"] == false
      end
      lifecycle_reached_closed = issue.reload.status == "closed"

      {
        "domain" => "redmine",
        "models_exercised" => MODELS_BY_DOMAIN.fetch("redmine"),
        "ast_extractions" => { "redmine_issue_workflow_policy" => ast },
        "redmine" => {
          "transitions" => transitions_log,
          "reporter_new_to_closed_blocked" => reporter_jump_blocked,
          "non_member_blocked" => non_member_blocked,
          "lifecycle_reached_closed" => lifecycle_reached_closed
        }
      }
    end

    def run_ambiguity_and_regression_benchmark
      ast_canonical = extract_policy_ast(
        "discourse_trust_level_policy",
        CLEANROOM_SOURCES.fetch("discourse_trust_level_policy")
      )
      ast_strict = extract_policy_ast(
        "discourse_trust_level_strict_candidate",
        CLEANROOM_SOURCES.fetch("discourse_trust_level_strict_candidate")
      )
      ast_safe_vis = extract_policy_ast(
        "mastodon_status_visibility_policy",
        CLEANROOM_SOURCES.fetch("mastodon_status_visibility_policy")
      )
      ast_regressed_vis = extract_policy_ast(
        "mastodon_status_visibility_regressed",
        CLEANROOM_SOURCES.fetch("mastodon_status_visibility_regressed")
      )

      # (a) Ambiguity witness on live ActiveRecord
      strict_eval = lambda do |u|
        u.topics_entered > 5 && u.posts_read >= 30 && u.time_read_sec >= 600
      end

      limited_samples = [
        { "username" => "sample_below", "topics_entered" => 4, "posts_read" => 30, "time_read_sec" => 600 },
        { "username" => "sample_above", "topics_entered" => 6, "posts_read" => 35, "time_read_sec" => 900 }
      ]
      sample_observations = limited_samples.map do |row|
        u = DiscourseUser.create!(
          username: row["username"],
          trust_level: 0,
          topics_entered: row["topics_entered"],
          posts_read: row["posts_read"],
          time_read_sec: row["time_read_sec"]
        )
        canonical_decision = u.eligible_for_tl1?
        strict_decision = strict_eval.call(u)
        {
          "topics_entered" => u.topics_entered,
          "posts_read" => u.posts_read,
          "time_read_sec" => u.time_read_sec,
          "canonical_eligible" => canonical_decision,
          "strict_eligible" => strict_decision,
          "candidates_agree" => canonical_decision == strict_decision
        }
      end

      boundary_user = DiscourseUser.create!(
        username: "boundary_witness",
        trust_level: 0,
        topics_entered: 5,
        posts_read: 30,
        time_read_sec: 600
      )
      boundary_witness = {
        "topics_entered" => boundary_user.topics_entered,
        "posts_read" => boundary_user.posts_read,
        "time_read_sec" => boundary_user.time_read_sec,
        "canonical_eligible" => boundary_user.eligible_for_tl1?,
        "strict_eligible" => strict_eval.call(boundary_user),
        "promoted_level_in_db" => boundary_user.reload.trust_level,
        "distinguishes_candidates" => boundary_user.eligible_for_tl1? != strict_eval.call(boundary_user)
      }

      # (b) Regression counterexample on live ActiveRecord
      suspended_viewer = MastodonAccount.create!(id: 10, username: "suspended_viewer", suspended: true)
      active_author = MastodonAccount.create!(id: 20, username: "active_author", suspended: false)
      pub_status = MastodonStatus.create!(
        id: 100,
        author: active_author,
        visibility: "public",
        mentioned_ids_json: "[]",
        body: "public announcement"
      )
      safe_allowed = pub_status.viewable_by?(suspended_viewer)
      regressed_allowed = pub_status.regressed_viewable_by?(suspended_viewer)
      regression_counterexample = {
        "viewer_id" => suspended_viewer.id,
        "viewer_suspended" => suspended_viewer.suspended?,
        "author_id" => active_author.id,
        "author_suspended" => active_author.suspended?,
        "status_id" => pub_status.id,
        "visibility" => pub_status.visibility,
        "safe_policy_allowed" => safe_allowed,
        "regressed_policy_allowed" => regressed_allowed,
        "regression_detected" => (safe_allowed == false && regressed_allowed == true)
      }

      {
        "domain" => "ambiguity_and_regression",
        "models_exercised" => %w[DiscourseUser MastodonAccount MastodonStatus],
        "ast_extractions" => {
          "discourse_trust_level_policy" => ast_canonical,
          "discourse_trust_level_strict_candidate" => ast_strict,
          "mastodon_status_visibility_policy" => ast_safe_vis,
          "mastodon_status_visibility_regressed" => ast_regressed_vis
        },
        "ambiguity_witness" => {
          "limited_samples" => sample_observations,
          "all_limited_samples_agree" => sample_observations.all? { |s| s["candidates_agree"] },
          "boundary_input" => boundary_witness,
          "canonical_topics_op" => find_comparison_op(ast_canonical, "topics_entered"),
          "strict_topics_op" => find_comparison_op(ast_strict, "topics_entered")
        },
        "regression_counterexample" => regression_counterexample.merge(
          "safe_ast_has_suspension_guard" => ast_safe_vis["has_suspension_guard"],
          "regressed_ast_has_suspension_guard" => ast_regressed_vis["has_suspension_guard"]
        )
      }
    end

    def find_comparison_op(ast, lhs)
      entry = ast.fetch("comparisons").find { |c| c["lhs"] == lhs }
      entry ? entry["op"] : "missing"
    end

    # ---- Report construction ----

    def build_report(config, fixture)
      scenario = config[:scenario]
      obs = fixture.fetch("observations")
      journal_mode = fixture.fetch("journal_mode")
      wal_enabled = journal_mode == "wal"
      counts = fixture.fetch("notification_counts")
      active_record_used = counts["sql"].to_i.positive? && counts["insert"].to_i.positive?
      fail_closed = obs["fail_closed"] == true
      tables_present = fixture.fetch("tables_present")
      tables_ok = ALL_TABLES.all? { |t| tables_present.include?(t) }

      initial_status = compute_initial_status(
        scenario: scenario,
        obs: obs,
        wal_enabled: wal_enabled,
        tables_ok: tables_ok,
        active_record_used: active_record_used,
        fail_closed: fail_closed
      )

      report = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "checked" => false,
        "refuted" => false,
        "runtime" => "activerecord",
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_version" => SQLite3::VERSION,
        "prism_version" => Prism::VERSION,
        "database_files" => [fixture.fetch("database_file")],
        "journal_mode" => journal_mode,
        "wal_enabled" => wal_enabled,
        "tables_present" => tables_present,
        "row_counts" => fixture.fetch("row_counts"),
        "active_record_used" => active_record_used,
        "notification_counts" => counts,
        "sql_text_stored" => false,
        "benchmark_digest" => BENCHMARK_DIGEST,
        "benchmark_digest_algorithm" => "SHA256",
        "executed" => obs["executed"] == true,
        "has_explicit_spec" => config[:has_explicit_spec],
        "closed_codebase" => config[:closed_codebase],
        "fail_closed" => fail_closed,
        "fail_closed_reason" => obs["rejected_reason"],
        "domain" => obs["domain"],
        "models_exercised" => obs["models_exercised"] || [],
        "ast_extractions" => obs["ast_extractions"] || {},
        "discourse" => obs["discourse"],
        "mastodon" => obs["mastodon"],
        "redmine" => obs["redmine"],
        "ambiguity_witness" => obs["ambiguity_witness"],
        "regression_counterexample" => obs["regression_counterexample"]
      }
      report.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)
    end

    def compute_initial_status(scenario:, obs:, wal_enabled:, tables_ok:, active_record_used:, fail_closed:)
      return "unknown" if fail_closed || !wal_enabled || !tables_ok || !active_record_used

      case scenario
      when "discourse_trust_level_benchmark"
        d = obs["discourse"]
        ast = obs.dig("ast_extractions", "discourse_trust_level_policy")
        ok = ast && ast["parse_success"] == true &&
             d && d["alice_rate_limit_enforced"] == true &&
             d["bob_tl1_allows_fourth_post"] == true &&
             d["monotonic_no_demotion"] == true
        ok ? "checked" : "unknown"
      when "mastodon_status_visibility_benchmark"
        m = obs["mastodon"]
        ast = obs.dig("ast_extractions", "mastodon_status_visibility_policy")
        ok = ast && ast["parse_success"] == true &&
             ast["has_suspension_guard"] == true &&
             ast["case_when_literals"] == %w[public unlisted private direct] &&
             m && m["suspended_fail_closed"] == true &&
             m["invalid_visibility_rejected"] == true
        ok ? "checked" : "unknown"
      when "redmine_issue_workflow_benchmark"
        r = obs["redmine"]
        ast = obs.dig("ast_extractions", "redmine_issue_workflow_policy")
        ok = ast && ast["parse_success"] == true &&
             ast["has_membership_guard"] == true &&
             r && r["reporter_new_to_closed_blocked"] == true &&
             r["non_member_blocked"] == true &&
             r["lifecycle_reached_closed"] == true
        ok ? "checked" : "unknown"
      when "oss_policy_ambiguity_and_regression_witness"
        amb = obs["ambiguity_witness"]
        reg = obs["regression_counterexample"]
        ok = amb && amb["all_limited_samples_agree"] == true &&
             amb.dig("boundary_input", "distinguishes_candidates") == true &&
             reg && reg["regression_detected"] == true &&
             reg["safe_ast_has_suspension_guard"] == true &&
             reg["regressed_ast_has_suspension_guard"] == false
        ok ? "refuted" : "unknown"
      else
        "unknown"
      end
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
        "prism_version" => Prism::VERSION,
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
        "certificate" => { "status" => "unknown" }
      }.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_EMIT.dup)
    end

    # ---- Lean certificate generation ----

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      scenario = report.fetch("scenario")
      body =
        if report["fail_closed"] == true ||
           scenario == "unseen_oss_rails_app_without_spec_fail_closed"
          lean_fail_closed(report)
        else
          case scenario
          when "discourse_trust_level_benchmark"
            lean_discourse(report)
          when "mastodon_status_visibility_benchmark"
            lean_mastodon(report)
          when "redmine_issue_workflow_benchmark"
            lean_redmine(report)
          when "oss_policy_ambiguity_and_regression_witness"
            lean_ambiguity_and_regression(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        end
      "#{base_lean}\nopen OssRailsBenchmark\n\n#{body}"
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/OssRailsBenchmark.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_bool(value)
      raise ArgumentError, "expected boolean" unless value == true || value == false
      value ? "true" : "false"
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
      "[#{values.map { |v| lean_nat(v) }.join(", ")}]"
    end

    def lean_visibility(value)
      case value.to_s
      when "public"   then "StatusVisibility.pub"
      when "unlisted" then "StatusVisibility.unlisted"
      when "private"  then "StatusVisibility.priv"
      when "direct"   then "StatusVisibility.direct"
      else raise ArgumentError, "unsupported visibility: #{value}"
      end
    end

    def lean_role(value)
      case value.to_s
      when "reporter"  then "ProjectRole.reporter"
      when "developer" then "ProjectRole.developer"
      when "manager"   then "ProjectRole.manager"
      else raise ArgumentError, "unsupported role: #{value}"
      end
    end

    def lean_issue_status(value)
      case value.to_s
      when "new"         then "IssueStatus.issueNew"
      when "in_progress" then "IssueStatus.inProgress"
      when "resolved"    then "IssueStatus.resolved"
      when "closed"      then "IssueStatus.closed"
      else raise ArgumentError, "unsupported issue status: #{value}"
      end
    end

    def lean_expected_status(report)
      scenario = report.fetch("scenario")
      if report["fail_closed"] == true || scenario == "unseen_oss_rails_app_without_spec_fail_closed"
        "unknown"
      elsif scenario == "oss_policy_ambiguity_and_regression_witness"
        "refuted"
      else
        "checked"
      end
    end

    def lean_common(report)
      expected_status = lean_expected_status(report)
      <<~LEAN
        def concreteReportedStatus : String := #{lean_string(report.fetch("status"))}
        def concreteExpectedStatus : String := #{lean_string(expected_status)}
        def concreteReportedNormative : Bool := #{lean_bool(report.fetch("normative_approved"))}
        def concreteReportedHuman : String := #{lean_string(report.fetch("human_understanding_evaluation"))}
        def concreteReportedArbitrary : String := #{lean_string(report.fetch("arbitrary_unseen_oss_rails_app_without_spec"))}
        def concreteBenchmarkDigest : String := #{lean_string(report.fetch("benchmark_digest"))}
        def concretePrismVersion : String := #{lean_string(report.fetch("prism_version"))}

        theorem concreteReportedBoundaries :
            concreteReportedStatus = concreteExpectedStatus /\\
            concreteReportedNormative = false /\\
            concreteReportedHuman = "not_run" /\\
            concreteReportedArbitrary = "unknown" /\\
            concreteBenchmarkDigest = expectedBenchmarkDigest /\\
            concretePrismVersion = "2.1.0" := by
          decide
      LEAN
    end

    def lean_discourse(report)
      ast = report.dig("ast_extractions", "discourse_trust_level_policy") || {}
      discourse = report.fetch("discourse")
      users = discourse.fetch("users")
      comps = ast.fetch("comparisons", [])
      topics_rhs = (comps.find { |c| c["lhs"] == "topics_entered" && c["op"] == ">=" } || {})["rhs"] || 0
      posts_rhs = (comps.find { |c| c["lhs"] == "posts_read" && c["op"] == ">=" } || {})["rhs"] || 0
      time_rhs = (comps.find { |c| c["lhs"] == "time_read_sec" && c["op"] == ">=" } || {})["rhs"] || 0

      user_theorems = users.map do |u|
        uid = u.fetch("id")
        <<~LEAN
          def concreteUser#{uid} : TrustMetrics :=
            { currentLevel := #{lean_nat(u.fetch("initial_level"))},
              topicsEntered := #{lean_nat(u.fetch("topics_entered"))},
              postsRead := #{lean_nat(u.fetch("posts_read"))},
              timeReadSec := #{lean_nat(u.fetch("time_read_sec"))},
              postsToday := 0 }

          theorem concreteDiscourseUser#{uid}Matches :
              promotedTrustLevel concreteUser#{uid} = #{lean_nat(u.fetch("promoted_level"))} /\\
              dailyPostLimit (promotedTrustLevel concreteUser#{uid}) = #{lean_nat(u.fetch("daily_post_limit"))} := by
            decide
        LEAN
      end

      alice_saves = discourse.fetch("alice_post_saves")
      bob_saves = discourse.fetch("bob_post_saves")

      <<~LEAN
        #{lean_common(report)}

        def concreteAstParseSuccess : Bool := #{lean_bool(ast.fetch("parse_success"))}
        def concreteExtractedTopicsRhs : Nat := #{lean_nat(topics_rhs)}
        def concreteExtractedPostsRhs : Nat := #{lean_nat(posts_rhs)}
        def concreteExtractedTimeRhs : Nat := #{lean_nat(time_rhs)}
        def concreteAliceRateLimitFlag : Bool := #{lean_bool(discourse.fetch("alice_rate_limit_enforced"))}
        def concreteBobTl1Flag : Bool := #{lean_bool(discourse.fetch("bob_tl1_allows_fourth_post"))}
        def concreteAlicePostSaves : List Bool := [#{alice_saves.map { |b| lean_bool(b) }.join(", ")}]
        def concreteBobPostSaves : List Bool := [#{bob_saves.map { |b| lean_bool(b) }.join(", ")}]

        theorem concreteDiscourseAstThresholds :
            concreteAstParseSuccess = true /\\
            concreteExtractedTopicsRhs = 5 /\\
            concreteExtractedPostsRhs = 30 /\\
            concreteExtractedTimeRhs = 600 /\\
            concreteAliceRateLimitFlag = true /\\
            concreteBobTl1Flag = true := by
          decide

        #{user_theorems.join("\n")}

        theorem concreteDiscourseRateLimitReplay :
            [canCreatePost { concreteUser1 with postsToday := 0 },
             canCreatePost { concreteUser1 with postsToday := 1 },
             canCreatePost { concreteUser1 with postsToday := 2 },
             canCreatePost { concreteUser1 with postsToday := 3 }] = concreteAlicePostSaves /\\
            [canCreatePost { concreteUser2 with postsToday := 0 },
             canCreatePost { concreteUser2 with postsToday := 1 },
             canCreatePost { concreteUser2 with postsToday := 2 },
             canCreatePost { concreteUser2 with postsToday := 3 }] = concreteBobPostSaves := by
          decide

        theorem concreteDiscourseMonotonicSound :
            concreteUser1.currentLevel <= promotedTrustLevel concreteUser1 /\\
            promotedTrustLevel concreteUser1 <= promotedTrustLevel concreteUser2 /\\
            dailyPostLimit (promotedTrustLevel concreteUser1) <= dailyPostLimit (promotedTrustLevel concreteUser2) := by
          have h := oss_trust_level_monotonic_promotion_sound
            concreteUser1 concreteUser2 (by decide) (by decide) (by decide) (by decide)
          exact And.intro h.1 (And.intro h.2.1 h.2.2.1)
      LEAN
    end

    def lean_follows(rows)
      entries = rows.map do |r|
        "{ followerId := #{lean_nat(r.fetch("follower_id"))}, " \
          "targetId := #{lean_nat(r.fetch("target_id"))}, " \
          "accepted := #{lean_bool(r.fetch("accepted"))} }"
      end
      "[#{entries.join(", ")}]"
    end

    def lean_mastodon(report)
      ast = report.dig("ast_extractions", "mastodon_status_visibility_policy") || {}
      mastodon = report.fetch("mastodon")
      follows = mastodon.fetch("follows")
      checks = mastodon.fetch("visibility_checks")
      whens = ast.fetch("case_when_literals", [])

      check_theorems = checks.each_with_index.map do |c, idx|
        <<~LEAN
          theorem concreteMastodonCheck#{idx} :
              canViewStatus concreteFollows
                { id := #{lean_nat(c.fetch("viewer_id"))}, suspended := #{lean_bool(c.fetch("viewer_suspended"))} }
                { id := #{lean_nat(c.fetch("author_id"))}, suspended := #{lean_bool(c.fetch("author_suspended"))} }
                { id := #{lean_nat(c.fetch("status_id"))},
                  authorId := #{lean_nat(c.fetch("author_id"))},
                  visibility := #{lean_visibility(c.fetch("visibility"))},
                  mentionedIds := #{lean_nat_list(c.fetch("mentioned_ids"))} } =
                #{lean_bool(c.fetch("allowed"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteAstParseSuccess : Bool := #{lean_bool(ast.fetch("parse_success"))}
        def concreteAstHasSuspensionGuard : Bool := #{lean_bool(ast.fetch("has_suspension_guard"))}
        def concreteAstWhenTiers : List String := [#{whens.map { |w| lean_string(w) }.join(", ")}]
        def concreteSuspendedFailClosedFlag : Bool := #{lean_bool(mastodon.fetch("suspended_fail_closed"))}
        def concreteInvalidVisRejectedFlag : Bool := #{lean_bool(mastodon.fetch("invalid_visibility_rejected"))}
        def concreteFollows : List Follow := #{lean_follows(follows)}

        theorem concreteMastodonAstAndFlags :
            concreteAstParseSuccess = true /\\
            concreteAstHasSuspensionGuard = true /\\
            concreteAstWhenTiers = ["public", "unlisted", "private", "direct"] /\\
            concreteSuspendedFailClosedFlag = true /\\
            concreteInvalidVisRejectedFlag = true := by
          decide

        #{check_theorems.join("\n")}

        theorem concreteMastodonSound :
            forall (viewer author : Account) (s : Status),
              (viewer.suspended = true \\/ author.suspended = true) ->
              canViewStatus concreteFollows viewer author s = false := by
          intro viewer author s hSusp
          exact (oss_status_visibility_access_control_sound concreteFollows viewer author s).1 hSusp
      LEAN
    end

    def lean_redmine(report)
      ast = report.dig("ast_extractions", "redmine_issue_workflow_policy") || {}
      redmine = report.fetch("redmine")
      transitions = redmine.fetch("transitions")

      transition_theorems = transitions.each_with_index.map do |t, idx|
        <<~LEAN
          theorem concreteRedmineTransition#{idx} :
              canTransitionIssue canonicalWorkflowTransitions
                #{lean_bool(t.fetch("is_member"))}
                #{lean_role(t.fetch("role"))}
                #{lean_issue_status(t.fetch("from_status"))}
                #{lean_issue_status(t.fetch("to_status"))} =
                #{lean_bool(t.fetch("allowed"))} := by
            decide
        LEAN
      end

      <<~LEAN
        #{lean_common(report)}

        def concreteAstParseSuccess : Bool := #{lean_bool(ast.fetch("parse_success"))}
        def concreteAstHasMembershipGuard : Bool := #{lean_bool(ast.fetch("has_membership_guard"))}
        def concreteReporterJumpBlocked : Bool := #{lean_bool(redmine.fetch("reporter_new_to_closed_blocked"))}
        def concreteNonMemberBlocked : Bool := #{lean_bool(redmine.fetch("non_member_blocked"))}
        def concreteLifecycleClosed : Bool := #{lean_bool(redmine.fetch("lifecycle_reached_closed"))}

        theorem concreteRedmineAstAndFlags :
            concreteAstParseSuccess = true /\\
            concreteAstHasMembershipGuard = true /\\
            concreteReporterJumpBlocked = true /\\
            concreteNonMemberBlocked = true /\\
            concreteLifecycleClosed = true := by
          decide

        #{transition_theorems.join("\n")}

        theorem concreteRedmineReporterBlockedSound :
            forall (isMember : Bool),
              canTransitionIssue canonicalWorkflowTransitions isMember
                ProjectRole.reporter IssueStatus.issueNew IssueStatus.closed = false := by
          intro isMember
          exact (oss_issue_workflow_transition_guard_sound
            canonicalWorkflowTransitions isMember
            ProjectRole.reporter IssueStatus.issueNew IssueStatus.closed).2
      LEAN
    end

    def lean_ambiguity_and_regression(report)
      amb = report.fetch("ambiguity_witness")
      b = amb.fetch("boundary_input")
      reg = report.fetch("regression_counterexample")

      <<~LEAN
        #{lean_common(report)}

        def concreteAllLimitedAgree : Bool := #{lean_bool(amb.fetch("all_limited_samples_agree"))}
        def concreteCanonicalOp : String := #{lean_string(amb.fetch("canonical_topics_op"))}
        def concreteStrictOp : String := #{lean_string(amb.fetch("strict_topics_op"))}
        def concreteBoundaryInput : TrustMetrics :=
          { currentLevel := 0,
            topicsEntered := #{lean_nat(b.fetch("topics_entered"))},
            postsRead := #{lean_nat(b.fetch("posts_read"))},
            timeReadSec := #{lean_nat(b.fetch("time_read_sec"))},
            postsToday := 0 }
        def concreteBoundaryCanonical : Bool := #{lean_bool(b.fetch("canonical_eligible"))}
        def concreteBoundaryStrict : Bool := #{lean_bool(b.fetch("strict_eligible"))}

        def concreteRegViewer : Account :=
          { id := #{lean_nat(reg.fetch("viewer_id"))},
            suspended := #{lean_bool(reg.fetch("viewer_suspended"))} }
        def concreteRegAuthor : Account :=
          { id := #{lean_nat(reg.fetch("author_id"))},
            suspended := #{lean_bool(reg.fetch("author_suspended"))} }
        def concreteRegStatus : Status :=
          { id := #{lean_nat(reg.fetch("status_id"))},
            authorId := #{lean_nat(reg.fetch("author_id"))},
            visibility := #{lean_visibility(reg.fetch("visibility"))},
            mentionedIds := [] }
        def concreteSafeAllowed : Bool := #{lean_bool(reg.fetch("safe_policy_allowed"))}
        def concreteRegressedAllowed : Bool := #{lean_bool(reg.fetch("regressed_policy_allowed"))}
        def concreteSafeAstGuard : Bool := #{lean_bool(reg.fetch("safe_ast_has_suspension_guard"))}
        def concreteRegressedAstGuard : Bool := #{lean_bool(reg.fetch("regressed_ast_has_suspension_guard"))}

        theorem concreteAmbiguityAndRegressionWitness :
            concreteAllLimitedAgree = true /\\
            concreteCanonicalOp = ">=" /\\
            concreteStrictOp = ">" /\\
            meetsTl1Threshold concreteBoundaryInput = concreteBoundaryCanonical /\\
            meetsTl1StrictCandidate concreteBoundaryInput = concreteBoundaryStrict /\\
            concreteBoundaryCanonical = true /\\
            concreteBoundaryStrict = false /\\
            concreteSafeAstGuard = true /\\
            concreteRegressedAstGuard = false /\\
            concreteRegViewer.suspended = true /\\
            canViewStatus [] concreteRegViewer concreteRegAuthor concreteRegStatus = concreteSafeAllowed /\\
            canViewStatusMissingSuspensionGuard [] concreteRegViewer concreteRegAuthor concreteRegStatus =
              concreteRegressedAllowed /\\
            concreteSafeAllowed = false /\\
            concreteRegressedAllowed = true := by
          decide

        theorem concreteAmbiguityTheoremInstance :
            (forall m : TrustMetrics, List.Mem m limitedTrustSamples ->
              meetsTl1Threshold m = meetsTl1StrictCandidate m) /\\
            exists w : TrustMetrics,
              meetsTl1Threshold w = true /\\ meetsTl1StrictCandidate w = false :=
          oss_extracted_spec_ambiguity_witness

        theorem concreteRegressionTheoremInstance :
            exists (follows : List Follow) (viewer author : Account) (s : Status),
              viewer.suspended = true /\\
              canViewStatus follows viewer author s = false /\\
              canViewStatusMissingSuspensionGuard follows viewer author s = true :=
          oss_policy_regression_counterexample
      LEAN
    end

    def lean_fail_closed(report)
      <<~LEAN
        #{lean_common(report)}

        def concreteHasExplicitSpec : Bool := #{lean_bool(report.fetch("has_explicit_spec"))}
        def concreteClosedCodebase : Bool := #{lean_bool(report.fetch("closed_codebase"))}
        def concreteFailClosedFlag : Bool := #{lean_bool(report.fetch("fail_closed"))}
        def concreteEffectiveSpec : Bool := concreteHasExplicitSpec && concreteClosedCodebase
        def concreteUnseenDecision : UnseenOssAppDecision :=
          evaluateUnseenOssApp concreteEffectiveSpec

        theorem concreteUnseenOssFailClosed :
            concreteFailClosedFlag = true /\\
            concreteEffectiveSpec = false /\\
            concreteUnseenDecision.verdict = BenchmarkVerdict.unknown /\\
            concreteUnseenDecision.normativeApproved = false /\\
            concreteUnseenDecision.humanUnderstandingEvaluated = false := by
          have hFailClosed : concreteFailClosedFlag = true := by decide
          have hNoSpec : concreteEffectiveSpec = false := by decide
          have hDecision :=
            unseen_oss_rails_app_without_spec_remains_unknown concreteEffectiveSpec hNoSpec
          exact And.intro hFailClosed (And.intro hNoSpec hDecision)
      LEAN
    end
  end
end
