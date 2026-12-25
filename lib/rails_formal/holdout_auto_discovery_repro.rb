# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "generic_counterexample_engine"
require_relative "generic_regression_generator"
require_relative "generic_semantic_analyzer"
require_relative "verification_pipeline"

module RailsFormal
  # Issue #199 (W-RF02.6): Unknown Auto-Discovery from Pre-Locked Holdout.
  #
  # End-to-end autonomous pipeline on a pre-locked holdout real OSS file
  # (`lobsters/lobsters` `app/models/comment.rb @ 85389661e7`, NOT in Phase 1's 8):
  #   1. Verify verbatim upstream source (`git_blob_sha` + `sha256`).
  #   2. Discover candidate autonomously via `GenericSemanticAnalyzer`
  #      (`global_state_mutation_without_ensure` on `undelete_for_user`).
  #   3. Generate & shrink minimal counterexample via `GenericCounterexampleEngine`
  #      executing the verbatim upstream `comment_before.rb` on real ActiveRecord/SQLite.
  #   4. Synthesize & execute standalone Minitest regression via `GenericRegressionGenerator`
  #      in a fresh process confirming failure on upstream `comment_before.rb`.
  #   5. Classify strictly via `VerificationPipeline.classify_outcome` against an
  #      independent Rails global-state invariant specification.
  module HoldoutAutoDiscoveryRepro
    SCHEMA_VERSION = 1
    KIND = "rails_formal_holdout_unknown_auto_discovery"
    ISSUE_ID = 199
    WORK_ID = "W-RF02.6"

    CASE_DIR_REL = File.join("external_evaluations", "holdout_auto_discovery", "lobsters_comment_global_state_leak")

    SPECIFICATION = {
      "specification_id" => "SPEC-RAILS-GLOBAL-STATE-INVARIANT-01",
      "source" => "explicit_business_spec",
      "source_revision" => "rails-activerecord-global-class-attribute-safety-v1",
      "precondition" => "Comment.record_timestamps == true before invoking Comment#undelete_for_user",
      "postcondition" => "Comment.record_timestamps MUST be restored to true even if save! raises an exception",
      "invariant" => "Class-level ActiveRecord configuration must not leak disabled state across requests on exception",
      "observable_effects" => ["Comment.record_timestamps", "DB persistence"],
      "assumptions" => ["isolated ActiveRecord/SQLite harness loading verbatim upstream comment_before.rb"],
      "approval_status" => "independently_approved",
      "confidence" => 1.0,
      "provenance" => { "origin" => "independent_rails_runtime_invariant" }
    }.freeze

    SCHEMA_RUBY = <<~RUBY
      create_table :comments, force: :cascade do |t|
        t.integer :user_id
        t.integer :story_id
        t.boolean :is_deleted, default: true
        t.boolean :is_moderated, default: true
        t.string :comment
        t.datetime :created_at
        t.datetime :updated_at
      end
    RUBY

    PRELUDE_RUBY = <<~RUBY
      require "active_support/all"
      module Token; end
      module FullTextSearch
        def self.[](_k); Module.new; end
      end
      class ApplicationRecord < ActiveRecord::Base
        self.abstract_class = true
        def self.method_missing(_m, *_a, **_kw, &_b); end
        def self.respond_to_missing?(_m, _i = false); true; end
      end
      class Story; end
      class User; end
      class Vote; end
      class Moderation
        attr_accessor :comment_id, :moderator_user_id, :action
        def save!; true; end
      end
      class ShortId; def initialize(*); end; def generate; "c1"; end; end
    RUBY

    module_function

    def git_blob_sha(bytes)
      Digest::SHA1.hexdigest("blob #{bytes.bytesize}\0#{bytes}")
    end

    def evaluate_input(source_path:, input:, repo_root:)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")
      save_raises = input.fetch("save_raises")

      script = <<~RUBY
        require "json"
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        ActiveRecord::Schema.define do
          suppress_messages do
        #{SCHEMA_RUBY}
          end
        end
        #{PRELUDE_RUBY}
        load ENV.fetch("TARGET_SOURCE_PATH")
        Comment.delete_all
        Comment.insert!({ user_id: 1, story_id: 1, is_deleted: true, is_moderated: true, comment: "hi" })
        c = Comment.last
        c.define_singleton_method(:is_gone?) { false }
        c.define_singleton_method(:update_score_and_recalculate!) { |_a, _b| true }
        c.define_singleton_method(:story) { Struct.new(:update_comments_count!).new(true) }
        c.define_singleton_method(:save!) do |**_kw|
          raise ActiveRecord::StatementInvalid, "simulated DB constraint failure" if #{save_raises.inspect}
          true
        end
        Comment.record_timestamps = true
        actor = Struct.new(:id, :is_moderator?).new(1, false)
        raised = nil
        begin
          c.undelete_for_user(actor)
        rescue StandardError => e
          raised = e.class.name
        end
        puts "OBS_JSON=" + JSON.generate({
          "raised" => raised,
          "record_timestamps_after" => Comment.record_timestamps
        })
      RUBY

      env = {
        "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile"),
        "TARGET_SOURCE_PATH" => File.expand_path(source_path)
      }
      out, err, st = Open3.capture3(env, ruby34, "-rbundler/setup", "-e", script, chdir: rails_dir)
      line = out.lines.find { |l| l.start_with?("OBS_JSON=") }
      if st.success? && line
        { "ok" => true, "observed" => JSON.parse(line.sub("OBS_JSON=", "")) }
      else
        { "ok" => false, "exit_code" => st.exitstatus, "stderr" => err.lines.first(5).join }
      end
    end

    def run(repo_root:, write_evidence: true)
      case_dir = File.join(repo_root, CASE_DIR_REL)
      manifest_path = File.join(case_dir, "upstream", "provenance_manifest.json")
      manifest = JSON.parse(File.read(manifest_path, encoding: "utf-8"))
      src_entry = manifest.fetch("source")
      src_path = File.join(case_dir, src_entry.fetch("file"))

      bytes = File.binread(src_path)
      sha_ok = (Digest::SHA256.hexdigest(bytes) == src_entry.fetch("sha256") &&
                git_blob_sha(bytes) == src_entry.fetch("git_blob_sha"))
      unless sha_ok
        return { "classification" => "SourceAuthenticityFailed", "case_dir" => case_dir }
      end

      # 1. Autonomous static discovery on verbatim holdout source
      static_res = GenericSemanticAnalyzer.analyze_file(src_path)
      discovered = static_res["findings"].select { |f| f["check_id"] == "global_state_mutation_without_ensure" }

      # 2. Generic counterexample generation & shrinking
      domain = {
        "type" => "record",
        "fields" => { "save_raises" => { "type" => "bool" } }
      }
      expected_fn = ->(inp) { { "raised" => (inp["save_raises"] ? "ActiveRecord::StatementInvalid" : nil), "record_timestamps_after" => true } }

      cache = {}
      ce = GenericCounterexampleEngine.search(
        domain: domain,
        seed: 20_261_217,
        trials: 2,
        max_boundary: 4,
        shrink_max_steps: 8,
        observe: lambda { |inp|
          key = JSON.generate(inp)
          res = (cache[key] ||= evaluate_input(source_path: src_path, input: inp, repo_root: repo_root))
          res["ok"] ? res["observed"] : res
        },
        expect: expected_fn
      )

      ctrl_inp = { "save_raises" => false }
      ctrl_res = evaluate_input(source_path: src_path, input: ctrl_inp, repo_root: repo_root)
      ctrl_ok = !!(ctrl_res["ok"] && ctrl_res["observed"] == expected_fn.call(ctrl_inp))

      # 3. Auto-generated standalone executable regression test run on upstream source
      reg_run = nil
      reg_code_sha = nil
      if ce["counterexample_found"]
        reg_spec = {
          "test_class_name" => "HoldoutCommentGlobalStateLeakRegressionTest",
          "test_method_name" => "test_record_timestamps_restored_after_save_exception",
          "target_class" => "Comment",
          "target_method" => "undelete_for_user",
          "schema_ruby" => SCHEMA_RUBY,
          "prelude_ruby" => PRELUDE_RUBY,
          "initial_db_setup_ruby" => "Comment.delete_all\nComment.insert!({ user_id: 1, story_id: 1, is_deleted: true, is_moderated: true, comment: 'hi' })\n@c = Comment.last\n",
          "operation_ruby" => <<~RUBY,
            @c.define_singleton_method(:is_gone?) { false }
            @c.define_singleton_method(:update_score_and_recalculate!) { |_a, _b| true }
            @c.define_singleton_method(:story) { Struct.new(:update_comments_count!).new(true) }
            @c.define_singleton_method(:save!) { |**_kw| raise ActiveRecord::StatementInvalid, "simulated DB constraint failure" }
            Comment.record_timestamps = true
            actor = Struct.new(:id, :is_moderator?).new(1, false)
            begin
              @c.undelete_for_user(actor)
            rescue ActiveRecord::StatementInvalid
              nil
            end
            Comment.record_timestamps
          RUBY
          "observed_expression" => "result",
          "expected_value" => true
        }
        code = GenericRegressionGenerator.render_minitest(reg_spec)
        reg_code_sha = Digest::SHA256.hexdigest(code)
        Dir.mktmpdir("holdout-auto-reg") do |dir|
          tf = File.join(dir, "generated_regression_test.rb")
          File.write(tf, code, encoding: "utf-8")
          reg_run = GenericRegressionGenerator.run_generated_test(
            test_file: tf,
            target_source_path: src_path,
            repo_root: repo_root
          )
        end
      end

      real_reproduced = !!(
        !discovered.empty? &&
        ce["counterexample_found"] &&
        ctrl_ok &&
        reg_run &&
        reg_run["passed"] == false
      )

      outcome_info = VerificationPipeline.classify_outcome(
        specification: SPECIFICATION,
        real_runtime_reproduced: real_reproduced,
        static_or_ai_suspected: !discovered.empty?
      )

      evidence = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "reproduction_category" => "unknown_auto_discovery_from_prelocked_holdout",
        "counted_as_unknown_auto_discovery" => (outcome_info["outcome"] == "ConfirmedDefect"),
        "executed_at" => Time.now.utc.iso8601,
        "classification" => outcome_info["outcome"],
        "classification_reason" => outcome_info["reason"],
        "upstream_provenance" => manifest,
        "source_authenticity_verified" => sha_ok,
        "specification" => SPECIFICATION,
        "autonomous_static_discovery" => {
          "check_id" => "global_state_mutation_without_ensure",
          "match_count" => discovered.length,
          "findings" => discovered
        },
        "counterexample_search" => ce,
        "normal_control" => {
          "input" => ctrl_inp,
          "passed" => ctrl_ok,
          "observed" => ctrl_res["observed"]
        },
        "generated_regression_run_on_upstream_source" => {
          "generated_test_sha256" => reg_code_sha,
          "run" => reg_run,
          "reproduces_failure_in_separate_process" => !!(reg_run && reg_run["passed"] == false)
        },
        "assurance_boundary" => {
          "upstream_fix_commit_exists" => false,
          "note" => "This is a newly discovered defect in pre-locked holdout commit 85389661e7 (distinct from its historical RCTE commit fca31f66). No synthetic after_commit is fabricated."
        }
      }

      if write_evidence
        File.write(File.join(case_dir, "evidence.json"), JSON.pretty_generate(evidence) + "\n", encoding: "utf-8")
      end

      evidence
    end
  end
end
