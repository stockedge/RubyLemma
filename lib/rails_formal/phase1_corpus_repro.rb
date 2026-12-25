# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"
require_relative "generic_counterexample_engine"
require_relative "generic_regression_generator"

module RailsFormal
  # Generic Phase 1 corpus verifier applying Work 3 (GenericCounterexampleEngine)
  # and Work 4 (GenericRegressionGenerator) + upstream git-blob/SHA-256 provenance
  # verification + dynamic classification across the remaining 6 Phase 1 OSS defects:
  #   - lobsters_defect_02  (LoginController#reset_password — wrong variable `user`)
  #   - lobsters_defect_11  (Story#send_referrer? — Time vs ActiveSupport::Duration)
  #   - lobsters_defect_15  (InboxController#apply_current_vote — unused local)
  #   - lobsters_defect_19  (InvitationsController#create — nil.delete_prefix)
  #   - chatwoot_defect_09  (Api::V1::Accounts::InboxesController#update — continues after error render)
  #   - chatwoot_defect_20  (PortalArticleMarkdownRenderer#render_embed_from_match — gsub backreference)
  #
  # All 6 are known historical defect reproductions (`counted_as_unknown_auto_discovery: false`).
  module Phase1CorpusRepro
    SCHEMA_VERSION = 1
    KIND = "rails_formal_phase1_corpus_reproduction"
    ISSUE_ID = 199
    WORK_ID = "W-RF02.4"

    CASE_IDS = %w[
      lobsters_defect_02
      lobsters_defect_11
      lobsters_defect_15
      lobsters_defect_19
      chatwoot_defect_09
      chatwoot_defect_20
      mastodon_defect_10
      discourse_defect_17
    ].freeze

    module_function

    def git_blob_sha(bytes)
      Digest::SHA1.hexdigest("blob #{bytes.bytesize}\0#{bytes}")
    end

    def verify_provenance(case_dir)
      manifest_path = File.join(case_dir, "upstream", "provenance_manifest.json")
      return { "verified" => false, "reason" => "missing_provenance_manifest" } unless File.file?(manifest_path)

      manifest = JSON.parse(File.read(manifest_path, encoding: "utf-8"))
      checks = {}
      all_ok = true

      %w[before_source after_source].each do |role|
        entry = manifest.fetch(role)
        path = File.join(case_dir, entry.fetch("file"))
        unless File.file?(path)
          checks[role] = { "verified" => false, "reason" => "file_missing", "path" => path }
          all_ok = false
          next
        end

        bytes = File.binread(path)
        actual_sha256 = Digest::SHA256.hexdigest(bytes)
        actual_blob = git_blob_sha(bytes)
        matched = (actual_sha256 == entry.fetch("sha256") && actual_blob == entry.fetch("git_blob_sha"))
        all_ok &&= matched
        checks[role] = {
          "verified" => matched,
          "path" => path,
          "expected_sha256" => entry.fetch("sha256"),
          "actual_sha256" => actual_sha256,
          "expected_git_blob_sha" => entry.fetch("git_blob_sha"),
          "actual_git_blob_sha" => actual_blob
        }
      end

      {
        "verified" => all_ok,
        "manifest" => manifest,
        "checks" => checks
      }
    end

    def case_adapter(case_id)
      case case_id
      when "lobsters_defect_02"
        {
          "case_id" => case_id,
          "target_class" => "LoginController",
          "target_method" => "reset_password",
          "spec_id" => "SPEC-LOBSTERS-LOGIN-02",
          "spec_statement" => "When @found_user.is_banned? is true, reset_password must set flash.now[:error] containing banned_reason and render :forgot_password without raising NameError.",
          "domain" => {
            "type" => "record",
            "fields" => {
              "banned" => { "type" => "bool" },
              "reason" => { "type" => "enum", "values" => ["spam", "abuse"] }
            }
          },
          "normal_control_input" => { "banned" => false, "reason" => "none" },
          "expected_fn" => ->(inp) { inp["banned"] ? { "error" => nil, "rendered" => "forgot_password", "has_reason" => true } : { "error" => nil, "rendered" => "index", "has_reason" => false } },
          "schema_ruby" => <<~RUBY,
            create_table :users, force: :cascade do |t|
              t.string :email
              t.string :username
              t.boolean :banned, default: false
              t.string :banned_reason
              t.string :state, default: "active"
            end
          RUBY
          "prelude_ruby" => <<~RUBY,
            class User < ApplicationRecord
              def is_banned?; !!banned; end
              def is_wiped?; false; end
              def initiate_password_reset_for_ip(_ip); true; end
            end
            class ApplicationController
              def self.before_action(*); end
              def self.skip_after_action(*); end
              def self.after_action(*); end
              def self.caches_page(*); end
              attr_accessor :params, :rendered_view, :redirected_to
              def initialize(params = {}); @params = params; @flash = Hash.new { |h, k| h[k] = {} }; end
              def flash
                f = @flash
                f.define_singleton_method(:now) { f } unless f.respond_to?(:now)
                f
              end
              def request; Struct.new(:remote_ip).new("127.0.0.1"); end
              def render(view, **); @rendered_view = view.to_s; true; end
              def redirect_to(url, **); @redirected_to = url.to_s; true; end
              def moderators_url; "/moderators"; end
            end
          RUBY
          "operation_builder" => lambda { |inp|
            {
              "initial_db_setup_ruby" => "User.delete_all\nUser.create!(email: 'u@example.com', username: 'u', banned: #{inp['banned'].inspect}, banned_reason: #{inp['reason'].inspect})\n",
              "operation_ruby" => <<~RUBY,
                ctrl = LoginController.new({ email: "u@example.com" })
                err = nil
                begin
                  ctrl.reset_password
                rescue StandardError, NameError => e
                  err = e.class.name
                end
                {
                  "error" => err,
                  "rendered" => ctrl.rendered_view || (ctrl.redirected_to ? "redirect" : nil),
                  "has_reason" => ctrl.flash[:error].to_s.include?(#{inp['reason'].inspect})
                }
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      when "lobsters_defect_11"
        {
          "case_id" => case_id,
          "target_class" => "Story",
          "target_method" => "send_referrer?",
          "spec_id" => "SPEC-LOBSTERS-STORY-11",
          "spec_statement" => "send_referrer? must compare created_at against 1.hour.ago without raising ArgumentError/TypeError and return true iff created_at is within 1 hour and merged_story_id is nil.",
          "domain" => {
            "type" => "record",
            "fields" => {
              "age_minutes" => { "type" => "int", "min" => 0, "max" => 120 },
              "merged" => { "type" => "bool" }
            }
          },
          "normal_control_input" => { "age_minutes" => nil, "merged" => false },
          "expected_fn" => lambda { |inp|
            if inp["age_minutes"].nil?
              { "error" => nil, "value" => false }
            else
              { "error" => nil, "value" => (inp["age_minutes"] < 60 && !inp["merged"]) }
            end
          },
          "schema_ruby" => <<~RUBY,
            create_table :stories, force: :cascade do |t|
              t.datetime :created_at
              t.integer :merged_story_id
            end
          RUBY
          "prelude_ruby" => <<~RUBY,
            require "active_support/all"
            class ApplicationRecord < ActiveRecord::Base
              self.abstract_class = true
              def self.method_missing(_m, *_a, **_kw, &_b); end
              def self.respond_to_missing?(_m, _i = false); true; end
            end
            module Kernel
              alias_method :__orig_require_phase1, :require
            end
            class Tag; def self.where(*); []; end; end
            module Token; end
            class Domain; end
            class Origin; end
            class User; end
            class SuggestedTagging; end
            class Moderation; end
            class Vote; end
            class Comment; end
            class HiddenStory; end
            class SavedStory; end
            class ReadRibbon; end
            class Tagging; end
            class StoryText; end
            class ShortId
              def initialize(*); end
              def generate; "abc123"; end
            end
            class Markdowner; end
            class Snowball; end
            class Sponge; end
            class Rails
              def self.application
                Struct.new(:domain).new("lobste.rs")
              end
            end
          RUBY
          "operation_builder" => lambda { |inp|
            created_expr = inp["age_minutes"].nil? ? "nil" : "Time.now - (#{inp['age_minutes']} * 60)"
            merged_expr = inp["merged"] ? "99" : "nil"
            {
              "initial_db_setup_ruby" => "Story.delete_all\nStory.insert!({ created_at: #{created_expr}, merged_story_id: #{merged_expr} })\n@story = Story.last\n",
              "operation_ruby" => <<~RUBY,
                err = nil
                val = nil
                begin
                  val = !!@story.send_referrer?
                rescue StandardError => e
                  err = e.class.name
                end
                { "error" => err, "value" => val }
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      when "lobsters_defect_15"
        {
          "case_id" => case_id,
          "target_class" => "InboxController",
          "target_method" => "apply_current_vote",
          "spec_id" => "SPEC-LOBSTERS-INBOX-15",
          "spec_statement" => "apply_current_vote must assign hydrated CommentVoteHydrator output to @comments (not discard it in a dead local variable).",
          "domain" => {
            "type" => "record",
            "fields" => {
              "comment_count" => { "type" => "int", "min" => 1, "max" => 4 }
            }
          },
          "normal_control_input" => { "comment_count" => 0, "control_action" => "index" },
          "expected_fn" => lambda { |inp|
            if inp["control_action"] == "index"
              { "redirected_to" => "/inbox/unread" }
            else
              { "comments_assigned" => true, "hydrated_count" => inp["comment_count"] }
            end
          },
          "schema_ruby" => <<~RUBY,
            create_table :notifications, force: :cascade do |t|
              t.string :notifiable_type
              t.integer :notifiable_id
            end
          RUBY
          "prelude_ruby" => <<~RUBY,
            class CommentVoteHydrator
              attr_reader :comments, :user
              def initialize(comments, user)
                @comments = comments
                @user = user
              end
            end
            class ApplicationController
              def self.before_action(*); end
              def self.after_action(*); end
              attr_accessor :notifications, :user, :redirected_to
              def inbox_unread_path; "/inbox/unread"; end
              def inbox_all_path; "/inbox/all"; end
              def redirect_to(url, **); @redirected_to = url; end
            end
          RUBY
          "operation_builder" => lambda { |inp|
            if inp["control_action"] == "index"
              {
                "initial_db_setup_ruby" => "",
                "operation_ruby" => <<~RUBY,
                  ctrl = InboxController.new
                  ctrl.instance_variable_set(:@user, Struct.new(:inbox_count).new(3))
                  ctrl.index
                  { "redirected_to" => ctrl.redirected_to }
                RUBY
                "observed_expression" => "result"
              }
            else
              {
                "initial_db_setup_ruby" => "notif_struct = Struct.new(:notifiable_type, :notifiable)\n@notifs = #{inp['comment_count']}.times.map { |i| notif_struct.new('Comment', i + 1) }\n",
                "operation_ruby" => <<~RUBY,
                  ctrl = InboxController.new
                  ctrl.instance_variable_set(:@notifications, @notifs)
                  ctrl.instance_variable_set(:@user, :u1)
                  ctrl.send(:apply_current_vote)
                  iv = ctrl.instance_variable_get(:@comments)
                  {
                    "comments_assigned" => iv.is_a?(CommentVoteHydrator),
                    "hydrated_count" => (iv.is_a?(CommentVoteHydrator) ? iv.comments.length : -1)
                  }
                RUBY
                "observed_expression" => "result"
              }
            end
          }
        }
      when "lobsters_defect_19"
        {
          "case_id" => case_id,
          "target_class" => "InvitationsController",
          "target_method" => "create",
          "spec_id" => "SPEC-LOBSTERS-INVITE-19",
          "spec_statement" => "InvitationsController#create must handle nil params[:email] safely without raising NoMethodError on delete_prefix.",
          "domain" => {
            "type" => "record",
            "fields" => {
              "email" => { "type" => "enum", "values" => [nil, "", "mailto:a@example.com", "b@example.com"] }
            }
          },
          "normal_control_input" => { "email" => "mailto:ok@example.com" },
          "expected_fn" => ->(inp) { { "error" => nil, "saved_email" => inp["email"].to_s.delete_prefix("mailto:").strip } },
          "schema_ruby" => <<~RUBY,
            create_table :invitations, force: :cascade do |t|
              t.integer :user_id
              t.string :email
              t.string :memo
            end
          RUBY
          "prelude_ruby" => <<~RUBY,
            class Invitation < ApplicationRecord
              def send_email; true; end
            end
            class ApplicationController
              def self.before_action(*); end
              def self.skip_after_action(*); end
              attr_accessor :params, :flash, :redirected_to
              def initialize(params = {}); @params = params; @flash = {}; end
              def redirect_to(url, **); @redirected_to = url; end
            end
          RUBY
          "operation_builder" => lambda { |inp|
            {
              "initial_db_setup_ruby" => "Invitation.delete_all\n",
              "operation_ruby" => <<~RUBY,
                ctrl = InvitationsController.new({ email: #{inp['email'].inspect}, memo: "hi" })
                ctrl.instance_variable_set(:@user, Struct.new(:id, :can_invite?).new(1, true))
                err = nil
                begin
                  ctrl.create
                rescue StandardError => e
                  err = e.class.name
                end
                rec = Invitation.last
                { "error" => err, "saved_email" => rec&.email }
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      when "chatwoot_defect_09"
        {
          "case_id" => case_id,
          "target_class" => "Api::V1::Accounts::InboxesController",
          "target_method" => "update",
          "spec_id" => "SPEC-CHATWOOT-INBOX-09",
          "spec_statement" => "When Email channel validation fails during inbox update, controller must render 422 and MUST NOT proceed to reauthorize_and_update_channel / mutate the persisted channel.",
          "domain" => {
            "type" => "record",
            "fields" => {
              "inbox_type" => { "type" => "enum", "values" => ["Email", "WebWidget"] },
              "email_valid" => { "type" => "bool" }
            }
          },
          "normal_control_input" => { "inbox_type" => "Email", "email_valid" => true },
          "expected_fn" => lambda { |inp|
            should_update = !(inp["inbox_type"] == "Email" && !inp["email_valid"])
            { "channel_updated" => should_update, "rendered_status" => (should_update ? nil : "unprocessable_entity") }
          },
          "schema_ruby" => <<~RUBY,
            create_table :channels, force: :cascade do |t|
              t.string :name
              t.boolean :updated_flag, default: false
            end
          RUBY
          "prelude_ruby" => <<~RUBY,
            require "active_support/all"
            module Api
              module V1
                module InboxesHelper; end
                module Accounts
                  module Concerns
                    module InboxHealthManagement; end
                    module InboxSecretManagement; end
                    module BandwidthConfiguration; end
                  end
                  class BaseController
                    def self.prepend_mod_with(*); end
                    def self.before_actions; @before_actions ||= []; end
                    def self.before_action(name, **opts); before_actions << [name, opts]; end
                    attr_accessor :rendered_status, :inbox
                    def performed?; !@rendered_status.nil?; end
                    def render(json: nil, status: nil); @rendered_status = status.to_s; true; end
                    def run_action_with_callbacks(action_name)
                      self.class.before_actions.each do |cb, opts|
                        only = Array(opts[:only]).map(&:to_s)
                        next unless only.empty? || only.include?(action_name.to_s)
                        next unless cb == :check_email_channel_connection
                        send(cb)
                        return if performed?
                      end
                      send(action_name)
                    end
                  end
                end
              end
            end
            class ChannelRecord < ApplicationRecord
              self.table_name = "channels"
              def update!(attrs); super(updated_flag: true); end
            end
          RUBY
          "operation_builder" => lambda { |inp|
            {
              "initial_db_setup_ruby" => "ChannelRecord.delete_all\n@ch = ChannelRecord.create!(name: 'init', updated_flag: false)\n",
              "operation_ruby" => <<~RUBY,
                ctrl = Api::V1::Accounts::InboxesController.new
                inbox = Struct.new(:inbox_type, :channel_type, :channel) do
                  def email?; inbox_type == "Email"; end
                  def web_widget?; inbox_type == "WebWidget"; end
                  def update!(_attrs); true; end
                end.new(#{inp['inbox_type'].inspect}, "Channel::Email", @ch)
                ctrl.instance_variable_set(:@inbox, inbox)
                ctrl.define_singleton_method(:update_branded_email_layout) { true }
                ctrl.define_singleton_method(:get_channel_attributes) { |_t| [:imap_address] }
                ctrl.define_singleton_method(:permitted_params) { |*_a| { channel: { imap_address: "bad.host" } } }
                ctrl.define_singleton_method(:params) { {} }
                ctrl.define_singleton_method(:update_inbox_working_hours) { true }
                ctrl.define_singleton_method(:validate_email_channel) do |_attrs|
                  raise StandardError, "IMAP connection failed" unless #{inp['email_valid'].inspect}
                end
                ctrl.run_action_with_callbacks(:update)
                @ch.reload
                { "channel_updated" => !!@ch.updated_flag, "rendered_status" => ctrl.rendered_status }
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      when "chatwoot_defect_20"
        {
          "case_id" => case_id,
          "target_class" => "PortalArticleMarkdownRenderer",
          "target_method" => "render_embed_from_match",
          "spec_id" => "SPEC-CHATWOOT-PORTAL-20",
          "spec_statement" => "render_embed_from_match must substitute %{video_id} literally with CGI.escapeHTML(value) without interpreting regex backreferences (\\&, \\1, \\') in the replacement string.",
          "domain" => {
            "type" => "record",
            "fields" => {
              "video_id" => { "type" => "enum", "values" => ["abc123", "a\\&b", "a\\1b", "a\\'b"] }
            }
          },
          "normal_control_input" => { "video_id" => "abc123" },
          "expected_fn" => lambda { |inp|
            require "cgi/escape"
            "<iframe>#{CGI.escapeHTML(inp['video_id'])}</iframe>"
          },
          "schema_ruby" => "create_table :dummy_meta, force: :cascade do |t|; t.string :k; end\n",
          "prelude_ruby" => <<~RUBY,
            require "cgi/escape"
            require "pathname"
            module Rails
              def self.root; Pathname.new("."); end
            end
            module CommonMarker
              class HtmlRenderer
                def initialize; end
              end
            end
            module MarkdownRendererUrlSanitizer; end
            module PortalImageHelper; end
          RUBY
          "operation_builder" => lambda { |inp|
            {
              "initial_db_setup_ruby" => "PortalArticleMarkdownRenderer.instance_variable_set(:@config, { 'yt' => { 'template' => '<iframe>%{video_id}</iframe>' } })\n",
              "operation_ruby" => <<~RUBY,
                renderer = PortalArticleMarkdownRenderer.new
                md = /(?<video_id>.+)/.match(#{inp['video_id'].inspect})
                renderer.send(:render_embed_from_match, "yt", md)
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      when "mastodon_defect_10"
        {
          "case_id" => case_id,
          "target_class" => "SearchService",
          "target_method" => "url_query?",
          "spec_id" => "SPEC-MASTODON-SEARCH-10",
          "spec_statement" => "SearchService#url_query? must match HTTP/HTTPS URL schemes case-insensitively per RFC 3986 (e.g., HTTPS:// and Http://).",
          "domain" => {
            "type" => "record",
            "fields" => {
              "query" => { "type" => "enum", "values" => ["https://a.example", "HTTPS://a.example", "Http://a.example", "plain"] }
            }
          },
          "normal_control_input" => { "query" => "https://a.example" },
          "expected_fn" => ->(inp) { inp["query"].match?(/\Ahttps?:\/\//i) },
          "schema_ruby" => "create_table :dummy_meta, force: :cascade do |t|; t.string :k; end\n",
          "prelude_ruby" => "class BaseService; end\n",
          "operation_builder" => lambda { |inp|
            {
              "initial_db_setup_ruby" => "",
              "operation_ruby" => <<~RUBY,
                svc = SearchService.new
                svc.instance_variable_set(:@resolve, true)
                svc.instance_variable_set(:@query, #{inp['query'].inspect})
                !!svc.send(:url_query?)
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      when "discourse_defect_17"
        {
          "case_id" => case_id,
          "target_class" => "DiscourseConnectProvider",
          "target_method" => "lookup_return_sso_url",
          "spec_id" => "SPEC-DISCOURSE-SSO-17",
          "spec_statement" => "DiscourseConnectProvider.lookup_return_sso_url must return nil when return_sso_url has no host or is an invalid URI, and return the URL when host is present.",
          "domain" => {
            "type" => "record",
            "fields" => {
              "return_sso_url" => { "type" => "enum", "values" => ["https://app.example/cb", "/relative/only", "mailto:nohost@example.com"] }
            }
          },
          "normal_control_input" => { "return_sso_url" => "https://app.example/cb" },
          "expected_fn" => ->(inp) { inp["return_sso_url"].start_with?("https://") ? inp["return_sso_url"] : nil },
          "schema_ruby" => "create_table :dummy_meta, force: :cascade do |t|; t.string :k; end\n",
          "prelude_ruby" => <<~RUBY,
            require "base64"
            require "uri"
            require "rack/utils"
            require "active_support/all"
            class DiscourseConnectBase; end
          RUBY
          "operation_builder" => lambda { |inp|
            {
              "initial_db_setup_ruby" => "",
              "operation_ruby" => <<~RUBY,
                payload = { "sso" => Base64.encode64("return_sso_url=" + URI.encode_www_form_component(#{inp['return_sso_url'].inspect})) }
                DiscourseConnectProvider.lookup_return_sso_url(payload)
              RUBY
              "observed_expression" => "result"
            }
          }
        }
      else
        raise ArgumentError, "Unknown Phase 1 case_id: #{case_id}"
      end
    end

    def evaluate_input_in_subprocess(adapter:, input:, source_path:, repo_root:)
      built = adapter.fetch("operation_builder").call(input)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")
      script = <<~RUBY
        require "json"
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        ActiveRecord::Schema.define do
          suppress_messages do
        #{adapter.fetch('schema_ruby')}
          end
        end
        class ApplicationRecord < ActiveRecord::Base
          self.abstract_class = true
        end
        #{adapter.fetch('prelude_ruby')}
        load ENV.fetch("TARGET_SOURCE_PATH")
        #{built.fetch('initial_db_setup_ruby')}
        result = begin
        #{built.fetch('operation_ruby')}
        end
        puts "OBS_JSON=" + JSON.generate(#{built.fetch('observed_expression')})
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

    def run_case(case_id:, repo_root:, write_evidence: true)
      case_dir = File.join(repo_root, "external_evaluations", "phase1_repro", case_id)
      prov = verify_provenance(case_dir)
      unless prov["verified"]
        return {
          "case_id" => case_id,
          "classification" => "SourceAuthenticityFailed",
          "provenance" => prov
        }
      end

      adapter = case_adapter(case_id)
      before_path = prov.dig("checks", "before_source", "path")
      after_path = prov.dig("checks", "after_source", "path")
      expected_fn = adapter.fetch("expected_fn")

      before_cache = {}
      ce = GenericCounterexampleEngine.search(
        domain: adapter.fetch("domain"),
        seed: 20_261_217,
        trials: 2,
        max_boundary: 6,
        shrink_max_steps: 8,
        observe: lambda { |inp|
          key = JSON.generate(inp)
          res = (before_cache[key] ||= evaluate_input_in_subprocess(adapter: adapter, input: inp, source_path: before_path, repo_root: repo_root))
          res["ok"] ? res["observed"] : res
        },
        expect: expected_fn
      )

      min_ce = ce["minimal_counterexample"]
      min_input = min_ce ? min_ce["minimized_input"] : nil
      after_on_min = min_input ? evaluate_input_in_subprocess(adapter: adapter, input: min_input, source_path: after_path, repo_root: repo_root) : nil
      after_resolved = !!(min_input && after_on_min["ok"] && after_on_min["observed"] == expected_fn.call(min_input))

      ctrl_inp = adapter.fetch("normal_control_input")
      ctrl_exp = expected_fn.call(ctrl_inp)
      ctrl_before = evaluate_input_in_subprocess(adapter: adapter, input: ctrl_inp, source_path: before_path, repo_root: repo_root)
      ctrl_after = evaluate_input_in_subprocess(adapter: adapter, input: ctrl_inp, source_path: after_path, repo_root: repo_root)
      ctrl_before_ok = !!(ctrl_before["ok"] && ctrl_before["observed"] == ctrl_exp)
      ctrl_after_ok = !!(ctrl_after["ok"] && ctrl_after["observed"] == ctrl_exp)

      reg_result = nil
      if min_input
        built = adapter.fetch("operation_builder").call(min_input)
        reg_spec = {
          "test_class_name" => "#{case_id.split('_').map(&:capitalize).join}RegressionTest",
          "test_method_name" => "test_#{case_id}_minimal_counterexample",
          "target_class" => adapter.fetch("target_class"),
          "target_method" => adapter.fetch("target_method"),
          "schema_ruby" => adapter.fetch("schema_ruby"),
          "prelude_ruby" => adapter.fetch("prelude_ruby"),
          "initial_db_setup_ruby" => built.fetch("initial_db_setup_ruby"),
          "operation_ruby" => built.fetch("operation_ruby"),
          "observed_expression" => built.fetch("observed_expression"),
          "expected_value" => expected_fn.call(min_input)
        }
        reg_result = GenericRegressionGenerator.generate_and_verify(
          spec: reg_spec,
          before_source_path: before_path,
          after_source_path: after_path,
          repo_root: repo_root
        )
      end

      conditions = {
        "has_independent_spec" => !adapter["spec_statement"].to_s.strip.empty?,
        "source_authenticity_verified" => prov["verified"],
        "non_empty_search_space" => ce.dig("search_space", "unique_inputs_tested").to_i.positive?,
        "before_violates_spec" => (ce["counterexample_found"] == true),
        "after_resolves_same_counterexample" => after_resolved,
        "before_normal_control_passes" => ctrl_before_ok,
        "after_normal_control_passes" => ctrl_after_ok,
        "generated_regression_fails_before_passes_after" => !!(reg_result && reg_result["fails_before_and_passes_after"])
      }

      classification =
        if conditions.values.all?
          "ConfirmedDefect"
        elsif conditions["before_violates_spec"] && !conditions["after_resolves_same_counterexample"]
          "ReproducedBehavior"
        else
          "Unverified"
        end

      evidence = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "case_id" => case_id,
        "reproduction_category" => "known_historical_defect_reproduction",
        "counted_as_unknown_auto_discovery" => false,
        "executed_at" => Time.now.utc.iso8601,
        "classification" => classification,
        "conditions" => conditions,
        "specification" => {
          "spec_id" => adapter.fetch("spec_id"),
          "statement" => adapter.fetch("spec_statement"),
          "target" => "#{adapter.fetch('target_class')}##{adapter.fetch('target_method')}"
        },
        "upstream_provenance" => {
          "repository" => prov.dig("manifest", "repository"),
          "file_path" => prov.dig("manifest", "file_path"),
          "before_commit" => prov.dig("manifest", "before_commit"),
          "after_commit" => prov.dig("manifest", "after_commit"),
          "license_spdx_verified" => prov.dig("manifest", "license_spdx_verified"),
          "checks" => prov["checks"]
        },
        "counterexample_search" => ce,
        "after_fix_verification" => {
          "observed" => after_on_min,
          "resolved" => after_resolved
        },
        "normal_control" => {
          "input" => ctrl_inp,
          "expected" => ctrl_exp,
          "before_passed" => ctrl_before_ok,
          "after_passed" => ctrl_after_ok
        },
        "generated_regression_verification" => reg_result ? reg_result.reject { |k, _| k == "generated_test_code" } : nil,
        "assurance_boundary" => {
          "execution_level" => "isolated_harness_loading_verbatim_upstream_source",
          "full_upstream_rails_app_boot" => false
        }
      }

      if write_evidence
        File.write(File.join(case_dir, "evidence.json"), JSON.pretty_generate(evidence) + "\n", encoding: "utf-8")
      end

      evidence
    end
  end
end
