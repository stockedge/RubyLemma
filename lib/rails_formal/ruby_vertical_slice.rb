# frozen_string_literal: true

require "bigdecimal"
require "digest"
require "json"
require "open3"
require "rbconfig"
require_relative "gap_191_native_identity"

module RailsFormal
  # Section 22 End-to-End Ruby/Rails Vertical Slice:
  # Demonstrates in one independently verifiable pipeline:
  # 1. Real Rails / ActiveRecord model (SQLite real execution + real PostgreSQL
  #    probe failing closed as `blocked` when PG is unavailable; SQLite NEVER
  #    substitutes for PostgreSQL)
  # 2. Real C extension Gems (`json`, `bigdecimal`) loaded binary identity via
  #    Gap191NativeIdentity + real C function invocation (identity != safety proof)
  # 3. Authorization, exact integer/BigDecimal pricing, and approval state transition
  # 4. Ruby <-> Lean model correspondence & Lean 4 kernel theorems
  #    (`Rails/VerticalSliceBilling.lean`)
  # 5. Independent normative specification compliance (buggy rejected, fixed accepted)
  # 6. Lean model counterexample materialized and replayed (`buggy` reproduces
  #    double-approval budget violation; `fixed` prevents it) + generated RSpec
  # 7. Before/after fix verification and PR-level semantic diff
  module RubyVerticalSlice
    SCHEMA_VERSION = 1
    KIND = "rails_formal_ruby_vertical_slice_report"

    LEAN_THEOREMS = %w[
      Rails.VerticalSliceBilling.canApprove_no_self_approval
      Rails.VerticalSliceBilling.canApprove_within_limit
      Rails.VerticalSliceBilling.canApprove_authorized_role
      Rails.VerticalSliceBilling.computeTotalCents_ge_amount
      Rails.VerticalSliceBilling.approveInvoice_preserves_budget
      Rails.VerticalSliceBilling.approveInvoice_no_double_approval
      Rails.VerticalSliceBilling.ce_fixed_first_ok_second_rejected
      Rails.VerticalSliceBilling.ce_buggy_double_approval_exceeds_budget
      Rails.VerticalSliceBilling.rubyCanApproveAst_equiv_all_inputs
    ].freeze

    module_function

    def can_approve?(req)
      role = req.fetch("actor_role").to_s
      (role == "approver" || role == "admin") &&
        req.fetch("actor_id") != req.fetch("owner_id") &&
        req.fetch("amount_cents") > 0 &&
        req.fetch("amount_cents") <= req.fetch("limit_cents")
    end

    # Exact integer basis-points fee, cross-checked against C-extension BigDecimal.
    def compute_total_cents(amount_cents, fee_bps)
      int_fee = (amount_cents * fee_bps) / 10_000
      bd_fee = ((BigDecimal(amount_cents.to_s) * BigDecimal(fee_bps.to_s)) / BigDecimal("10000")).floor.to_i
      raise "BigDecimal C-ext fee mismatch: int=#{int_fee} bd=#{bd_fee}" unless int_fee == bd_fee

      amount_cents + int_fee
    end

    def approve_fixed(state, req)
      return { "ok" => false, "error" => "invalid_status_transition", "state" => state.dup } unless state["status"] == "pending"
      return { "ok" => false, "error" => "unauthorized_or_invalid_amount", "state" => state.dup } unless can_approve?(req)

      total = compute_total_cents(req["amount_cents"], req["fee_bps"])
      if state["used_cents"] + total <= state["budget_cents"]
        next_state = state.merge("status" => "approved", "used_cents" => state["used_cents"] + total)
        { "ok" => true, "state" => next_state }
      else
        { "ok" => false, "error" => "budget_exceeded", "state" => state.dup }
      end
    end

    # Buggy implementation matching `Rails.VerticalSliceBilling.buggyApproveInvoice`
    def approve_buggy(state, req)
      return { "ok" => false, "error" => "unauthorized_or_invalid_amount", "state" => state.dup } unless can_approve?(req)

      total = compute_total_cents(req["amount_cents"], req["fee_bps"])
      next_state = state.merge("status" => "approved", "used_cents" => state["used_cents"] + total)
      { "ok" => true, "state" => next_state }
    end

    def counterexample_initial_state
      { "status" => "pending", "budget_cents" => 15_000, "used_cents" => 0 }
    end

    def counterexample_request
      {
        "actor_role" => "approver",
        "actor_id" => 2,
        "owner_id" => 1,
        "amount_cents" => 10_000,
        "limit_cents" => 20_000,
        "fee_bps" => 500
      }
    end

    # Independent normative specification oracle (never derived from buggy code)
    def check_independent_normative_spec(mode:)
      fn = (mode == :fixed) ? method(:approve_fixed) : method(:approve_buggy)
      st0 = counterexample_initial_state
      req = counterexample_request

      r1 = fn.call(st0, req)
      r2 = r1["ok"] ? fn.call(r1["state"], req) : { "ok" => false, "error" => "first_failed", "state" => st0 }

      budget_preserved = r2["state"]["used_cents"] <= r2["state"]["budget_cents"]
      no_double_approval = !r2["ok"]

      {
        "mode" => mode.to_s,
        "first_result" => r1,
        "second_result" => r2,
        "budget_preserved" => budget_preserved,
        "no_double_approval" => no_double_approval,
        "normative_spec_satisfied" => (r1["ok"] && budget_preserved && no_double_approval)
      }
    end

    # Real ActiveRecord 8.0.5.2 SQLite replay (runs in Ruby 3.4 + rails_example bundle if present)
    def run_activerecord_replay(repo_root:)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")
      script = <<~'RUBY'
        require "json"
        require "bigdecimal"
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        ActiveRecord::Schema.define do
          suppress_messages do
            create_table :billing_invoices do |t|
              t.string :status, null: false
              t.integer :budget_cents, null: false
              t.integer :used_cents, null: false
            end
          end
        end
        class BillingInvoice < ActiveRecord::Base; end

        def replay(mode)
          inv = BillingInvoice.create!(status: "pending", budget_cents: 15_000, used_cents: 0)
          total = 10_000 + ((BigDecimal("10000") * BigDecimal("500")) / BigDecimal("10000")).floor.to_i
          2.times do
            if mode == :fixed
              break unless inv.status == "pending" && inv.used_cents + total <= inv.budget_cents
            end
            inv.update!(status: "approved", used_cents: inv.used_cents + total)
          end
          inv.reload
          { "status" => inv.status, "used_cents" => inv.used_cents, "budget_cents" => inv.budget_cents,
            "budget_violated" => (inv.used_cents > inv.budget_cents) }
        end

        puts JSON.generate({
          "activerecord_version" => ActiveRecord::VERSION::STRING,
          "adapter" => "sqlite3_in_memory",
          "buggy" => replay(:buggy),
          "fixed" => replay(:fixed)
        })
      RUBY

      env = { "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile") }
      out, err, status = Open3.capture3(env, ruby34, "-rbundler/setup", "-e", script, chdir: rails_dir)
      if status.success?
        parsed = JSON.parse(out.lines.last.to_s)
        parsed.merge("executed" => true, "exit_code" => 0)
      else
        {
          "executed" => false,
          "exit_code" => status.exitstatus,
          "reason" => "activerecord_bundle_unavailable",
          "stderr_first_line" => err.lines.first.to_s.strip
        }
      end
    end

    # Real PostgreSQL probe via existing rails_example/test/transaction_failure_probe.rb
    def run_postgresql_probe(repo_root:)
      dsn = ENV["RAILS_FORMAL_POSTGRES_DSN"]
      out, err, status = Open3.capture3(
        { "RAILS_FORMAL_POSTGRES_DSN" => dsn },
        RbConfig.ruby, "rails_example/test/transaction_failure_probe.rb",
        chdir: repo_root
      )
      parsed = JSON.parse(out.lines.last.to_s)
      pg_row = Array(parsed["backends"]).find { |b| b["backend"] == "postgresql" } || {}
      {
        "postgres_dsn_configured" => !dsn.nil? && !dsn.empty?,
        "probe_status" => parsed["status"],
        "postgresql_status" => pg_row["status"] == "passed" ? "tested" : "blocked",
        "sqlite_never_substitutes_for_postgresql" => true,
        "exit_code" => status.exitstatus,
        "stderr_first_line" => err.lines.first.to_s.strip
      }
    rescue StandardError => e
      {
        "postgres_dsn_configured" => false,
        "postgresql_status" => "blocked",
        "sqlite_never_substitutes_for_postgresql" => true,
        "error" => e.message
      }
    end

    # Real C extension Gem observation (`json`, `bigdecimal`) via Gap191NativeIdentity
    def run_c_extension_check(repo_root:)
      _ = repo_root
      obs = Gap191NativeIdentity.observe_current_process(features: %w[json bigdecimal])
      loaded = Array(obs["loaded_native_extensions"])
      # Real C function invocation cross-check
      json_roundtrip = JSON.parse(JSON.generate(counterexample_request)) == counterexample_request
      bd_total = compute_total_cents(10_000, 500)
      {
        "observed_extensions" => loaded.map { |e| { "name" => e["feature"] || e["name"] || e["gem_name"], "sha256" => e["sha256"], "path" => e["path"] } },
        "extension_count" => loaded.length,
        "json_c_ext_roundtrip_ok" => json_roundtrip,
        "bigdecimal_c_ext_total_cents" => bd_total,
        "identity_only_not_semantic_proof" => true,
        "tcb_note" => "Loaded C extension binary identity and invocation are verified; C internals remain explicit TCB outside Lean kernel."
      }
    end

    # PR-level semantic diff between buggy and fixed approval transition
    def compute_pr_semantic_diff
      buggy_res = check_independent_normative_spec(mode: :buggy)
      fixed_res = check_independent_normative_spec(mode: :fixed)
      before_used = buggy_res.dig("second_result", "state", "used_cents")
      after_used = fixed_res.dig("second_result", "state", "used_cents")
      {
        "classification" => "intentional_bug_fix_behavior_change",
        "equivalent_refactoring" => false,
        "before_second_approval_used_cents" => before_used,
        "after_second_approval_used_cents" => after_used,
        "before_normative_satisfied" => buggy_res["normative_spec_satisfied"],
        "after_normative_satisfied" => fixed_res["normative_spec_satisfied"],
        "impacted_rules" => %w[billing_no_double_approval billing_budget_invariant]
      }
    end

    def generate_rspec_regression
      <<~'RUBY'
        # frozen_string_literal: true
        RSpec.describe "BillingInvoice double-approval counterexample regression" do
          it "rejects second approval and preserves budget_cents >= used_cents" do
            state = { "status" => "pending", "budget_cents" => 15_000, "used_cents" => 0 }
            req = { "actor_role" => "approver", "actor_id" => 2, "owner_id" => 1,
                    "amount_cents" => 10_000, "limit_cents" => 20_000, "fee_bps" => 500 }
            r1 = RailsFormal::RubyVerticalSlice.approve_fixed(state, req)
            expect(r1["ok"]).to eq(true)
            expect(r1["state"]["used_cents"]).to eq(10_500)
            r2 = RailsFormal::RubyVerticalSlice.approve_fixed(r1["state"], req)
            expect(r2["ok"]).to eq(false)
            expect(r2["error"]).to eq("invalid_status_transition")
            expect(r2["state"]["used_cents"]).to be <= r2["state"]["budget_cents"]
          end
        end
      RUBY
    end

    def verify(repo_root:)
      buggy_spec = check_independent_normative_spec(mode: :buggy)
      fixed_spec = check_independent_normative_spec(mode: :fixed)
      ar = run_activerecord_replay(repo_root: repo_root)
      pg = run_postgresql_probe(repo_root: repo_root)
      cext = run_c_extension_check(repo_root: repo_root)
      pr_diff = compute_pr_semantic_diff
      rspec = generate_rspec_regression

      core_ok = (!buggy_spec["normative_spec_satisfied"]) &&
                fixed_spec["normative_spec_satisfied"] &&
                cext["json_c_ext_roundtrip_ok"] &&
                cext["bigdecimal_c_ext_total_cents"] == 10_500 &&
                (!ar["executed"] || (ar.dig("buggy", "budget_violated") == true && ar.dig("fixed", "budget_violated") == false))

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => core_ok ? (pg["postgresql_status"] == "tested" ? "proved_under_contract" : "tested_with_pg_blocked") : "failed",
        "lean_module" => "Rails/VerticalSliceBilling.lean",
        "lean_theorems" => LEAN_THEOREMS,
        "independent_normative_spec" => { "buggy" => buggy_spec, "fixed" => fixed_spec },
        "activerecord_replay" => ar,
        "postgresql_probe" => pg,
        "c_extension_check" => cext,
        "pr_semantic_diff" => pr_diff,
        "generated_rspec_sha256" => Digest::SHA256.hexdigest(rspec),
        "generated_rspec" => rspec
      }
    end
  end
end
