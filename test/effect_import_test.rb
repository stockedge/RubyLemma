#!/usr/bin/env ruby
# frozen_string_literal: true

require "open3"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
FIXTURES = File.join(__dir__, "fixtures")
ENV_LEAN = { "PATH" => [File.expand_path("~/.elan/bin"), ENV.fetch("PATH")].join(File::PATH_SEPARATOR) }.freeze

def assert(condition, message)
  raise "FAIL: #{message}" unless condition
end

Dir.mktmpdir("lean-ruby-effect-import-") do |dir|
  ruby = File.join(FIXTURES, "level2_effects.rb")
  rbs = File.join(FIXTURES, "level2_effects.rbs")
  generated = File.join(dir, "EffectProgram.lean")
  stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-effects",
    "--source", ruby, "--rbs", rbs, "--out", generated, chdir: ROOT
  )
  assert(status.success?, "effect import succeeds: #{stdout}#{stderr}")

  source = File.read(generated)
  assert(source.include?("Program.perform (.databaseRead key)"), "db_read lowers to a typed database request")
  assert(source.include?("Program.perform (.httpGet url)"), "http_get lowers to a typed HTTP request")
  assert(source.include?("Program.perform (.databaseRead key) (fun _ =>"), "intermediate request results are explicitly discarded")
  assert(source.include?("Program.perform (.httpGet url) LeanRuby.Effect.Program.pure"), "last request result is returned")

  runtime_checks = <<~LEAN

    open LeanRuby.Effect

    def testHandler : Handler Nat := fun {result} request store =>
      match request with
      | .databaseRead query => .success (if query == "employees" then some "42" else none) store
      | .databaseExecute _ => .success () store
      | .beginTransaction => .success () store
      | .commitTransaction => .success () store
      | .rollbackTransaction => .success () store
      | .httpGet url => .success s!"GET:{url}" store
      | .readClock => .success store store
      | .enqueueJob _ => .success () store

    #eval match run testHandler 1 (EffectProgram.lookup "employees") ⟨0, []⟩ with
      | .returned (some "42") state => state.trace == [Request.event (.databaseRead "employees")]
      | _ => false

    #eval match run testHandler 1 (EffectProgram.fetch "/health") ⟨0, []⟩ with
      | .returned "GET:/health" state => state.trace == [Request.event (.httpGet "/health")]
      | _ => false

    #eval match run testHandler 1 EffectProgram.health_check ⟨0, []⟩ with
      | .returned "GET:/health" state => state.trace == [Request.event (.httpGet "/health")]
      | _ => false

    #eval match run testHandler 2 (EffectProgram.lookup_and_fetch "employees" "/health") ⟨0, []⟩ with
      | .returned "GET:/health" state => state.trace ==
          [Request.event (.databaseRead "employees"), Request.event (.httpGet "/health")]
      | _ => false
  LEAN
  File.write(generated, source + runtime_checks, encoding: "UTF-8")
  stdout, stderr, status = Open3.capture3(ENV_LEAN, "lake", "env", "lean", generated, chdir: ROOT)
  assert(status.success?, "generated Level 2 Lean compiles and runs: #{stdout}#{stderr}")
  assert(stdout.lines.map(&:strip).last(4) == ["true", "true", "true", "true"], "model handler observes ordered request sequences and literal arguments")

  unsupported = File.join(dir, "unsupported.rb")
  File.write(unsupported, <<~RUBY)
    module UnsupportedEffect
      def self.read(key)
        IO.read(key)
      end
    end
  RUBY
  unsupported_rbs = File.join(dir, "unsupported.rbs")
  File.write(unsupported_rbs, "module UnsupportedEffect\n  def self.read: (String key) -> String\nend\n")
  _stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-effects",
    "--source", unsupported, "--rbs", unsupported_rbs, chdir: ROOT
  )
  assert(!status.success? && stderr.include?("expected `LeanRuby::Effects.db_read` or `http_get`"), "unrecognized Ruby effects are rejected explicitly")

  mismatched_rbs = File.join(dir, "mismatched.rbs")
  File.write(mismatched_rbs, "module EffectProgram\n  def self.lookup: (String key) -> String\nend\n")
  _stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-effects",
    "--source", ruby, "--rbs", mismatched_rbs, chdir: ROOT
  )
  assert(!status.success? && stderr.include?("requires an RBS return type"), "effect result type must match the RBS contract")

  # Extended Level 2 features: transactions, db_execute, read_clock, enqueue_job, raise,
  # local bindings, if/guard clauses, void return, and pure Level 1 coreCall helpers.
  v2_ruby = File.join(dir, "v2_effects.rb")
  v2_rbs = File.join(dir, "v2_effects.rbs")
  File.write(v2_ruby, <<~RUBY)
    module LeaveFlow
      def self.eligible?(days, balance)
        days > 0 && days <= balance
      end

      def self.approve(key, days, balance)
        now = LeanRuby::Effects.read_clock
        ok = self.eligible?(days, balance)
        LeanRuby::Effects.transaction do
          raise "ineligible" unless ok
          existing = LeanRuby::Effects.db_read(key)
          return "already" if existing != nil
          LeanRuby::Effects.db_execute("UPDATE leave SET status = 'approved'")
          LeanRuby::Effects.enqueue_job("notify:" + key)
          if now >= 0
            "approved"
          else
            "unreachable"
          end
        end
      end

      def self.audit_ping(key)
        LeanRuby::Effects.transaction do
          LeanRuby::Effects.db_execute("INSERT INTO audit VALUES ('" + key + "')")
        end
        nil
      end
    end
  RUBY
  File.write(v2_rbs, <<~RBS)
    module LeaveFlow
      def self.eligible?: (Integer days, Integer balance) -> bool
      def self.approve: (String key, Integer days, Integer balance) -> String
      def self.audit_ping: (String key) -> void
    end
  RBS

  v2_lean = File.join(dir, "LeaveFlow.lean")
  stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-effects",
    "--source", v2_ruby, "--rbs", v2_rbs, "--out", v2_lean, chdir: ROOT
  )
  assert(status.success?, "extended Level 2 import succeeds: #{stdout}#{stderr}")

  v2_src = File.read(v2_lean, encoding: "UTF-8")
  assert(v2_src.include?("_pureCoreProg"), "pure helper is lifted into _pureCoreProg")
  assert(v2_src.include?("Program.coreCall _pureCoreProg"), "pure helper call lowers to Program.coreCall")
  assert(v2_src.include?(".beginTransaction") && v2_src.include?(".commitTransaction") && v2_src.include?(".rollbackTransaction"),
    "transaction block emits balanced begin/commit/rollback requests")
  assert(v2_src.include?("Unit"), "void RBS method maps to Unit")

  v2_checks = <<~LEAN

    open LeanRuby.Effect

    def v2Handler (existing : Option String) : Handler Nat := fun {result} request store =>
      match request with
      | .readClock => .success 10 store
      | .databaseRead _ => .success existing store
      | .databaseExecute _ => .success () (store + 1)
      | .beginTransaction => .success () store
      | .commitTransaction => .success () store
      | .rollbackTransaction => .success () store
      | .httpGet url => .success url store
      | .enqueueJob _ => .success () store

    -- Normal commit path: eligible + not existing -> db_execute + enqueue_job + commit
    #eval match run (v2Handler none) 30 (LeaveFlow.approve "req-1" 2 5) ⟨0, []⟩ with
      | .returned "approved" st => st.store == 1 && transactionSafe false st.trace
      | _ => false

    -- Early return inside transaction commits cleanly
    #eval match run (v2Handler (some "old")) 30 (LeaveFlow.approve "req-1" 2 5) ⟨0, []⟩ with
      | .returned "already" st => st.store == 0 && transactionSafe false st.trace
      | _ => false

    -- Raise inside transaction rolls back cleanly before raising
    #eval match run (v2Handler none) 30 (LeaveFlow.approve "req-1" 10 5) ⟨0, []⟩ with
      | .raised "ineligible" st => st.store == 0 && transactionSafe false st.trace &&
          st.trace.any (·.kind == EventClass.rollback)
      | _ => false

    -- Void transaction method commits cleanly and returns Unit
    #eval match run (v2Handler none) 30 (LeaveFlow.audit_ping "req-1") ⟨0, []⟩ with
      | .returned () st => st.store == 1 && transactionSafe false st.trace
      | _ => false
  LEAN
  File.write(v2_lean, v2_src + v2_checks, encoding: "UTF-8")
  stdout, stderr, status = Open3.capture3(ENV_LEAN, "lake", "env", "lean", v2_lean, chdir: ROOT)
  assert(status.success?, "extended Level 2 Lean compiles & runs: #{stdout}#{stderr}")
  assert(stdout.lines.map(&:strip).last(4) == ["true", "true", "true", "true"],
    "extended Level 2 transaction/coreCall/guard/raise checks passed: #{stdout}")

  # Fail-closed negative checks for Level 2
  bad_cases = [
    ["nested tx",
     "module Bad\n  def self.f\n    LeanRuby::Effects.transaction do\n      LeanRuby::Effects.transaction do\n        LeanRuby::Effects.db_execute(\"x\")\n      end\n    end\n  end\nend\n",
     "module Bad\n  def self.f: () -> void\nend\n",
     "nested"],
    ["unclosed begin",
     "module Bad\n  def self.f\n    LeanRuby::Effects.begin_transaction\n    nil\n  end\nend\n",
     "module Bad\n  def self.f: () -> void\nend\n",
     "leaves a database transaction open"],
    ["commit outside tx",
     "module Bad\n  def self.f\n    LeanRuby::Effects.commit_transaction\n    nil\n  end\nend\n",
     "module Bad\n  def self.f: () -> void\nend\n",
     "outside an active transaction"],
    ["loop rejected",
     "module Bad\n  def self.f(n)\n    while n > 0\n      n = n - 1\n    end\n    LeanRuby::Effects.read_clock\n  end\nend\n",
     "module Bad\n  def self.f: (Integer n) -> Integer\nend\n",
     "unsupported"]
  ]
  bad_cases.each_with_index do |(label, rb_src, rbs_src, expected_err), idx|
    rb_p = File.join(dir, "bad_#{idx}.rb")
    rbs_p = File.join(dir, "bad_#{idx}.rbs")
    File.write(rb_p, rb_src)
    File.write(rbs_p, rbs_src)
    _o, e, s = Open3.capture3(
      ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-effects",
      "--source", rb_p, "--rbs", rbs_p, chdir: ROOT
    )
    assert(!s.success? && e.downcase.include?(expected_err.downcase),
      "Level 2 rejects #{label} with '#{expected_err}', got: #{e}")
  end

  leave_sql_out = File.join(dir, "ImportedLeaveSqlEffects.lean")
  stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-effects",
    "--source", File.join(ROOT, "rails_example/app/effects/leave_sql_effects.rb"),
    "--rbs", File.join(ROOT, "rails_example/app/effects/leave_sql_effects.rbs"),
    "--out", leave_sql_out, chdir: ROOT
  )
  assert(status.success?, "leave_sql_effects import succeeds: #{stdout}#{stderr}")
  expected_leave_sql = File.read(File.join(ROOT, "Rails/ImportedLeaveSqlEffects.lean"), encoding: "UTF-8")
  actual_leave_sql = File.read(leave_sql_out, encoding: "UTF-8")
  assert(actual_leave_sql == expected_leave_sql, "Rails/ImportedLeaveSqlEffects.lean matches fresh import-ruby-effects output")
end

puts "LEVEL 2 RUBY EFFECT IMPORT PASSED (21 assertions)."
