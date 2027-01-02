# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # Issue #211: Rails PBT generation distribution, coverage-guided generation,
  # metamorphic relations, generated regression code execution, and fresh
  # subprocess replay stability / flaky isolation.
  #
  # All scope is finite and explicit.  The audit compares generated samples
  # against an independently enumerated finite domain; it never claims a
  # property for inputs outside that finite domain.
  module Gap211PbtReliability
    SCHEMA_VERSION = 1
    ISSUE_ID = 211
    PARENT_ISSUE_ID = 50
    WORK_IDS = %w[PBT7.C1 PBT7.C2 PBT7.C3 PBT7.C4].freeze
    REPORT_KIND = "rails_formal_gap_211_pbt_reliability"
    EVIDENCE_KIND = "rails_formal_gap_211_evidence"
    DEFAULT_SEED = 211
    DEFAULT_REPLAY_COUNT = 10
    MIN_RSPEC_REPLAY_COUNT = DEFAULT_REPLAY_COUNT
    BIAS_TOTAL_VARIATION_THRESHOLD = 0.20
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)

    CATEGORIES = %w[boundary nil_input exception invalid_input state_transition].freeze

    class SeededRandom
      def initialize(seed)
        @state = seed.to_i & 0xffffffff
        @state = 2_463_534_242 if @state.zero?
      end

      def next_u32
        value = @state
        value ^= (value << 13) & 0xffffffff
        value ^= value >> 17
        value ^= (value << 5) & 0xffffffff
        @state = value & 0xffffffff
        @state
      end

      def next_int(limit)
        raise ArgumentError, "limit must be a positive integer" unless limit.is_a?(Integer) && limit.positive?

        next_u32 % limit
      end

      def pick(array)
        array[next_int(array.length)]
      end
    end

    # ---- Independent finite domains ------------------------------------------------

    AUTH_ROLES = [nil, "bad", 0, 1, 2, 3].freeze
    AUTH_AMOUNTS = [nil, "bad", -1, 0, 1, 10, 100, 250, 251, 300, 375, 750, 751].freeze
    LEAVE_TOTALS = [nil, "bad", 0, 1, 2, 5].freeze
    LEAVE_USED = [0, 1, 2, 5].freeze
    LEAVE_REQUESTS = [nil, 0, 1, 2, 5].freeze
    RETRY_ROLES = [nil, 1, 2, 3].freeze
    RETRY_STATES = [nil, "pending", "approved", "rejected"].freeze
    RETRY_COUNTS = [0, 1, 2].freeze
    RETRY_AMOUNTS = [nil, 0, 1, 2].freeze

    DOMAIN_NAMES = %w[authorization leave_balance approval_retry].freeze

    module_function

    def canonicalize(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), memo|
          memo[key.to_s] = canonicalize(item)
        end.sort.to_h
      when Array
        value.map { |item| canonicalize(item) }
      else
        value
      end
    end

    def canonical_key(value)
      JSON.generate(canonicalize(value))
    end

    def stringify_keys(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, item), memo| memo[key.to_s] = stringify_keys(item) }
      when Array
        value.map { |item| stringify_keys(item) }
      else
        value
      end
    end

    def domain_names
      DOMAIN_NAMES.dup
    end

    def classify_input(domain, input)
      data = stringify_keys(input)
      categories = []
      case domain.to_s
      when "authorization"
        role = data["role"]
        amount = data["amount"]
        categories << "nil_input" if role.nil? || amount.nil?
        categories << "exception" if role == "bad" || amount == "bad"
        role_invalid = role.is_a?(Integer) && ![1, 2].include?(role)
        amount_invalid = amount.is_a?(Integer) && !amount.between?(1, 750)
        categories << "invalid_input" if role_invalid || amount_invalid
        if (amount.is_a?(Integer) && [0, 1, 250, 251, 375, 750, 751].include?(amount)) ||
           (role.is_a?(Integer) && [0, 3].include?(role))
          categories << "boundary"
        end
      when "leave_balance"
        total = data["total"]
        used = data["used"]
        amount = data["amount"]
        categories << "nil_input" if total.nil? || amount.nil? || used.nil?
        categories << "exception" if total == "bad"
        invalid = (used.is_a?(Integer) && total.is_a?(Integer) && used > total) ||
                  (amount.is_a?(Integer) && (amount <= 0 || amount > 750)) ||
                  (total.is_a?(Integer) && total.negative?) ||
                  (used.is_a?(Integer) && used.negative?)
        categories << "invalid_input" if invalid
        if (amount.is_a?(Integer) && amount == 1) ||
           (amount.is_a?(Integer) && amount == total.to_i - used.to_i) ||
           (used.is_a?(Integer) && total.is_a?(Integer) && used == total) ||
           (total.is_a?(Integer) && [0, 1].include?(total))
          categories << "boundary"
        end
      when "approval_retry"
        state = data["state"]
        role = data["role"]
        amount = data["amount"]
        retries = data["retries"]
        categories << "nil_input" if state.nil? || role.nil? || amount.nil?
        invalid = (role.is_a?(Integer) && ![1, 2].include?(role)) ||
                  (amount.is_a?(Integer) && (amount <= 0 || amount > 750)) ||
                  (state == "rejected")
        categories << "invalid_input" if invalid
        categories << "exception" if role == "bad" || state == "bad" || amount == "bad"
        categories << "boundary" if (retries.is_a?(Integer) && retries == 2) ||
                                    (amount.is_a?(Integer) && [1, 2].include?(amount))
        if %w[approved rejected].include?(state) || (retries.is_a?(Integer) && retries.positive?)
          categories << "state_transition"
        end
      else
        raise ArgumentError, "unknown domain #{domain.inspect}"
      end
      categories.uniq
    end

    # Independent exhaustive enumeration from the declared literal domains.
    def enumerate_domain(domain)
      case domain.to_s
      when "authorization"
        AUTH_ROLES.flat_map do |role|
          AUTH_AMOUNTS.map do |amount|
            {
              "role" => role,
              "amount" => amount,
              "total" => 5,
              "used" => 0,
              "action" => "approve",
              "already_approved" => false,
              "other_tenant_records" => 0
            }
          end
        end
      when "leave_balance"
        LEAVE_TOTALS.flat_map do |total|
          LEAVE_USED.flat_map do |used|
            LEAVE_REQUESTS.map do |amount|
              {
                "role" => 2,
                "amount" => amount,
                "total" => total,
                "used" => used,
                "action" => "approve",
                "already_approved" => false,
                "other_tenant_records" => 0
              }
            end
          end
        end
      when "approval_retry"
        RETRY_ROLES.flat_map do |role|
          RETRY_STATES.flat_map do |state|
            RETRY_COUNTS.flat_map do |retries|
              RETRY_AMOUNTS.map do |amount|
                {
                  "role" => role,
                  "state" => state,
                  "retries" => retries,
                  "amount" => amount,
                  "total" => 5,
                  "used" => state == "approved" ? 2 : 0,
                  "action" => state == "approved" ? "retry" : "approve",
                  "already_approved" => state == "approved",
                  "other_tenant_records" => 0
                }
              end
            end
          end
        end
      else
        raise ArgumentError, "unknown domain #{domain.inspect}"
      end
    end

    def valid_domain_input?(domain, input)
      data = stringify_keys(input)
      case domain.to_s
      when "authorization"
        role = data["role"]
        amount = data["amount"]
        total = data["total"]
        used = data["used"]
        role.is_a?(Integer) && [1, 2].include?(role) &&
          amount.is_a?(Integer) && amount.between?(1, 750) &&
          total.is_a?(Integer) && used.is_a?(Integer) && used >= 0 && total >= used
      when "leave_balance"
        total = data["total"]
        used = data["used"]
        amount = data["amount"]
        total.is_a?(Integer) && total >= 0 &&
          used.is_a?(Integer) && used >= 0 && used <= total &&
          amount.is_a?(Integer) && amount.between?(1, 750)
      when "approval_retry"
        role = data["role"]
        state = data["state"]
        retries = data["retries"]
        amount = data["amount"]
        total = data["total"]
        used = data["used"]
        role.is_a?(Integer) && [1, 2].include?(role) &&
          %w[pending approved].include?(state) &&
          retries.is_a?(Integer) && retries >= 0 &&
          amount.is_a?(Integer) && amount.between?(1, 750) &&
          total.is_a?(Integer) && used.is_a?(Integer) && used >= 0 && total >= used
      else
        false
      end
    end

    def sample_domain(domain, trials:, seed: DEFAULT_SEED, mode: :uniform)
      raise ArgumentError, "trials must be a positive integer" unless trials.is_a?(Integer) && trials.positive?

      domain = domain.to_s
      entries = enumerate_domain(domain)
      rng = SeededRandom.new(seed)
      pool = case mode.to_sym
             when :uniform
               entries
             when :biased
               entries.first([entries.length / 4, 1].max)
             when :boundary_excluding
               filtered = entries.reject { |entry| classify_input(domain, entry).include?("boundary") }
               filtered.empty? ? entries : filtered
             when :all_rejected
               filtered = entries.reject { |entry| valid_domain_input?(domain, entry) }
               filtered.empty? ? entries : filtered
             else
               raise ArgumentError, "unknown generation mode #{mode.inspect}"
             end
      Array.new(trials) { deep_copy(rng.pick(pool)) }
    end

    def deep_copy(value)
      Marshal.load(Marshal.dump(value))
    end

    def audit_samples(domain, samples, trials: nil)
      domain = domain.to_s
      entries = enumerate_domain(domain)
      domain_by_key = entries.to_h { |entry| [canonical_key(entry), entry] }
      attempts = trials.nil? ? samples.length : trials
      counts = Hash.new(0)
      category_attempts = Hash.new(0)
      category_accepted = Hash.new(0)
      category_rejected = Hash.new(0)
      accepted_count = 0
      rejected_count = 0
      unknown_count = 0
      exception_count = 0

      samples.each do |sample|
        key = canonical_key(sample)
        if !domain_by_key.key?(key)
          unknown_count += 1
          rejected_count += 1
          next
        end
        counts[key] += 1
        categories = classify_input(domain, sample)
        accepted = false
        if valid_domain_input?(domain, sample)
          begin
            evaluate_approval(sample)
            accepted = true
          rescue StandardError
            exception_count += 1
            accepted = false
          end
        elsif categories.include?("exception")
          exception_count += 1
        end
        if accepted
          accepted_count += 1
        else
          rejected_count += 1
        end
        categories.each do |category|
          category_attempts[category] += 1
          if accepted
            category_accepted[category] += 1
          else
            category_rejected[category] += 1
          end
        end
      end

      missing_entries = entries.reject { |entry| counts[canonical_key(entry)].positive? }
      unreached_categories = CATEGORIES.select do |category|
        entries.any? { |entry| classify_input(domain, entry).include?(category) } &&
          category_attempts[category].zero?
      end
      coverage = entries.empty? ? 0.0 : (entries.length - missing_entries.length).to_f / entries.length
      expected = entries.empty? || attempts.zero? ? 0.0 : attempts.to_f / entries.length
      total_variation = if entries.empty? || attempts.zero?
                          1.0
                        else
                          0.5 * entries.sum do |entry|
                            (counts[canonical_key(entry)].to_f / attempts - 1.0 / entries.length).abs
                          end
                        end
      biased = attempts.zero? || total_variation > BIAS_TOTAL_VARIATION_THRESHOLD
      all_rejected = attempts.positive? && accepted_count.zero?

      issues = []
      issues << "no_samples" if attempts.zero?
      issues << "all_samples_rejected" if all_rejected
      issues << "missing_domain_values" unless missing_entries.empty?
      unreached_categories.each { |category| issues << "unreached_category:#{category}" }
      issues << "distribution_bias" if biased && attempts.positive?
      issues << "unknown_samples_outside_domain" if unknown_count.positive?

      category_breakdown = CATEGORIES.to_h do |category|
        domain_values = entries.select { |entry| classify_input(domain, entry).include?(category) }
        unreached_in_category = domain_values.reject { |entry| counts[canonical_key(entry)].positive? }
        [
          category,
          {
            "domain_values" => domain_values.length,
            "attempted" => category_attempts[category],
            "accepted" => category_accepted[category],
            "rejected" => category_rejected[category],
            "unreached_values" => unreached_in_category.length
          }
        ]
      end

      frequencies = entries.each_with_object({}) do |entry, memo|
        key = canonical_key(entry)
        memo[key] = counts[key]
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_generation_audit",
        "criterion_id" => "PBT7.C1",
        "domain" => domain,
        "status" => issues.empty? ? "sufficient" : "insufficient",
        "domain_size" => entries.length,
        "attempted" => attempts,
        "sample_count" => samples.length,
        "accepted" => accepted_count,
        "rejected" => rejected_count,
        "exceptions" => exception_count,
        "unknown_samples" => unknown_count,
        "unreached_values" => missing_entries.length,
        "unreached_domain_keys" => missing_entries.map { |entry| canonical_key(entry) },
        "unreached_categories" => unreached_categories,
        "coverage" => coverage.round(6),
        "uniform_expected_count" => expected.round(6),
        "total_variation_distance" => total_variation.round(6),
        "bias_threshold" => BIAS_TOTAL_VARIATION_THRESHOLD,
        "biased" => biased,
        "all_samples_rejected" => all_rejected,
        "categories" => category_breakdown,
        "frequencies" => frequencies,
        "issues" => issues
      }
    end

    def audit_domain(domain, trials: nil, seed: DEFAULT_SEED)
      domain = domain.to_s
      domain_size = enumerate_domain(domain).length
      count = trials || [domain_size * 30, 300].max
      positive = audit_samples(domain, sample_domain(domain, trials: count, seed: seed, mode: :uniform),
                               trials: count)
      boundary_excluding_samples = sample_domain(domain, trials: count, seed: seed, mode: :boundary_excluding)
      boundary_excluding = audit_samples(domain, boundary_excluding_samples, trials: count)
      all_rejected_samples = sample_domain(domain, trials: count, seed: seed, mode: :all_rejected)
      all_rejected = audit_samples(domain, all_rejected_samples, trials: count)
      biased_samples = sample_domain(domain, trials: count, seed: seed, mode: :biased)
      biased = audit_samples(domain, biased_samples, trials: count)

      checks = {
        "positive_uniform_sufficient" => positive["status"] == "sufficient",
        "boundary_excluding_detected" => boundary_excluding["status"] == "insufficient" &&
                                         boundary_excluding["issues"].include?("missing_domain_values"),
        "all_rejected_detected" => all_rejected["status"] == "insufficient" &&
                                   all_rejected["all_samples_rejected"] &&
                                   all_rejected["issues"].include?("all_samples_rejected"),
        "biased_detected" => biased["status"] == "insufficient" &&
                             biased["issues"].include?("distribution_bias")
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_domain_audit",
        "criterion_id" => "PBT7.C1",
        "domain" => domain,
        "seed" => seed,
        "trials" => count,
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "positive" => positive,
        "negative_controls" => {
          "boundary_excluding" => boundary_excluding,
          "all_rejected" => all_rejected,
          "biased" => biased
        }
      }
    end

    def generation_audit_suite(seed: DEFAULT_SEED, trials: nil)
      domains = DOMAIN_NAMES.to_h do |domain|
        [domain, audit_domain(domain, trials: trials, seed: seed)]
      end
      checks = domains.transform_values { |report| report["status"] == "verified" }
      status = checks.values.all? ? "verified" : "rejected"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "criterion_id" => "PBT7.C1",
        "seed" => seed,
        "status" => status,
        "status_category" => status,
        "checks" => checks,
        "domains" => domains,
        "finite_scope_note" => "Results apply only to the explicitly enumerated finite domains; no generalization outside them is claimed."
      }
    end

    # ---- Reference approval model and coverage-guided generation -------------------

    def outcome(allowed, approved, used, decision)
      {
        "allowed" => allowed,
        "approved" => approved,
        "used" => used,
        "decision" => decision
      }
    end

    def evaluate_approval(input, mutation: nil)
      data = stringify_keys(input)
      role = data["role"]
      amount = data["amount"]
      total = data["total"]
      used = data["used"]
      action = (data["action"] || "approve").to_s
      already = data["already_approved"] == true
      other_tenant_records = data["other_tenant_records"].to_i
      %w[role amount total used].each do |field|
        value = data[field]
        unless value.nil? || value.is_a?(Integer)
          raise ArgumentError, "#{field} must be an Integer or nil"
        end
      end
      if role.nil? || amount.nil? || total.nil? || used.nil?
        return outcome(false, false, used.to_i, "invalid_nil_input")
      end
      if total.negative? || used.negative? || used > total
        return outcome(false, false, used, "db_constraint_violation")
      end

      allowed = [1, 2].include?(role) && amount.between?(1, 750)
      return outcome(false, false, used, "authorization_denied") unless allowed

      policy_allowed = if mutation.to_s == "non_monotonic_approval"
                         role == 2 || amount > 250
                       else
                         role == 2 || amount <= 250
                       end

      if other_tenant_records.positive? && mutation.to_s == "other_tenant_leak"
        return outcome(true, false, used, "other_tenant_contaminated")
      end

      case action
      when "add_other_tenant"
        return outcome(true, already, used, "other_tenant_added")
      when "request"
        return outcome(false, false, used, "pending_created")
      when "retry"
        if already
          used_after = mutation.to_s == "retry_double_charge" ? used + amount : used
          decision = mutation.to_s == "retry_double_charge" ? "retry_idempotent_bug" : "retry_idempotent"
          return outcome(true, true, used_after, decision)
        end
      when "approve"
        # handled below
      else
        return outcome(false, false, used, "unknown_action")
      end

      if already
        used_after = mutation.to_s == "retry_double_charge" ? used + amount : used
        decision = mutation.to_s == "retry_double_charge" ? "retry_idempotent_bug" : "retry_idempotent"
        return outcome(true, true, used_after, decision)
      end
      return outcome(true, false, used, "approval_policy_denied") unless policy_allowed
      return outcome(true, false, used, "insufficient_balance") if amount > total - used

      outcome(true, true, used + amount, "approved")
    end

    BRANCH_CATEGORIES = {
      "invalid_input" => "branch",
      "authorization_denied" => "branch",
      "authorization_allowed" => "branch",
      "pending_created" => "branch",
      "approval_role_denied" => "branch",
      "balance_exact_boundary" => "boundary",
      "balance_insufficient" => "boundary",
      "approval_balance_denied" => "branch",
      "approved_first" => "state_transition",
      "retry_idempotent" => "state_transition",
      "other_tenant_added" => "state_transition"
    }.freeze
    BRANCH_NAMES = BRANCH_CATEGORIES.keys.freeze

    def branch_trace(input)
      data = stringify_keys(input)
      branches = []
      role = data["role"]
      amount = data["amount"]
      total = data["total"].to_i
      used = data["used"].to_i
      if role.nil? || amount.nil? || !role.is_a?(Integer) || !amount.is_a?(Integer)
        return { "branches" => ["invalid_input"], "decision" => "invalid_input" }
      end
      allowed = [1, 2].include?(role) && amount.between?(1, 750)
      unless allowed
        return { "branches" => ["authorization_denied"], "decision" => "authorization_denied" }
      end

      branches << "authorization_allowed"
      remaining = total - used
      if amount == remaining
        branches << "balance_exact_boundary"
      elsif amount > remaining
        branches << "balance_insufficient"
      end
      action = (data["action"] || "approve").to_s
      already = data["already_approved"] == true
      case action
      when "request"
        branches << "pending_created"
      when "add_other_tenant"
        branches << "other_tenant_added"
      when "retry", "approve"
        if already
          branches << "retry_idempotent"
        elsif !(role == 2 || amount <= 250)
          branches << "approval_role_denied"
        elsif amount > remaining
          branches << "approval_balance_denied"
        else
          branches << "approved_first"
        end
      else
        branches << "invalid_input"
      end
      { "branches" => branches.uniq, "decision" => branches.last }
    end

    def guided_input_for(branch)
      base = {
        "role" => 2,
        "amount" => 2,
        "total" => 5,
        "used" => 0,
        "action" => "approve",
        "already_approved" => false,
        "other_tenant_records" => 0
      }
      case branch
      when "invalid_input"
        base.merge("role" => nil)
      when "authorization_denied"
        base.merge("role" => 3)
      when "authorization_allowed"
        base.merge("role" => 2, "amount" => 2, "total" => 5, "used" => 0)
      when "pending_created"
        base.merge("action" => "request")
      when "approval_role_denied"
        base.merge("role" => 1, "amount" => 300, "total" => 500, "used" => 0)
      when "balance_exact_boundary"
        base.merge("role" => 2, "amount" => 5, "total" => 5, "used" => 0)
      when "balance_insufficient"
        base.merge("role" => 2, "amount" => 6, "total" => 5, "used" => 0)
      when "approval_balance_denied"
        base.merge("role" => 1, "amount" => 6, "total" => 5, "used" => 0)
      when "approved_first"
        base.merge("role" => 2, "amount" => 2, "total" => 5, "used" => 0)
      when "retry_idempotent"
        base.merge("role" => 2, "amount" => 2, "total" => 5, "used" => 2,
                   "action" => "retry", "already_approved" => true)
      when "other_tenant_added"
        base.merge("role" => 2, "amount" => 2, "total" => 5, "used" => 0,
                   "action" => "add_other_tenant")
      else
        base
      end
    end

    NORMAL_COVERAGE_DOMAIN = {
      "role" => [1, 2],
      "amount" => [15, 120, 400],
      "total" => [10, 20],
      "used" => [0],
      "action" => %w[approve request],
      "already_approved" => [false],
      "other_tenant_records" => [0]
    }.freeze

    def normal_coverage_inputs
      keys = NORMAL_COVERAGE_DOMAIN.keys
      lists = keys.map { |key| NORMAL_COVERAGE_DOMAIN.fetch(key) }
      lists.first.product(*lists.drop(1)).map do |values|
        keys.each_with_index.to_h { |key, index| [key, values[index]] }
      end
    end

    def run_coverage_generation(mode:, budget:, seed: DEFAULT_SEED)
      raise ArgumentError, "budget must be a positive integer" unless budget.is_a?(Integer) && budget.positive?

      rng = SeededRandom.new(seed)
      normal_inputs = normal_coverage_inputs
      covered = []
      attempts = []
      budget.times do |index|
        input = if mode.to_sym == :coverage_guided
                  uncovered = BRANCH_NAMES - covered
                  target = uncovered.empty? ? BRANCH_NAMES[index % BRANCH_NAMES.length] : uncovered.first
                  guided_input_for(target)
                else
                  deep_copy(rng.pick(normal_inputs))
                end
        trace = branch_trace(input)
        covered = (covered + trace.fetch("branches")).uniq
        attempts << { "index" => index, "input" => input, "branches" => trace.fetch("branches") }
      end

      categories = %w[branch boundary state_transition].to_h do |category|
        total = BRANCH_NAMES.count { |name| BRANCH_CATEGORIES.fetch(name) == category }
        hit = BRANCH_NAMES.count do |name|
          BRANCH_CATEGORIES.fetch(name) == category && covered.include?(name)
        end
        [
          category,
          {
            "covered" => hit,
            "total" => total,
            "ratio" => total.zero? ? 1.0 : (hit.to_f / total).round(6)
          }
        ]
      end
      covered_count = BRANCH_NAMES.count { |name| covered.include?(name) }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_coverage_run",
        "criterion_id" => "PBT7.C2",
        "mode" => mode.to_s,
        "seed" => seed,
        "budget" => budget,
        "attempted" => attempts.length,
        "covered_branches" => BRANCH_NAMES.select { |name| covered.include?(name) },
        "uncovered_branches" => BRANCH_NAMES.reject { |name| covered.include?(name) },
        "total_coverage" => (covered_count.to_f / BRANCH_NAMES.length).round(6),
        "categories" => categories,
        "attempts" => attempts
      }
    end

    def coverage_comparison(budget: 60, seed: DEFAULT_SEED)
      random = run_coverage_generation(mode: :random, budget: budget, seed: seed)
      guided = run_coverage_generation(mode: :coverage_guided, budget: budget, seed: seed)
      checks = {
        "same_budget" => random["budget"] == guided["budget"],
        "guided_covers_all_branches" => guided["total_coverage"] == 1.0 &&
                                        guided["uncovered_branches"].empty?,
        "guided_strictly_better_than_random" => guided["total_coverage"] > random["total_coverage"],
        "guided_boundary_coverage_complete" => guided.dig("categories", "boundary", "ratio") == 1.0,
        "guided_state_transition_coverage_complete" =>
          guided.dig("categories", "state_transition", "ratio") == 1.0
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_coverage_comparison",
        "criterion_id" => "PBT7.C2",
        "issue_id" => ISSUE_ID,
        "seed" => seed,
        "budget" => budget,
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "random" => random,
        "coverage_guided" => guided,
        "coverage_delta" => (guided["total_coverage"] - random["total_coverage"]).round(6)
      }
    end

    # ---- Metamorphic relations ------------------------------------------------------

    METAMORPHIC_RELATIONS = {
      "retry_consumption_invariant" => {
        "criterion_id" => "PBT7.C2-M1",
        "kind" => "invariant",
        "premise" => "request is already approved; retry repeats the same approve operation with the same amount and balance",
        "transformation" => "replay approve as retry on the post-approval state",
        "expected_relation" => "used leave after retry equals used leave after the first approval and approved remains true"
      },
      "other_tenant_isolation" => {
        "criterion_id" => "PBT7.C2-M2",
        "kind" => "equivalence",
        "premise" => "adding a record for an unrelated other tenant does not participate in the target tenant's approval",
        "transformation" => "increment unrelated other_tenant_records from 0 to 1",
        "expected_relation" => "target tenant approved, used, and decision are equivalent before and after the unrelated insert"
      },
      "authorization_amount_monotonic" => {
        "criterion_id" => "PBT7.C2-M3",
        "kind" => "monotonic",
        "premise" => "same role, total, used, and approve action; amounts are within the finite range 1..750",
        "transformation" => "increase requested amount across the 250/251 boundary",
        "expected_relation" => "if approval succeeds at a larger amount then it succeeds at every smaller amount"
      }
    }.freeze
    METAMORPHIC_KINDS = %w[invariant monotonic equivalence].freeze
    METAMORPHIC_MUTANTS = {
      "retry_double_charge" => "retry_consumption_invariant",
      "other_tenant_leak" => "other_tenant_isolation",
      "non_monotonic_approval" => "authorization_amount_monotonic"
    }.freeze

    def metamorphic_relation_results(mutation: nil)
      mutation_name = mutation&.to_s

      base_retry = {
        "role" => 2, "amount" => 2, "total" => 5, "used" => 0,
        "action" => "approve", "already_approved" => false, "other_tenant_records" => 0
      }
      first = evaluate_approval(base_retry, mutation: mutation_name)
      retry_input = base_retry.merge(
        "action" => "retry", "already_approved" => true, "used" => first["used"]
      )
      second = evaluate_approval(retry_input, mutation: mutation_name)
      retry_violations = if first["approved"] == true && second["approved"] == true &&
                            second["used"] == first["used"]
                           []
                         else
                           [{
                             "relation_id" => "retry_consumption_invariant",
                             "kind" => "invariant",
                             "input" => base_retry,
                             "transformed_input" => retry_input,
                             "expected" => { "approved" => true, "used" => first["used"] },
                             "observed" => { "approved" => second["approved"], "used" => second["used"] }
                           }]
                         end

      base_isolation = {
        "role" => 2, "amount" => 2, "total" => 5, "used" => 0,
        "action" => "approve", "already_approved" => false, "other_tenant_records" => 0
      }
      before = evaluate_approval(base_isolation, mutation: mutation_name)
      transformed_isolation = base_isolation.merge("other_tenant_records" => 1)
      after = evaluate_approval(transformed_isolation, mutation: mutation_name)
      isolate_fields = %w[allowed approved used decision]
      isolation_violations = if isolate_fields.all? { |field| before[field] == after[field] }
                               []
                             else
                               [{
                                 "relation_id" => "other_tenant_isolation",
                                 "kind" => "equivalence",
                                 "input" => base_isolation,
                                 "transformed_input" => transformed_isolation,
                                 "expected" => before.slice(*isolate_fields),
                                 "observed" => after.slice(*isolate_fields)
                               }]
                             end

      amounts = [1, 125, 250, 251, 375, 750]
      monotonic_results = amounts.map do |amount|
        evaluate_approval(
          {
            "role" => 1, "amount" => amount, "total" => 1000, "used" => 0,
            "action" => "approve", "already_approved" => false, "other_tenant_records" => 0
          },
          mutation: mutation_name
        )
      end
      monotonic_violations = []
      monotonic_results.each_with_index do |larger, index|
        next unless larger["approved"] == true

        (0...index).each do |smaller_index|
          smaller = monotonic_results[smaller_index]
          next if smaller["approved"] == true

          monotonic_violations << {
            "relation_id" => "authorization_amount_monotonic",
            "kind" => "monotonic",
            "input" => { "role" => 1, "amount" => amounts[smaller_index] },
            "transformed_input" => { "role" => 1, "amount" => amounts[index] },
            "expected" => { "larger_approved_implies_smaller_approved" => true },
            "observed" => {
              "smaller_amount" => amounts[smaller_index],
              "smaller_approved" => false,
              "larger_amount" => amounts[index],
              "larger_approved" => true
            }
          }
        end
      end

      [
        {
          "relation_id" => "retry_consumption_invariant",
          "kind" => "invariant",
          "status" => retry_violations.empty? ? "passed" : "failed",
          "checks" => 1,
          "violations" => retry_violations
        },
        {
          "relation_id" => "other_tenant_isolation",
          "kind" => "equivalence",
          "status" => isolation_violations.empty? ? "passed" : "failed",
          "checks" => 1,
          "violations" => isolation_violations
        },
        {
          "relation_id" => "authorization_amount_monotonic",
          "kind" => "monotonic",
          "status" => monotonic_violations.empty? ? "passed" : "failed",
          "checks" => amounts.length,
          "violations" => monotonic_violations
        }
      ]
    end

    def run_metamorphic_suite(mutation: nil)
      relations = metamorphic_relation_results(mutation: mutation)
      violations = relations.flat_map { |relation| relation.fetch("violations") }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_metamorphic_suite",
        "criterion_id" => "PBT7.C2",
        "mutation" => mutation.nil? ? "none" : mutation.to_s,
        "status" => violations.empty? ? "passed" : "failed",
        "registered_relations" => METAMORPHIC_RELATIONS,
        "registered_kinds" => METAMORPHIC_KINDS.dup,
        "relations" => relations,
        "violation_count" => violations.length,
        "violations" => violations
      }
    end

    def run_subprocess(command, chdir:, env: {}, timeout: 30)
      stdout = +""
      stderr = +""
      pid = nil
      exit_code = nil
      timed_out = false
      started = Time.now.utc
      begin
        Open3.popen3(env, *command, chdir: chdir) do |stdin, out, err, wait|
          pid = wait.pid
          stdin.close
          readers = [
            Thread.new { stdout << out.read },
            Thread.new { stderr << err.read }
          ]
          deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout
          loop do
            if wait.join(0.05)
              exit_code = wait.value.exitstatus
              break
            end
            next unless Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline

            timed_out = true
            begin
              if Gem.win_platform?
                system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
              else
                Process.kill("KILL", pid)
              end
            rescue StandardError
              nil
            end
            wait.join(1)
            break
          end
          readers.each do |reader|
            reader.join(2)
            reader.kill if reader.alive?
            reader.join(1)
          end
        end
      rescue StandardError => error
        return {
          "command" => command,
          "pid" => pid,
          "exit_code" => nil,
          "timed_out" => false,
          "spawn_error" => "#{error.class}: #{error.message}",
          "stdout" => stdout,
          "stderr" => stderr,
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
          "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
          "duration_seconds" => (Time.now.utc - started).round(3)
        }
      end
      {
        "command" => command,
        "pid" => pid,
        "exit_code" => exit_code,
        "timed_out" => timed_out,
        "spawn_error" => nil,
        "stdout" => stdout,
        "stderr" => stderr,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "duration_seconds" => (Time.now.utc - started).round(3)
      }
    end

    def differential_rails_retry(root: REPOSITORY_ROOT, timeout: 30)
      root = File.expand_path(root)
      script = File.join(root, "rails_example/test/replay_leave_trace.rb")
      unless File.file?(script)
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_211_rails_differential",
          "criterion_id" => "PBT7.C2",
          "status" => "blocked",
          "reason" => "missing_file",
          "script" => script
        }
      end
      actions = [
        { "type" => "create_request", "request_id" => 1, "actor_id" => 1, "employee_id" => 1,
          "idempotency_key" => "gap211-retry", "days" => 2 },
        { "type" => "approve", "request_id" => 1, "actor_id" => 10, "days" => 2 },
        { "type" => "approve", "request_id" => 1, "actor_id" => 10, "days" => 2 }
      ]
      command = [
        RbConfig.ruby, script,
        "--actions", JSON.generate(actions),
        "--total", "5",
        "--expected-used", "2",
        "--expected-status", "200"
      ]
      result = run_subprocess(command, chdir: root, env: {}, timeout: timeout)
      final = nil
      result.fetch("stdout").lines.reverse_each do |line|
        stripped = line.strip
        next unless stripped.start_with?("{")

        begin
          parsed = JSON.parse(stripped)
          if parsed["result"] == "replayed"
            final = parsed
            break
          end
        rescue JSON::ParserError
          next
        end
      end
      base = evaluate_approval(
        { "role" => 2, "amount" => 2, "total" => 5, "used" => 0, "action" => "approve",
          "already_approved" => false, "other_tenant_records" => 0 }
      )
      retry_result = evaluate_approval(
        { "role" => 2, "amount" => 2, "total" => 5, "used" => base["used"], "action" => "retry",
          "already_approved" => true, "other_tenant_records" => 0 }
      )
      expected = {
        "used" => retry_result["used"],
        "last_status" => retry_result["approved"] ? 200 : 422
      }
      observed = if final
                   { "used" => final["used"], "last_status" => final["last_status"] }
                 else
                   nil
                 end
      checks = {
        "exit_code_zero" => result["exit_code"] == 0,
        "final_result_present" => !final.nil?,
        "used_matches_reference" => !observed.nil? && observed["used"] == expected["used"],
        "status_matches_reference" => !observed.nil? && observed["last_status"] == expected["last_status"]
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_rails_differential",
        "criterion_id" => "PBT7.C2",
        "status" => checks.values.all? ? "agree" : "failed",
        "checks" => checks,
        "expected" => expected,
        "observed" => observed,
        "command" => command.map { |part| part == script ? "rails_example/test/replay_leave_trace.rb" : part },
        "exit_code" => result["exit_code"],
        "timed_out" => result["timed_out"],
        "stdout_sha256" => result["stdout_sha256"],
        "stderr_sha256" => result["stderr_sha256"],
        "script_sha256" => Digest::SHA256.hexdigest(File.binread(script).gsub("\r\n", "\n")),
        "tool_versions" => { "ruby" => RUBY_DESCRIPTION },
        "note" => "Real rails_example controller execution through the checked-in ActionController shim compared with the independent reference model."
      }
    end

    def metamorphic_verification(seed: DEFAULT_SEED, root: REPOSITORY_ROOT)
      reference = run_metamorphic_suite(mutation: nil)
      mutants = METAMORPHIC_MUTANTS.to_h do |mutation, expected_relation|
        suite = run_metamorphic_suite(mutation: mutation)
        detected = suite["status"] == "failed" &&
                   suite["violations"].any? { |entry| entry["relation_id"] == expected_relation }
        [mutation, { "expected_relation" => expected_relation, "detected" => detected, "suite" => suite }]
      end
      rails = differential_rails_retry(root: root)
      checks = {
        "reference_passes" => reference["status"] == "passed",
        "all_mutants_detected" => mutants.values.all? { |entry| entry["detected"] },
        "rails_differential_agrees" => rails["status"] == "agree"
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "criterion_id" => "PBT7.C2",
        "seed" => seed,
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "reference" => reference,
        "mutants" => mutants,
        "rails_differential" => rails
      }
    end

    # ---- Counterexample shrink, generated regression, replay stability -------------

    REGRESSION_PROPERTY = "approval_retry_consumption_invariant"

    def retry_property_violated?(input, mutation)
      expected = evaluate_approval(input)
      observed = evaluate_approval(input, mutation: mutation)
      expected["approved"] == true &&
        (observed["used"] != expected["used"] || observed["decision"] != expected["decision"])
    rescue StandardError
      false
    end

    def shrink_candidates(input)
      data = stringify_keys(input)
      candidates = []
      if data["amount"].is_a?(Integer) && data["amount"] > 1
        candidates << data.merge("amount" => 1)
      end
      if data["used"].is_a?(Integer) && data["used"].positive?
        candidates << data.merge("used" => 0)
      end
      if data["total"].is_a?(Integer) && data["amount"].is_a?(Integer)
        minimum_total = [data["amount"].to_i, data["used"].to_i + data["amount"].to_i].max
        candidates << data.merge("total" => minimum_total) if minimum_total < data["total"]
      end
      if [2, 3].include?(data["role"])
        candidates << data.merge("role" => 1)
      end
      if data["other_tenant_records"].is_a?(Integer) && data["other_tenant_records"].positive?
        candidates << data.merge("other_tenant_records" => 0)
      end
      candidates
    end

    def find_counterexample(mutation: :retry_double_charge, seed: DEFAULT_SEED, budget: 200)
      raise ArgumentError, "budget must be a positive integer" unless budget.is_a?(Integer) && budget.positive?

      mutation_name = mutation.to_s
      rng = SeededRandom.new(seed)
      found = nil
      budget.times do
        input = {
          "role" => rng.pick([1, 2]),
          "amount" => rng.pick([1, 2, 3]),
          "total" => rng.pick([2, 5]),
          "used" => 0,
          "action" => "retry",
          "already_approved" => true,
          "other_tenant_records" => 0
        }
        if retry_property_violated?(input, mutation_name)
          found = input
          break
        end
      end
      unless found
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_211_counterexample",
          "criterion_id" => "PBT7.C3",
          "status" => "no_counterexample",
          "mutation" => mutation_name,
          "seed" => seed
        }
      end

      original = deep_copy(found)
      trace = [canonical_key(original)]
      current = original
      loop do
        candidate = shrink_candidates(current).find { |entry| retry_property_violated?(entry, mutation_name) }
        break unless candidate

        current = candidate
        trace << canonical_key(current)
      end
      expected = evaluate_approval(current)
      observed = evaluate_approval(current, mutation: mutation_name)
      digest = Digest::SHA256.hexdigest(JSON.generate([mutation_name, current]))[0, 12]
      environment = {
        "db_initial_state" => {
          "total" => current["total"],
          "used" => current["used"],
          "already_approved" => current["already_approved"],
          "other_tenant_records" => current["other_tenant_records"]
        },
        "clock" => "2026-12-16T00:00:00Z",
        "random_seed" => seed,
        "external_response" => "approval_service=approved",
        "operation_order" => %w[create_request approve retry_approve]
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_counterexample",
        "criterion_id" => "PBT7.C3",
        "status" => "reproduced",
        "id" => "gap211-retry-#{digest}",
        "property" => REGRESSION_PROPERTY,
        "mutation" => mutation_name,
        "seed" => seed,
        "input" => current,
        "original_input" => original,
        "expected" => expected,
        "observed" => observed,
        "violation" => "property violation #{digest}: expected used #{expected['used']} but got #{observed['used']}",
        "shrink" => {
          "original_input" => original,
          "shrunk_input" => current,
          "trace" => trace,
          "trace_length" => trace.length,
          "strictly_reduced" => trace.length > 1
        },
        "environment" => environment,
        "reproduced" => retry_property_violated?(current, mutation_name)
      }
    end

    def target_source(mode)
      mode = mode.to_sym
      branch_lines = case mode
                     when :fixed
                       "        used_after = used"
                     when :buggy
                       "        used_after = used + amount"
                     when :flaky
                       <<~'FLAKY'.chomp
                                   path = ENV["GAP211_FLAKY_COUNTER"]
                                   count = path && File.exist?(path) ? File.read(path).to_i : 0
                                   File.write(path, (count + 1).to_s) if path
                                   used_after = count.even? ? used + amount : used
                       FLAKY
                     when :clock_sensitive
                       <<~'CLOCK'.chomp
                                   clock = ENV["GAP211_CLOCK"]
                                   snapshot = environment["clock"]
                                   used_after = clock.nil? || snapshot.nil? || clock == snapshot ? used + amount : used
                       CLOCK
                     else
                       raise ArgumentError, "unknown target source mode #{mode.inspect}"
                     end
      <<~RUBY
        # frozen_string_literal: true
        module Gap211Target
          module_function

          def call(input, environment = {})
            role = input["role"]
            amount = input["amount"].to_i
            total = input["total"].to_i
            used = input["used"].to_i
            action = (input["action"] || "approve").to_s
            already = input["already_approved"] == true
            allowed = [1, 2].include?(role) && amount >= 1 && amount <= 750 && used >= 0 && used <= total
            policy = role == 2 || amount <= 250
            sufficient = amount <= total - used
            if !allowed
              {"allowed" => false, "approved" => false, "used" => used, "decision" => "authorization_denied"}
            elsif action == "retry" || already
        #{branch_lines}
              {"allowed" => true, "approved" => true, "used" => used_after, "decision" => "retry_idempotent"}
            elsif action == "add_other_tenant"
              {"allowed" => true, "approved" => already, "used" => used, "decision" => "other_tenant_added"}
            elsif action == "request"
              {"allowed" => true, "approved" => false, "used" => used, "decision" => "pending_created"}
            elsif !policy
              {"allowed" => true, "approved" => false, "used" => used, "decision" => "approval_policy_denied"}
            elsif !sufficient
              {"allowed" => true, "approved" => false, "used" => used, "decision" => "insufficient_balance"}
            else
              {"allowed" => true, "approved" => true, "used" => used + amount, "decision" => "approved"}
            end
          end
        end
      RUBY
    end

    def generate_regression_test(counterexample, format: :minitest, target_require: "./target",
                                 target_module: "Gap211Target", target_method: "call")
      input_literal = JSON.generate(counterexample.fetch("input")).inspect
      environment_literal = JSON.generate(counterexample.fetch("environment")).inspect
      expected_literal = JSON.generate(counterexample.fetch("expected")).inspect
      id = counterexample.fetch("id").to_s
      property = counterexample.fetch("property", REGRESSION_PROPERTY).to_s
      expected_used = counterexample.dig("expected", "used")
      case format.to_sym
      when :minitest
        <<~RUBY
          # frozen_string_literal: true
          # Generated by lib/rails_formal/gap_211_pbt_reliability.rb from a shrunk counterexample.
          require "json"
          require "minitest/autorun"
          require_relative #{target_require.inspect}

          class Gap211GeneratedRegressionTest < Minitest::Test
            INPUT = JSON.parse(#{input_literal})
            ENVIRONMENT = JSON.parse(#{environment_literal})
            EXPECTED = JSON.parse(#{expected_literal})
            COUNTEREXAMPLE_ID = #{id.inspect}
            PROPERTY = #{property.inspect}

            def test_reproduces_counterexample_and_passes_after_fix
              input = Marshal.load(Marshal.dump(INPUT))
              environment = Marshal.load(Marshal.dump(ENVIRONMENT))
              result = #{target_module}.#{target_method}(input, environment)
              assert_equal true, result["approved"],
                "property violation #{id}: approved expected true but got " + result["approved"].inspect
              assert_equal EXPECTED["used"], result["used"],
                "property violation #{id}: expected used #{expected_used} but got " + result["used"].inspect
            end
          end
        RUBY
      when :rspec
        <<~RUBY
          # frozen_string_literal: true
          # Generated by lib/rails_formal/gap_211_pbt_reliability.rb from a shrunk counterexample.
          require "json"
          require_relative #{target_require.inspect}

          RSpec.describe "Gap211 generated regression #{id}" do
            INPUT = JSON.parse(#{input_literal})
            ENVIRONMENT = JSON.parse(#{environment_literal})
            EXPECTED = JSON.parse(#{expected_literal})
            COUNTEREXAMPLE_ID = #{id.inspect}
            PROPERTY = #{property.inspect}

            it "reproduces the counterexample and passes after the fix" do
              input = Marshal.load(Marshal.dump(INPUT))
              environment = Marshal.load(Marshal.dump(ENVIRONMENT))
              result = #{target_module}.#{target_method}(input, environment)
              expect(result["approved"]).to eq(true),
                "property violation #{id}: approved expected true but got " + result["approved"].inspect
              expect(result["used"]).to eq(EXPECTED["used"]),
                "property violation #{id}: expected used #{expected_used} but got " + result["used"].inspect
            end
          end
        RUBY
      else
        raise ArgumentError, "unknown regression format #{format.inspect}"
      end
    end

    def extract_failure_signature(output)
      text = output.to_s
      match = text.match(/property violation [^\r\n]+/)
      return match[0].strip if match

      match = text.match(/expected used \d+ but got \d+/)
      match ? match[0] : nil
    end

    def evaluate_generated_regression(counterexample, format: :minitest, target_source:, timeout: 30, env: {})
      format = format.to_sym
      source = generate_regression_test(counterexample, format: format)
      Dir.mktmpdir("gap211-regression-") do |directory|
        File.write(File.join(directory, "target.rb"), target_source, encoding: "utf-8")
        if format == :minitest
          File.write(File.join(directory, "generated_test.rb"), source, encoding: "utf-8")
          result = run_subprocess([RbConfig.ruby, "generated_test.rb"], chdir: directory, env: env, timeout: timeout)
          combined = result["stdout"] + result["stderr"]
          status = if result["timed_out"]
                     "timeout"
                   elsif result["exit_code"] == 0
                     "passed"
                   else
                     "failed"
                   end
          return {
            "schema_version" => SCHEMA_VERSION,
            "kind" => "rails_formal_gap_211_generated_regression_evaluation",
            "criterion_id" => "PBT7.C3",
            "format" => "minitest",
            "status" => status,
            "exit_code" => result["exit_code"],
            "timed_out" => result["timed_out"],
            "pid" => result["pid"],
            "failure_signature" => extract_failure_signature(combined),
            "output" => combined.lines.last(30).join,
            "output_sha256" => Digest::SHA256.hexdigest(combined),
            "target_sha256" => Digest::SHA256.hexdigest(target_source),
            "generated_source" => source
          }
        else
          File.write(File.join(directory, "generated_spec.rb"), source, encoding: "utf-8")
          syntax = run_subprocess([RbConfig.ruby, "-c", "generated_spec.rb"], chdir: directory, env: env,
                                  timeout: timeout)
          syntax_ok = syntax["exit_code"] == 0
          rspec_bin = begin
            Gem.bin_path("rspec-core", "rspec")
          rescue StandardError, LoadError
            nil
          end
          if syntax_ok && rspec_bin
            result = run_subprocess([RbConfig.ruby, rspec_bin, "generated_spec.rb"], chdir: directory,
                                    env: env, timeout: timeout)
            combined = result["stdout"] + result["stderr"]
            status = if result["timed_out"]
                       "timeout"
                     elsif result["exit_code"] == 0
                       "passed"
                     else
                       "failed"
                     end
            return {
              "schema_version" => SCHEMA_VERSION,
              "kind" => "rails_formal_gap_211_generated_regression_evaluation",
              "criterion_id" => "PBT7.C3",
              "format" => "rspec",
              "status" => status,
              "rspec_available" => true,
              "rspec_source_sha256" => Digest::SHA256.hexdigest(source),
              "subprocess_executed" => result["spawn_error"].nil? && result["pid"].is_a?(Integer) &&
                                       result["pid"].positive?,
              "exit_code" => result["exit_code"],
              "timed_out" => result["timed_out"],
              "pid" => result["pid"],
              "failure_signature" => extract_failure_signature(combined),
              "output" => combined.lines.last(30).join,
              "output_sha256" => Digest::SHA256.hexdigest(combined),
              "target_sha256" => Digest::SHA256.hexdigest(target_source),
              "generated_source" => source
            }
          end
          {
            "schema_version" => SCHEMA_VERSION,
            "kind" => "rails_formal_gap_211_generated_regression_evaluation",
            "criterion_id" => "PBT7.C3",
            "format" => "rspec",
            "status" => syntax_ok ? "syntax_verified" : "failed",
            "rspec_available" => !rspec_bin.nil?,
            "rspec_source_sha256" => Digest::SHA256.hexdigest(source),
            "subprocess_executed" => false,
            "exit_code" => syntax["exit_code"],
            "timed_out" => syntax["timed_out"],
            "pid" => syntax["pid"],
            "failure_signature" => nil,
            "output" => (syntax["stdout"] + syntax["stderr"]).lines.last(30).join,
            "output_sha256" => Digest::SHA256.hexdigest(syntax["stdout"] + syntax["stderr"]),
            "target_sha256" => Digest::SHA256.hexdigest(target_source),
            "generated_source" => source,
            "reason" => "rspec-core unavailable; generated RSpec source was syntax-checked with ruby -c"
          }
        end
      end
    end

    def replay_counterexample(counterexample, target_source:, replay_count: DEFAULT_REPLAY_COUNT,
                              timeout: 30, env: {}, clock_schedule: nil)
      raise ArgumentError, "replay_count must be a positive integer" unless
        replay_count.is_a?(Integer) && replay_count.positive?

      source = generate_regression_test(counterexample, format: :minitest)
      Dir.mktmpdir("gap211-replay-") do |directory|
        File.write(File.join(directory, "target.rb"), target_source, encoding: "utf-8")
        File.write(File.join(directory, "generated_test.rb"), source, encoding: "utf-8")
        runs = replay_count.times.map do |index|
          run_env = {}
          env.each { |key, value| run_env[key.to_s] = value.to_s }
          run_env["GAP211_REPLAY_INDEX"] = index.to_s
          clock = if clock_schedule
                    clock_schedule[index % clock_schedule.length]
                  else
                    counterexample.dig("environment", "clock")
                  end
          run_env["GAP211_CLOCK"] = clock.to_s unless clock.nil?
          result = run_subprocess([RbConfig.ruby, "generated_test.rb"], chdir: directory,
                                  env: run_env, timeout: timeout)
          combined = result["stdout"] + result["stderr"]
          outcome = if result["timed_out"]
                      "timeout"
                    elsif result["exit_code"] == 0
                      "passed"
                    elsif result["exit_code"] == 1
                      "failed"
                    else
                      "error"
                    end
          signature = extract_failure_signature(combined)
          signature = "exit_#{result['exit_code']}" if signature.nil? && outcome != "passed"
          {
            "index" => index,
            "format" => "minitest",
            "subprocess_executed" => result["spawn_error"].nil? &&
                                     result["pid"].is_a?(Integer) && result["pid"].positive?,
            "fresh_process" => true,
            "pid" => result["pid"],
            "exit_code" => result["exit_code"],
            "timed_out" => result["timed_out"],
            "outcome" => outcome,
            "signature" => signature,
            "property_violation" => outcome == "failed" && !signature.nil? &&
                                    signature.include?("property violation"),
            "stdout_sha256" => result["stdout_sha256"],
            "stderr_sha256" => result["stderr_sha256"],
            "duration_seconds" => result["duration_seconds"]
          }
        end
        report = classify_replay(
          runs, replay_count: replay_count, clock_schedule: clock_schedule, format: :minitest
        )
        report.merge(
          "subprocess_executed" => runs.all? { |run| run["subprocess_executed"] == true }
        )
      end
    end

    def replay_rspec_counterexample(counterexample, target_source:, replay_count: DEFAULT_REPLAY_COUNT,
                                    timeout: 30, env: {})
      raise ArgumentError, "replay_count must be a positive integer" unless
        replay_count.is_a?(Integer) && replay_count.positive?

      source = generate_regression_test(counterexample, format: :rspec)
      source_sha256 = Digest::SHA256.hexdigest(source)
      property = counterexample.fetch("property", REGRESSION_PROPERTY).to_s
      rspec_bin = begin
        Gem.bin_path("rspec-core", "rspec")
      rescue StandardError, LoadError
        nil
      end
      Dir.mktmpdir("gap211-rspec-replay-") do |directory|
        File.write(File.join(directory, "target.rb"), target_source, encoding: "utf-8")
        File.write(File.join(directory, "generated_spec.rb"), source, encoding: "utf-8")
        runs = replay_count.times.map do |index|
          run_id = "rspec-replay-#{index + 1}-#{Digest::SHA256.hexdigest("#{source_sha256}:#{index}")[0, 12]}"
          if rspec_bin
            run_env = {}
            env.each { |key, value| run_env[key.to_s] = value.to_s }
            run_env["GAP211_REPLAY_INDEX"] = index.to_s
            command = [RbConfig.ruby, rspec_bin, "generated_spec.rb"]
            result = run_subprocess(command, chdir: directory, env: run_env, timeout: timeout)
            combined = result["stdout"] + result["stderr"]
            outcome = if result["timed_out"]
                        "timeout"
                      elsif result["exit_code"] == 0
                        "passed"
                      elsif result["exit_code"] == 1
                        "failed"
                      else
                        "error"
                      end
            signature = extract_failure_signature(combined)
            signature = "exit_#{result['exit_code']}" if signature.nil? && outcome != "passed"
            subprocess_executed = result["spawn_error"].nil? &&
                                  result["pid"].is_a?(Integer) && result["pid"].positive?
            {
              "run_id" => run_id,
              "index" => index,
              "format" => "rspec",
              "rspec_source_sha256" => source_sha256,
              "property" => property,
              "subprocess_executed" => subprocess_executed,
              "fresh_process" => true,
              "pid" => result["pid"],
              "command" => command,
              "exit_code" => result["exit_code"],
              "timed_out" => result["timed_out"],
              "outcome" => outcome,
              "signature" => signature,
              "property_violation" => outcome == "failed" && !signature.nil? &&
                                      signature.include?("property violation"),
              "stdout_sha256" => result["stdout_sha256"],
              "stderr_sha256" => result["stderr_sha256"],
              "duration_seconds" => result["duration_seconds"]
            }
          else
            {
              "run_id" => run_id,
              "index" => index,
              "format" => "rspec",
              "rspec_source_sha256" => source_sha256,
              "property" => property,
              "subprocess_executed" => false,
              "fresh_process" => true,
              "pid" => nil,
              "command" => [],
              "exit_code" => nil,
              "timed_out" => false,
              "outcome" => "not_executed",
              "signature" => nil,
              "property_violation" => false,
              "stdout_sha256" => Digest::SHA256.hexdigest(""),
              "stderr_sha256" => Digest::SHA256.hexdigest(""),
              "duration_seconds" => 0.0
            }
          end
        end
        report = classify_replay(
          runs,
          replay_count: replay_count,
          format: :rspec,
          rspec_source_sha256: source_sha256,
          property: property
        )
        report.merge(
          "format" => "rspec",
          "rspec_source_sha256" => source_sha256,
          "property" => property,
          "subprocess_executed" => runs.all? { |run| run["subprocess_executed"] == true },
          "rspec_binding" => validate_rspec_replay_binding(
            runs,
            expected_rspec_source_sha256: source_sha256,
            expected_property: property,
            expected_replay_count: replay_count
          )
        )
      end
    end

    def validate_rspec_replay_binding(replay, expected_rspec_source_sha256: nil, expected_property: nil,
                                      expected_replay_count: DEFAULT_REPLAY_COUNT,
                                      rspec_source_sha256: nil, property: nil, replay_count: nil)
      expected_digest = rspec_source_sha256 || expected_rspec_source_sha256
      expected_prop = property || expected_property
      expected_count = replay_count || expected_replay_count
      errors = []
      runs = if replay.is_a?(Hash)
               replay["runs"]
             elsif replay.is_a?(Array)
               replay
             end
      if replay.is_a?(Hash)
        if replay.key?("status")
          status_value = replay["status"].to_s
          if status_value == "syntax_verified"
            errors << "legacy_syntax_verified_not_allowed"
          elsif !status_value.empty? && status_value != "reproduced"
            errors << "replay_status_not_reproduced:#{status_value}"
          end
        end
        if replay.key?("subprocess_executed") && replay["subprocess_executed"] != true
          errors << "replay_subprocess_not_executed"
        end
        expected_digest = replay["rspec_source_sha256"] if expected_digest.nil?
        expected_prop = replay["property"] if expected_prop.nil?
      end
      unless runs.is_a?(Array)
        errors << "runs_missing"
        runs = []
      end
      unless expected_count.is_a?(Integer) && expected_count.positive?
        errors << "invalid_expected_replay_count"
        expected_count = DEFAULT_REPLAY_COUNT
      end
      if expected_count < MIN_RSPEC_REPLAY_COUNT
        errors << "expected_replay_count_below_minimum:expected_#{expected_count}:minimum_#{MIN_RSPEC_REPLAY_COUNT}"
      end
      if replay.is_a?(Hash) && replay.key?("replay_count")
        replay_count_value = replay["replay_count"]
        if !replay_count_value.is_a?(Integer) || replay_count_value < MIN_RSPEC_REPLAY_COUNT
          errors << "replay_count_below_minimum:got_#{replay_count_value.inspect}:minimum_#{MIN_RSPEC_REPLAY_COUNT}"
        end
      end
      if expected_digest.nil?
        expected_digest = runs.filter_map do |run|
          run.is_a?(Hash) ? run["rspec_source_sha256"] : nil
        end.find { |value| !value.to_s.empty? }
      end
      if expected_digest.to_s.empty?
        errors << "missing_expected_rspec_source_sha256"
      elsif !expected_digest.to_s.match?(/\A[0-9a-f]{64}\z/)
        errors << "invalid_expected_rspec_source_sha256"
      end
      if replay.is_a?(Hash) && replay.key?("rspec_source_sha256")
        replay_digest = replay["rspec_source_sha256"]
        if replay_digest.to_s.empty?
          errors << "replay_missing_rspec_source_sha256"
        elsif !expected_digest.to_s.empty? && replay_digest != expected_digest
          errors << "replay_rspec_source_sha256_mismatch"
        end
      end
      if expected_prop.nil?
        expected_prop = runs.filter_map do |run|
          run.is_a?(Hash) ? run["property"] : nil
        end.find { |value| !value.to_s.empty? }
      end
      errors << "missing_expected_property" if expected_prop.to_s.empty?
      if replay.is_a?(Hash) && replay.key?("property")
        replay_property = replay["property"]
        if replay_property.to_s.empty?
          errors << "replay_missing_property"
        elsif !expected_prop.to_s.empty? && replay_property != expected_prop
          errors << "replay_property_mismatch"
        end
      end
      if runs.length != expected_count
        errors << "run_count_mismatch:expected_#{expected_count}:got_#{runs.length}"
      end
      if runs.length < MIN_RSPEC_REPLAY_COUNT
        errors << "run_count_below_minimum:got_#{runs.length}:minimum_#{MIN_RSPEC_REPLAY_COUNT}"
      end

      seen_ids = {}
      seen_pids = {}
      run_signatures = []
      reference_signature = nil
      runs.each_with_index do |run, index|
        unless run.is_a?(Hash)
          errors << "run_#{index}_not_hash"
          next
        end
        run_id = run["run_id"]
        if !run_id.is_a?(String) || run_id.strip.empty?
          errors << "run_#{index}_missing_run_id"
        elsif seen_ids[run_id]
          errors << "duplicate_run_id:#{run_id}"
        else
          seen_ids[run_id] = true
        end
        run_digest = run["rspec_source_sha256"]
        if run_digest.to_s.empty?
          errors << "run_#{index}_missing_rspec_source_sha256"
        elsif run_digest != expected_digest
          errors << "run_#{index}_rspec_source_sha256_mismatch"
        end
        run_property = run["property"]
        if run_property.to_s.empty?
          errors << "run_#{index}_missing_property"
        elsif !expected_prop.to_s.empty? && run_property != expected_prop
          errors << "run_#{index}_property_mismatch"
        end
        unless run["subprocess_executed"] == true
          errors << "run_#{index}_subprocess_not_executed"
        end
        unless run["fresh_process"] == true
          errors << "run_#{index}_not_fresh_process"
        end
        pid = run["pid"]
        if pid.is_a?(Integer) && pid.positive?
          if seen_pids.key?(pid)
            errors << "duplicate_pid:#{pid}:run_#{index}"
          else
            seen_pids[pid] = index
          end
        else
          errors << "run_#{index}_invalid_pid"
        end
        command = run["command"]
        command_missing = command.nil? ||
                          (command.is_a?(String) && command.strip.empty?) ||
                          (command.respond_to?(:empty?) && !command.is_a?(String) && command.empty?)
        errors << "run_#{index}_missing_command" if command_missing
        errors << "run_#{index}_legacy_syntax_verified" if run["status"].to_s == "syntax_verified"
        errors << "run_#{index}_exit_code_not_1" unless run["exit_code"] == 1
        errors << "run_#{index}_outcome_not_failed" unless run["outcome"] == "failed"
        signature = run["signature"].to_s
        run_signatures << signature
        if signature.empty?
          errors << "run_#{index}_missing_signature"
        elsif !signature.include?("property violation")
          errors << "run_#{index}_signature_not_property_violation"
        end
        unless signature.empty?
          if reference_signature.nil?
            reference_signature = signature
          elsif signature != reference_signature
            errors << "run_#{index}_signature_mismatch"
          end
        end
        unless run["property_violation"] == true
          errors << "run_#{index}_property_violation_not_true"
        end
        %w[stdout_sha256 stderr_sha256].each do |key|
          value = run[key]
          if value.to_s.empty?
            errors << "run_#{index}_missing_#{key}"
          elsif !value.to_s.match?(/\A[0-9a-f]{64}\z/)
            errors << "run_#{index}_invalid_#{key}"
          end
        end
      end

      if run_signatures.uniq.length != 1
        errors << "inconsistent_violation_signatures:distinct_#{run_signatures.uniq.length}"
      end
      distinct_run_ids = seen_ids.keys
      if distinct_run_ids.length != expected_count
        errors << "distinct_run_id_count_mismatch:expected_#{expected_count}:got_#{distinct_run_ids.length}"
      end
      if distinct_run_ids.length < MIN_RSPEC_REPLAY_COUNT
        errors << "distinct_run_id_count_below_minimum:got_#{distinct_run_ids.length}:minimum_#{MIN_RSPEC_REPLAY_COUNT}"
      end
      distinct_pids = seen_pids.keys
      if distinct_pids.length != expected_count
        errors << "distinct_pid_count_mismatch:expected_#{expected_count}:got_#{distinct_pids.length}"
      end
      if distinct_pids.length < MIN_RSPEC_REPLAY_COUNT
        errors << "distinct_pid_count_below_minimum:got_#{distinct_pids.length}:minimum_#{MIN_RSPEC_REPLAY_COUNT}"
      end
      valid = errors.empty?
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_rspec_replay_binding_validation",
        "criterion_id" => "PBT7.C3",
        "status" => valid ? "valid" : "rejected",
        "valid" => valid,
        "errors" => errors,
        "run_count" => runs.length,
        "distinct_run_ids" => distinct_run_ids,
        "distinct_run_id_count" => distinct_run_ids.length,
        "distinct_pids" => distinct_pids,
        "distinct_pid_count" => distinct_pids.length,
        "expected_replay_count" => expected_count,
        "expected_rspec_source_sha256" => expected_digest,
        "expected_property" => expected_prop
      }
    end

    def classify_replay(runs, replay_count:, clock_schedule: nil, format: nil,
                        rspec_source_sha256: nil, property: nil)
      runs = [] unless runs.is_a?(Array)
      rspec_binding = nil
      rspec_binding_valid = true
      rspec_runs_present = if format.to_s != "minitest"
                             runs.any? do |run|
                               run.is_a?(Hash) &&
                                 (%w[run_id rspec_source_sha256 property subprocess_executed status].any? { |key| run.key?(key) } ||
                                  run["format"].to_s == "rspec")
                             end
                           else
                             false
                           end
      if format.to_s == "rspec" || rspec_runs_present
        rspec_binding = validate_rspec_replay_binding(
          runs,
          expected_rspec_source_sha256: rspec_source_sha256,
          expected_property: property,
          expected_replay_count: replay_count
        )
        rspec_binding_valid = rspec_binding["valid"] == true
      end

      integrity_errors = []
      unless replay_count.is_a?(Integer) && replay_count.positive?
        integrity_errors << "invalid_replay_count:#{replay_count.inspect}"
      end
      if runs.length != replay_count
        integrity_errors << "run_count_mismatch:expected_#{replay_count}:got_#{runs.length}"
      end
      integrity_seen_pids = {}
      runs.each_with_index do |run, index|
        unless run.is_a?(Hash)
          integrity_errors << "run_#{index}_not_hash"
          next
        end
        integrity_errors << "run_#{index}_not_fresh_process" unless run["fresh_process"] == true
        pid = run["pid"]
        if pid.is_a?(Integer) && pid.positive?
          if integrity_seen_pids.key?(pid)
            integrity_errors << "duplicate_pid:#{pid}:run_#{index}"
          else
            integrity_seen_pids[pid] = index
          end
        else
          integrity_errors << "run_#{index}_invalid_pid"
        end
        integrity_errors << "run_#{index}_subprocess_not_executed" if run["subprocess_executed"] == false
        integrity_errors << "run_#{index}_legacy_syntax_verified" if run["status"].to_s == "syntax_verified"
        if run["timed_out"] != true && !run["exit_code"].is_a?(Integer)
          integrity_errors << "run_#{index}_missing_exit_code"
        end
        %w[stdout_sha256 stderr_sha256].each do |key|
          value = run[key]
          if value.to_s.empty?
            integrity_errors << "run_#{index}_missing_#{key}"
          elsif !value.to_s.match?(/\A[0-9a-f]{64}\z/)
            integrity_errors << "run_#{index}_invalid_#{key}"
          end
        end
      end
      integrity_distinct_pid_count = integrity_seen_pids.keys.length
      if replay_count.is_a?(Integer) && integrity_distinct_pid_count != replay_count
        integrity_errors << "distinct_pid_count_mismatch:expected_#{replay_count}:got_#{integrity_distinct_pid_count}"
      end
      subprocess_integrity_valid = integrity_errors.empty?

      outcomes = runs.map { |run| run.is_a?(Hash) ? run["outcome"] : nil }
      failed_runs = runs.select do |run|
        run.is_a?(Hash) && run["outcome"] == "failed" && run["property_violation"]
      end
      passed_runs = runs.select { |run| run.is_a?(Hash) && run["outcome"] == "passed" }
      signatures = runs.filter_map { |run| run.is_a?(Hash) ? run["signature"] : nil }.uniq
      comparison_count = replay_count.is_a?(Integer) && replay_count.positive? ? replay_count : runs.length
      all_failed_same = outcomes.uniq == ["failed"] && failed_runs.length == comparison_count &&
                        signatures.length == 1 && signatures.first.to_s.include?("property violation")
      all_passed = outcomes.uniq == ["passed"] && passed_runs.length == comparison_count
      flaky = !all_failed_same && !all_passed &&
              (outcomes.uniq.length > 1 || signatures.length > 1 ||
               failed_runs.length.between?(1, comparison_count - 1))
      rejected = !rspec_binding_valid || !subprocess_integrity_valid
      rejection_reasons = []
      if rspec_binding && rspec_binding["valid"] != true
        rspec_binding.fetch("errors", []).each { |error| rejection_reasons << "rspec_binding:#{error}" }
      end
      integrity_errors.each { |error| rejection_reasons << "subprocess_integrity:#{error}" }
      status = if rejected
                 "rejected"
               elsif all_failed_same
                 "reproduced"
               elsif all_passed
                 "fixed_passed"
               elsif flaky
                 "flaky"
               else
                 "inconsistent"
               end
      reproduced_count = failed_runs.length
      rate = replay_count.is_a?(Integer) && replay_count.positive? ? reproduced_count.to_f / replay_count : 0.0
      reported_all_same = !rejected && all_failed_same
      reported_flaky = !rejected && flaky
      isolation = if reported_flaky
                    {
                      "isolated" => true,
                      "bucket" => "flaky_quarantine",
                      "reason" => clock_schedule ? "mixed outcomes across fresh subprocesses with intentional clock variation" :
                                                   "mixed outcomes across fresh subprocesses",
                      "variation_source" => clock_schedule ? "injected_clock_change" : "injected_nondeterminism"
                    }
                  else
                    nil
                  end
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_replay_stability",
        "criterion_id" => "PBT7.C3",
        "status" => status,
        "status_detail" => if status == "flaky"
                             clock_schedule ? "flaky_due_to_clock_change" : "flaky_due_to_nondeterminism"
                           else
                             status
                           end,
        "replay_count" => replay_count,
        "reproduced_count" => reproduced_count,
        "passed_count" => passed_runs.length,
        "reproduction_rate" => rate,
        "reproduction_fraction" => "#{reproduced_count}/#{replay_count}",
        "reproduction_percent" => "#{(rate * 100).round(2)}%",
        "all_same_violation" => reported_all_same,
        "same_violation" => reported_all_same,
        "signature_count" => signatures.length,
        "signatures" => signatures,
        "outcome_counts" => outcomes.tally,
        "fresh_process_replays" => !rejected,
        "flaky" => reported_flaky,
        "isolated" => isolation,
        "rejection_reasons" => rejection_reasons,
        "subprocess_integrity_valid" => subprocess_integrity_valid,
        "subprocess_integrity" => {
          "valid" => subprocess_integrity_valid,
          "errors" => integrity_errors,
          "distinct_pid_count" => integrity_distinct_pid_count
        },
        "runs" => runs
      }
      report["rspec_binding"] = rspec_binding if rspec_binding
      report
    end

    def check_ruby_syntax(source)
      Dir.mktmpdir("gap211-syntax-") do |directory|
        path = File.join(directory, "generated.rb")
        File.write(path, source, encoding: "utf-8")
        result = run_subprocess([RbConfig.ruby, "-c", "generated.rb"], chdir: directory, timeout: 30)
        combined = result["stdout"] + result["stderr"]
        {
          "status" => result["exit_code"] == 0 ? "passed" : "failed",
          "exit_code" => result["exit_code"],
          "output" => combined,
          "output_sha256" => Digest::SHA256.hexdigest(combined)
        }
      end
    end

    def regression_verification(seed: DEFAULT_SEED, replay_count: DEFAULT_REPLAY_COUNT)
      counterexample = find_counterexample(mutation: :retry_double_charge, seed: seed)
      if counterexample["status"] == "no_counterexample"
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => REPORT_KIND,
          "issue_id" => ISSUE_ID,
          "criterion_id" => "PBT7.C3",
          "status" => "rejected",
          "reason" => "no_counterexample_found",
          "counterexample" => counterexample
        }
      end

      minitest_buggy = evaluate_generated_regression(
        counterexample, format: :minitest, target_source: target_source(:buggy)
      )
      minitest_fixed = evaluate_generated_regression(
        counterexample, format: :minitest, target_source: target_source(:fixed)
      )
      rspec_source = generate_regression_test(counterexample, format: :rspec)
      rspec_source_sha256 = Digest::SHA256.hexdigest(rspec_source)
      rspec_property = counterexample.fetch("property", REGRESSION_PROPERTY).to_s
      rspec_syntax = check_ruby_syntax(rspec_source)
      rspec_buggy = evaluate_generated_regression(
        counterexample, format: :rspec, target_source: target_source(:buggy)
      )
      stable = replay_rspec_counterexample(
        counterexample, target_source: target_source(:buggy), replay_count: replay_count
      )
      fixed_replay = replay_counterexample(
        counterexample, target_source: target_source(:fixed), replay_count: replay_count
      )
      flaky = Dir.mktmpdir("gap211-flaky-counter-") do |directory|
        counter_path = File.join(directory, "counter.txt")
        replay_counterexample(
          counterexample, target_source: target_source(:flaky), replay_count: replay_count,
          env: { "GAP211_FLAKY_COUNTER" => counter_path }
        )
      end
      clock_drift = replay_counterexample(
        counterexample, target_source: target_source(:clock_sensitive), replay_count: replay_count,
        clock_schedule: [counterexample.dig("environment", "clock"), "2026-12-17T00:00:00Z"]
      )
      rspec_buggy_ok = rspec_buggy["status"] == "failed" &&
                       rspec_buggy["exit_code"] == 1 &&
                       rspec_buggy["subprocess_executed"] == true &&
                       rspec_buggy["rspec_source_sha256"] == rspec_source_sha256 &&
                       rspec_buggy["pid"].is_a?(Integer) && rspec_buggy["pid"].positive? &&
                       rspec_buggy["failure_signature"].to_s.include?("property violation")
      rspec_replay_binding = validate_rspec_replay_binding(
        stable,
        expected_rspec_source_sha256: rspec_source_sha256,
        expected_property: rspec_property,
        expected_replay_count: replay_count
      )
      rspec_replay_binding_ok = rspec_replay_binding["valid"] == true &&
                                stable["status"] == "reproduced" &&
                                stable["format"] == "rspec" &&
                                stable["rspec_source_sha256"] == rspec_source_sha256 &&
                                stable["property"] == rspec_property &&
                                stable["subprocess_executed"] == true &&
                                stable["runs"].length == replay_count &&
                                rspec_replay_binding["distinct_run_ids"].length == replay_count
      checks = {
        "counterexample_reproduced" => counterexample["reproduced"] == true,
        "minitest_buggy_failed" => minitest_buggy["status"] == "failed" &&
                                   minitest_buggy["exit_code"] == 1 &&
                                   minitest_buggy["failure_signature"].to_s.include?("property violation"),
        "minitest_fixed_passed" => minitest_fixed["status"] == "passed" &&
                                   minitest_fixed["exit_code"] == 0,
        "rspec_generated_syntax_valid" => rspec_syntax["status"] == "passed" &&
                                          rspec_source.include?("RSpec.describe") &&
                                          rspec_buggy_ok,
        "rspec_replay_digest_bound" => replay_count.is_a?(Integer) &&
                                       replay_count >= DEFAULT_REPLAY_COUNT &&
                                       rspec_replay_binding_ok,
        "replay_10_of_10" => replay_count.is_a?(Integer) &&
                             replay_count >= DEFAULT_REPLAY_COUNT &&
                             stable["status"] == "reproduced" &&
                             stable["reproduced_count"] == replay_count &&
                             stable["reproduction_fraction"] == "#{replay_count}/#{replay_count}" &&
                             stable["reproduction_rate"] == 1.0 &&
                             stable["all_same_violation"] == true &&
                             stable["flaky"] == false,
        "fixed_replay_passed" => fixed_replay["status"] == "fixed_passed" &&
                                 fixed_replay["passed_count"] == replay_count,
        "flaky_isolated" => flaky["status"] == "flaky" && flaky["flaky"] == true &&
                            flaky.dig("isolated", "isolated") == true,
        "clock_variation_isolated" => clock_drift["status"] == "flaky" &&
                                      clock_drift["status_detail"] == "flaky_due_to_clock_change" &&
                                      clock_drift.dig("isolated", "variation_source") == "injected_clock_change"
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "criterion_id" => "PBT7.C3",
        "seed" => seed,
        "replay_count" => replay_count,
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "counterexample" => counterexample,
        "generated_regression" => {
          "minitest_buggy" => minitest_buggy.reject { |key, _| key == "generated_source" },
          "minitest_fixed" => minitest_fixed.reject { |key, _| key == "generated_source" },
          "rspec_syntax" => rspec_syntax,
          "rspec_buggy" => rspec_buggy.reject { |key, _| key == "generated_source" },
          "rspec_source_sha256" => rspec_source_sha256,
          "rspec_replay_binding" => rspec_replay_binding
        },
        "replay" => {
          "stable" => stable,
          "fixed" => fixed_replay,
          "flaky" => flaky,
          "clock_variation" => clock_drift
        }
      }
    end

    # ---- Combined verification report and handoff to #33/#36 ----------------------

    def handoff_report(seed: DEFAULT_SEED, trials: nil, budget: 60,
                       replay_count: DEFAULT_REPLAY_COUNT, audit:, coverage:, metamorphic:, regression:)
      trial_option = trials.nil? ? "" : " --trials #{Integer(trials)}"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_211_handoff",
        "criterion_id" => "PBT7.C4",
        "issue_id" => ISSUE_ID,
        "target_issues" => [33, 36],
        "seed" => seed,
        "reproduction_commands" => {
          "audit" => "ruby tools/gap_211_pbt.rb audit --seed #{seed}#{trial_option}",
          "coverage" => "ruby tools/gap_211_pbt.rb coverage --budget #{budget} --seed #{seed}",
          "metamorphic" => "ruby tools/gap_211_pbt.rb metamorphic --seed #{seed}",
          "regression" => "ruby tools/gap_211_pbt.rb regression --seed #{seed} --replay-count #{replay_count}",
          "verify" => "ruby tools/gap_211_pbt.rb verify --seed #{seed} --budget #{budget} --replay-count #{replay_count}#{trial_option}"
        },
        "environment" => {
          "ruby" => RUBY_DESCRIPTION,
          "platform" => RUBY_PLATFORM
        },
        "budget" => {
          "trials" => trials,
          "coverage_budget" => budget,
          "replay_count" => replay_count
        },
        "coverage_diff" => {
          "random_total_coverage" => coverage.dig("random", "total_coverage"),
          "coverage_guided_total_coverage" => coverage.dig("coverage_guided", "total_coverage"),
          "delta" => coverage["coverage_delta"]
        },
        "failures" => {
          "audit_issues" => DOMAIN_NAMES.to_h do |domain|
            [domain, audit.dig("domains", domain, "positive", "issues")]
          end,
          "metamorphic_violations" => Array(metamorphic.dig("reference", "violations")),
          "regression_checks" => regression["checks"]
        },
        "unverified" => {
          "outside_finite_domain" => "not_verified",
          "real_database_beyond_neutral_fixture" => "not_verified",
          "arbitrary_rails_applications" => "not_verified"
        },
        "finite_scope_only" => true,
        "generalization_forbidden_outside_finite_domain" => true
      }
    end

    def verify(seed: DEFAULT_SEED, trials: nil, budget: 60, replay_count: DEFAULT_REPLAY_COUNT,
               root: REPOSITORY_ROOT)
      audit = generation_audit_suite(seed: seed, trials: trials)
      coverage = coverage_comparison(budget: budget, seed: seed)
      metamorphic = metamorphic_verification(seed: seed, root: root)
      regression = regression_verification(seed: seed, replay_count: replay_count)
      checks = {
        "pbt7_c1_finite_domain_audit" => audit["status"] == "verified",
        "pbt7_c2_coverage_and_metamorphic" => coverage["status"] == "verified" &&
                                              metamorphic["status"] == "verified",
        "pbt7_c3_regression_and_replay" => regression["status"] == "verified"
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "parent_issue_id" => PARENT_ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "criteria_ids" => WORK_IDS.dup,
        "seed" => seed,
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "finite_scope_only" => true,
        "pbt7_c1" => audit,
        "pbt7_c2" => {
          "coverage" => coverage,
          "metamorphic" => metamorphic
        },
        "pbt7_c3" => regression,
        "pbt7_c4" => handoff_report(
          seed: seed, trials: trials, budget: budget, replay_count: replay_count,
          audit: audit, coverage: coverage, metamorphic: metamorphic, regression: regression
        )
      }
    end
  end
end
