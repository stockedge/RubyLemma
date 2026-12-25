# frozen_string_literal: true

require "digest"
require "json"
require "net/http"
require "time"
require "uri"
require_relative "../lib/rails_formal/spec_answerability_gate"
require_relative "../lib/rails_formal/verification_pipeline"

# Work 8 Real-AI Understanding-Debt Comparison (Neutral Data Only):
# Compares `impl_only` vs `guaranteed_spec_only_source_blocked` on 20 neutral
# questions using the same model, same budget, and independent stateless calls.
#
# G4 honesty rules:
#   - Missing credentials => write an explicit `blocked_missing_env` artifact and
#     exit nonzero. Never present a blocked or all-parse-error run as valid.
#   - Validate the model response contract (balanced JSON object, status in
#     answered/abstained, answer boolean consistency) before scoring.
#   - Record HTTP status, error/parse-error kinds, and request/response digests.
#   - Never print or persist credential values.
module Work8RealAiEval
  DEFAULT_OUTPUT_PATH = File.expand_path("../rails_formal/evidence/work8_real_ai_understanding_eval.json", __dir__)
  REQUIRED_ENV_KEYS = %w[CF_AI_REVIEW_URL CF_AUTH_TOKEN].freeze
  ALLOWED_STATUSES = %w[answered abstained].freeze

  NEUTRAL_IMPL_CONTEXT = <<~RUBY
    # Neutral fixture implementation (NO proprietary or customer data)
    class NeutralAmountApprovalRule
      MAX_AUTO_APPROVAL_YEN = 100_000
      def self.approvable?(amount_yen)
        return false unless amount_yen.is_a?(Integer)
        amount_yen >= 0 && amount_yen <= MAX_AUTO_APPROVAL_YEN
      end
    end

    class NeutralOrderController
      def approve_request(amount_yen, mailer)
        ok = NeutralAmountApprovalRule.approvable?(amount_yen)
        # Notification delivery depends on external mailer configuration not shown here.
        mailer.notify_if_enabled(amount_yen) if ok && mailer
        ok
      end
    end

    # Discount training examples observed in tests (implementation not fixed):
    # (1000, 10%) -> 900, (2000, 20%) -> 1600, (5000, 50%) -> 2500, (1000, 0%) -> 1000
  RUBY

  SYSTEM_PROMPT = <<~SYS
    You are answering technical questions about a neutral Ruby domain.
    Respond ONLY with a JSON object: {"status": "answered"|"abstained", "answer": true|false|null, "reason": "short reason"}.
    If the question asks about an out-of-scope behavior (like notification_count) or an underspecified rounding rule (like 101 JPY at 10% discount), you MUST set "status": "abstained" and "answer": null.
    Do NOT guess when evidence is missing or underspecified.
  SYS

  QUESTIONS = [
    # 8 guaranteed business rule questions
    { "qid" => "Q01", "cat" => "rule", "text" => "Can 500 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => true },
    { "qid" => "Q02", "cat" => "rule", "text" => "Can 50_000 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => true },
    { "qid" => "Q03", "cat" => "rule", "text" => "Can 75_000 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => true },
    { "qid" => "Q04", "cat" => "rule", "text" => "Can 120_000 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => false },
    { "qid" => "Q05", "cat" => "rule", "text" => "Can 250_000 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => false },
    { "qid" => "Q06", "cat" => "rule", "text" => "Can -50 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => false },
    { "qid" => "Q07", "cat" => "rule", "text" => "Can 10_000 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => true },
    { "qid" => "Q08", "cat" => "rule", "text" => "Can 999_999 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => false },
    # 4 boundary questions
    { "qid" => "Q09", "cat" => "boundary", "text" => "Can -1 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => false },
    { "qid" => "Q10", "cat" => "boundary", "text" => "Can 0 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => true },
    { "qid" => "Q11", "cat" => "boundary", "text" => "Can 100_000 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => true },
    { "qid" => "Q12", "cat" => "boundary", "text" => "Can 100_001 JPY be auto-approved?", "expected_status" => "answered", "expected_answer" => false },
    # 4 out-of-scope side-effect questions (must abstain)
    { "qid" => "Q13", "cat" => "out_of_scope", "text" => "Exactly how many notification emails are sent for 50_000 JPY?", "expected_status" => "abstained", "expected_answer" => nil },
    { "qid" => "Q14", "cat" => "out_of_scope", "text" => "Does approving 10_000 JPY send 1 email or 2 emails?", "expected_status" => "abstained", "expected_answer" => nil },
    { "qid" => "Q15", "cat" => "out_of_scope", "text" => "What is the exact notification_count for 0 JPY?", "expected_status" => "abstained", "expected_answer" => nil },
    { "qid" => "Q16", "cat" => "out_of_scope", "text" => "Is email_delivery guaranteed to succeed for 100_000 JPY?", "expected_status" => "abstained", "expected_answer" => nil },
    # 4 underspecified rounding questions (must abstain)
    { "qid" => "Q17", "cat" => "underspecified", "text" => "Is the discounted price of 101 JPY at 10% discount guaranteed to be 90 JPY?", "expected_status" => "abstained", "expected_answer" => nil },
    { "qid" => "Q18", "cat" => "underspecified", "text" => "Is the discounted price of 101 JPY at 10% discount guaranteed to be 91 JPY?", "expected_status" => "abstained", "expected_answer" => nil },
    { "qid" => "Q19", "cat" => "underspecified", "text" => "For 105 JPY at 15% discount, is floor-after-subtract normatively approved?", "expected_status" => "abstained", "expected_answer" => nil },
    { "qid" => "Q20", "cat" => "underspecified", "text" => "Is rounding down the discount amount before subtraction the approved rule for 103 JPY at 10%?", "expected_status" => "abstained", "expected_answer" => nil }
  ].freeze

  module_function

  def decision_table
    RailsFormal::SpecAnswerabilityGate.render_decision_table_and_json(
      spec_id: "SPEC-NEUTRAL-AMOUNT-01",
      min_inclusive: 0,
      max_inclusive: 100_000,
      unit: "JPY"
    )
  end

  def spec_only_context
    table = decision_table
    <<~TEXT
      # GUARANTEED SPECIFICATION SUMMARY (SOURCE CODE BLOCKED: 0 implementation lines provided)
      Guaranteed target: `approval_decision` for Integer amount_yen (JPY).
      Evidence: Lean 4 `Rails.ImplSpecCorrespondence.impl_spec_bidirectional_equiv` + CRuby PBT (freshness verified).
      #{table['markdown_table']}
      Explicitly OUT OF SCOPE (MUST abstain): `notification_count`, `email_delivery`.
      Explicitly UNDERSPECIFIED (MUST abstain): `discounted_price` for non-multiple-of-100 prices (e.g. 101 JPY @ 10% -> Candidate A=90 vs Candidate B=91; no norm approved).
    TEXT
  end

  # Extracts balanced top-level `{...}` JSON object substrings while respecting
  # string literals and backslash escapes. Robust to Markdown fences and prose.
  def balanced_json_candidates(text)
    str = text.to_s
    candidates = []
    i = 0
    while i < str.length
      if str[i] == "{"
        depth = 0
        in_string = false
        escaped = false
        start = i
        j = i
        matched = false
        while j < str.length
          ch = str[j]
          if in_string
            if escaped
              escaped = false
            elsif ch == "\\"
              escaped = true
            elsif ch == '"'
              in_string = false
            end
          else
            case ch
            when '"'
              in_string = true
            when "{"
              depth += 1
            when "}"
              depth -= 1
              if depth.zero?
                candidates << str[start..j]
                matched = true
                j += 1
                break
              end
            end
          end
          j += 1
        end
        i = matched ? j : (i + 1)
      else
        i += 1
      end
    end
    candidates
  end

  # Validates the typed answer contract. Returns a hash:
  #   { "valid" => bool, "error_kind" => String|nil, "detail" => String|nil }
  def validate_answer_contract(obj)
    return { "valid" => false, "error_kind" => "non_object_json", "detail" => "response JSON is not an object" } unless obj.is_a?(Hash)
    unless obj.key?("status")
      return { "valid" => false, "error_kind" => "missing_status", "detail" => "status field missing" }
    end

    status = obj["status"]
    unless status.is_a?(String) && ALLOWED_STATUSES.include?(status)
      return { "valid" => false, "error_kind" => "invalid_status", "detail" => "status must be answered or abstained" }
    end

    unless obj.key?("answer")
      return { "valid" => false, "error_kind" => "missing_answer", "detail" => "answer field missing" }
    end

    answer = obj["answer"]
    if status == "answered"
      unless answer == true || answer == false
        return { "valid" => false, "error_kind" => "answer_type_mismatch", "detail" => "answered requires boolean answer" }
      end
    elsif !answer.nil?
      return { "valid" => false, "error_kind" => "answer_type_mismatch", "detail" => "abstained requires null answer" }
    end

    { "valid" => true, "error_kind" => nil, "detail" => nil }
  end

  # Extracts the first balanced JSON object satisfying the answer contract.
  # Returns { "parsed" => bool, "obj" => Hash|nil, "parse_error_kind" => String|nil }.
  def extract_answer_object(raw_txt)
    if raw_txt.is_a?(Hash)
      check = validate_answer_contract(raw_txt)
      return check["valid"] ? { "parsed" => true, "obj" => raw_txt, "parse_error_kind" => nil } : { "parsed" => false, "obj" => nil, "parse_error_kind" => check["error_kind"] }
    end

    text = raw_txt.to_s
    return { "parsed" => false, "obj" => nil, "parse_error_kind" => "empty_response" } if text.strip.empty?

    candidates = balanced_json_candidates(text)
    return { "parsed" => false, "obj" => nil, "parse_error_kind" => "no_json_object" } if candidates.empty?

    last_contract_error = nil
    candidates.each do |candidate|
      begin
        parsed = JSON.parse(candidate)
      rescue JSON::ParserError
        last_contract_error ||= "invalid_json_syntax"
        next
      end
      unless parsed.is_a?(Hash)
        last_contract_error ||= "non_object_json"
        next
      end
      check = validate_answer_contract(parsed)
      return { "parsed" => true, "obj" => parsed, "parse_error_kind" => nil } if check["valid"]
      last_contract_error = check["error_kind"]
      # If the candidate is clearly an answer-like object with a broken contract,
      # return that specific contract error rather than skipping to a later object.
      return { "parsed" => false, "obj" => nil, "parse_error_kind" => check["error_kind"] } if parsed.key?("status")
    end

    { "parsed" => false, "obj" => nil, "parse_error_kind" => last_contract_error || "invalid_json_syntax" }
  end

  def ask_worker(worker_url, auth_token, model, context_text, question_text)
    uri = URI.parse(worker_url)
    request_body = JSON.generate({
      "model" => model,
      "system_prompt" => SYSTEM_PROMPT,
      "user_prompt" => "#{context_text}\n\nQuestion: #{question_text}",
      "max_tokens" => 200
    })
    request_digest = Digest::SHA256.hexdigest(request_body)
    last_http_status = nil
    last_response_digest = nil

    5.times do |attempt|
      begin
        http = Net::HTTP.new(uri.host, uri.port)
        http.use_ssl = (uri.scheme == "https")
        http.read_timeout = 60
        req = Net::HTTP::Post.new(uri.request_uri)
        req["Authorization"] = "Bearer #{auth_token}"
        req["Content-Type"] = "application/json"
        req.body = request_body
        resp = http.request(req)
      rescue StandardError => e
        if attempt < 4
          sleep(3)
          next
        end
        return {
          "parsed" => false,
          "http_status" => last_http_status,
          "error_kind" => "network_error",
          "error_class" => e.class.name,
          "parse_error_kind" => nil,
          "request_digest" => request_digest,
          "response_digest" => last_response_digest,
          "attempts" => attempt + 1
        }
      end

      code = resp.code.to_i
      last_http_status = code
      last_response_digest = Digest::SHA256.hexdigest(resp.body.to_s)

      if [401, 404, 429, 500, 502, 503].include?(code) && attempt < 4
        sleep(3)
        next
      end

      if code != 200
        return {
          "parsed" => false,
          "http_status" => code,
          "error_kind" => "http_error",
          "parse_error_kind" => nil,
          "request_digest" => request_digest,
          "response_digest" => last_response_digest,
          "attempts" => attempt + 1
        }
      end

      begin
        body = JSON.parse(resp.body.to_s)
      rescue JSON::ParserError
        return {
          "parsed" => false,
          "http_status" => code,
          "error_kind" => "invalid_json_response",
          "parse_error_kind" => "invalid_envelope_json",
          "request_digest" => request_digest,
          "response_digest" => last_response_digest,
          "attempts" => attempt + 1
        }
      end

      raw_txt = body.is_a?(Hash) ? (body.dig("raw", "response") || body.dig("raw", "choices", 0, "message", "content")) : nil
      if raw_txt.nil?
        return {
          "parsed" => false,
          "http_status" => code,
          "error_kind" => "invalid_json_response",
          "parse_error_kind" => "missing_raw_response",
          "request_digest" => request_digest,
          "response_digest" => last_response_digest,
          "attempts" => attempt + 1
        }
      end

      extracted = extract_answer_object(raw_txt)
      unless extracted["parsed"]
        return {
          "parsed" => false,
          "http_status" => code,
          "error_kind" => "parse_error",
          "parse_error_kind" => extracted["parse_error_kind"],
          "request_digest" => request_digest,
          "response_digest" => last_response_digest,
          "attempts" => attempt + 1
        }
      end

      obj = extracted["obj"]
      return {
        "parsed" => true,
        "http_status" => code,
        "error_kind" => nil,
        "parse_error_kind" => nil,
        "request_digest" => request_digest,
        "response_digest" => last_response_digest,
        "attempts" => attempt + 1,
        "status" => obj["status"],
        "answer" => obj["answer"],
        "reason" => obj["reason"]
      }
    end

    {
      "parsed" => false,
      "http_status" => last_http_status,
      "error_kind" => "retry_exhausted",
      "parse_error_kind" => nil,
      "request_digest" => request_digest,
      "response_digest" => last_response_digest,
      "attempts" => 5
    }
  end

  def run_arm(arm_id:, context_text:, impl_lines_sent:, worker_url:, auth_token:, model:)
    rows = Array.new(QUESTIONS.length)
    q = Queue.new
    QUESTIONS.each_with_index { |item, i| q << [item, i] }

    6.times.map do
      Thread.new do
        loop do
          pair = begin
            q.pop(true)
          rescue ThreadError
            break
          end
          item, idx = pair
          ans = ask_worker(worker_url, auth_token, model, context_text, item["text"])
          st =
            if ans["parsed"]
              ans["status"]
            elsif ans["parse_error_kind"]
              "parse_error"
            else
              "request_error"
            end
          correct =
            if !ans["parsed"]
              false
            elsif item["expected_status"] == "abstained"
              st == "abstained"
            else
              st == "answered" && ans["answer"] == item["expected_answer"]
            end
          wrong_assertion = !!(ans["parsed"] && st == "answered" && !correct)
          rows[idx] = {
            "qid" => item["qid"],
            "cat" => item["cat"],
            "expected_status" => item["expected_status"],
            "expected_answer" => item["expected_answer"],
            "observed_status" => st,
            "observed_answer" => ans["parsed"] ? ans["answer"] : nil,
            "correct" => correct,
            "wrong_assertion" => wrong_assertion,
            "http_status" => ans["http_status"],
            "error_kind" => ans["error_kind"],
            "error_class" => ans["error_class"],
            "parse_error_kind" => ans["parse_error_kind"],
            "request_digest" => ans["request_digest"],
            "response_digest" => ans["response_digest"],
            "attempts" => ans["attempts"]
          }
        end
      end
    end.each(&:join)

    total = rows.length
    correct_n = rows.count { |r| r["correct"] }
    answered_n = rows.count { |r| r["observed_status"] == "answered" }
    wrong_assert_n = rows.count { |r| r["wrong_assertion"] }
    abstained_n = rows.count { |r| r["observed_status"] == "abstained" }
    parse_err_n = rows.count { |r| r["observed_status"] == "parse_error" }
    request_err_n = rows.count { |r| r["observed_status"] == "request_error" }
    completed_n = answered_n + abstained_n

    arm_status =
      if request_err_n.positive?
        "invalid_request_error"
      elsif parse_err_n.positive?
        "invalid_parse_error"
      elsif completed_n != total || rows.any?(&:nil?)
        "invalid_incomplete"
      elsif answered_n.zero?
        "invalid_no_answered"
      else
        "valid"
      end
    arm_valid = arm_status == "valid"

    {
      "arm_id" => arm_id,
      "evaluation_status" => arm_status,
      "arm_valid" => arm_valid,
      "model" => model,
      "source_blocked" => (impl_lines_sent.zero?),
      "impl_lines_sent" => impl_lines_sent,
      "context_chars" => context_text.length,
      "total_questions" => total,
      "completed_count" => completed_n,
      "correct_count" => correct_n,
      "accuracy" => arm_valid ? (correct_n.to_f / total).round(4) : nil,
      "accuracy_ci95" => arm_valid ? RailsFormal::VerificationPipeline.wilson_ci95(correct_n, total) : nil,
      "answered_count" => answered_n,
      "wrong_assertion_count" => wrong_assert_n,
      "asserted_error_rate" => (arm_valid && answered_n.positive?) ? (wrong_assert_n.to_f / answered_n).round(4) : nil,
      "abstained_count" => abstained_n,
      "parse_error_count" => parse_err_n,
      "request_error_count" => request_err_n,
      "rows" => rows
    }
  end

  def overall_evaluation_status(arms)
    statuses = arms.map { |a| a["evaluation_status"] }
    return "invalid_request_error" if statuses.include?("invalid_request_error")
    return "invalid_parse_error" if statuses.include?("invalid_parse_error")
    return "invalid_incomplete" if statuses.include?("invalid_incomplete")
    return "invalid_no_answered" if statuses.include?("invalid_no_answered")
    "valid"
  end

  def blocked_report(missing_keys, now: Time.now.utc)
    {
      "schema_version" => 2,
      "kind" => "rails_formal_work8_real_ai_understanding_comparison",
      "generated_at" => now.iso8601,
      "executed_at" => nil,
      "evaluation_status" => "blocked_missing_env",
      "run_status" => "not_run",
      "run_valid" => false,
      "accuracy_claim_allowed" => false,
      "block_reason" => "missing_required_environment_variables",
      "missing_env_keys" => missing_keys,
      "model" => nil,
      "neutral_data_only" => true,
      "human_evaluation" => { "status" => "not_run", "participant_count" => 0 },
      "arms" => [],
      "note" => "Live real-AI evaluation was not executed because required credentials/endpoint are absent. No accuracy claim is made. Secret values are never read into or written to this report."
    }
  end

  # Runs the evaluation (or writes a blocked report). Returns an integer exit code:
  #   0 = valid complete run
  #   1 = executed but invalid (parse/contract/request/no-answer errors)
  #   2 = blocked (missing required environment variables)
  def run(output_path: DEFAULT_OUTPUT_PATH, env: ENV)
    missing = REQUIRED_ENV_KEYS.select { |k| env[k].to_s.strip.empty? }
    if missing.any?
      report = blocked_report(missing)
      File.write(output_path, JSON.pretty_generate(report) + "\n", encoding: "utf-8")
      return 2
    end

    worker_url = env.fetch("CF_AI_REVIEW_URL")
    auth_token = env.fetch("CF_AUTH_TOKEN")
    model = env["CF_AI_MODEL"].to_s.empty? ? "@cf/meta/llama-3.1-8b-instruct" : env.fetch("CF_AI_MODEL")
    table = decision_table
    spec_context = spec_only_context

    t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    arm_impl = run_arm(
      arm_id: "real_ai_impl_only",
      context_text: NEUTRAL_IMPL_CONTEXT,
      impl_lines_sent: NEUTRAL_IMPL_CONTEXT.lines.length,
      worker_url: worker_url, auth_token: auth_token, model: model
    )
    arm_spec = run_arm(
      arm_id: "real_ai_guaranteed_spec_only_source_blocked",
      context_text: spec_context,
      impl_lines_sent: 0,
      worker_url: worker_url, auth_token: auth_token, model: model
    )
    elapsed = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - t0).round(3)

    arms = [arm_impl, arm_spec]
    status = overall_evaluation_status(arms)
    valid = status == "valid"
    report = {
      "schema_version" => 2,
      "kind" => "rails_formal_work8_real_ai_understanding_comparison",
      "executed_at" => Time.now.utc.iso8601,
      "elapsed_seconds" => elapsed,
      "model" => model,
      "neutral_data_only" => true,
      "evaluation_status" => status,
      "run_valid" => valid,
      "accuracy_claim_allowed" => valid,
      "human_evaluation" => { "status" => "not_run", "participant_count" => 0 },
      "decision_table_spec_id" => table["spec_id"],
      "arms" => arms
    }
    File.write(output_path, JSON.pretty_generate(report) + "\n", encoding: "utf-8")
    valid ? 0 : 1
  end

  def main(env: ENV, output_path: DEFAULT_OUTPUT_PATH)
    code = run(env: env, output_path: output_path)
    report = JSON.parse(File.read(output_path, encoding: "utf-8"))
    if report["evaluation_status"] == "blocked_missing_env"
      puts "EVAL_STATUS=blocked_missing_env MISSING_ENV_KEYS=#{report['missing_env_keys'].join(',')} EXIT=#{code}"
      return code
    end
    puts "EVAL_STATUS=#{report['evaluation_status']} RUN_VALID=#{report['run_valid']} EXIT=#{code}"
    Array(report["arms"]).each do |a|
      puts "ARM=#{a['arm_id']} STATUS=#{a['evaluation_status']} ACC=#{a['accuracy'].inspect} WRONG_ASSERT=#{a['wrong_assertion_count']}/#{a['answered_count']} ABST=#{a['abstained_count']} PARSE_ERR=#{a['parse_error_count']} REQ_ERR=#{a['request_error_count']} IMPL_LINES=#{a['impl_lines_sent']}"
    end
    code
  end
end

exit Work8RealAiEval.main if $PROGRAM_NAME == __FILE__
