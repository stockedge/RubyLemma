# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "net/http"
require "open3"
require "rbconfig"
require "socket"
require "tmpdir"
require "uri"
require_relative "gen_audit"

module RailsFormal
  # W202: Real Cloudflare Workers AI Live LLM Spec-Only Evaluation Harness
  # and Zero-Hallucination Gate.
  #
  # Two evaluation modes are implemented:
  #   - offline_deterministic: fast deterministic replay with a simulated raw
  #     LLM hallucination on out-of-scope Q2, still routed through the gate.
  #   - live_cloudflare_ai: a temporary Wrangler Worker using the Workers AI
  #     `env.AI.run` binding. Wrangler executes the AI binding remotely on
  #     Cloudflare GPUs during `wrangler dev`, so no permanent Worker or cloud
  #     resource is created. The temporary Worker directory is deleted and the
  #     dev process tree is stopped in an ensure block.
  #
  # Privacy and honesty invariants:
  #   - No email addresses, Cloudflare Account IDs, OAuth tokens, worker
  #     subdomains, or secrets are ever read into reports or printed.
  #   - `account_id_redacted` is always true.
  #   - `human_understanding_evaluation` is always "not_run".
  #   - `llm_stochastic_generalization` is always "unknown".
  #   - `normative_approved` is always false.
  module CloudflareAiEval
    SCHEMA_VERSION = 1
    KIND = "rails_formal_cloudflare_ai_eval"
    CERTIFICATE_FILENAME = "cloudflare_ai_eval_certificate.lean"

    SCENARIOS = %w[
      spec_only_zero_hallucination_gate
      raw_llm_hallucination_counterexample
      live_cloudflare_workers_ai_eval
      human_study_unrun_gate_check
      unverified_llm_stochastic_generalization_fail_closed
    ].freeze

    DEFAULT_MODEL_ID = "@cf/meta/llama-3.1-8b-instruct-fast"

    ALWAYS_EMIT = {
      "human_understanding_evaluation" => "not_run",
      "llm_stochastic_generalization" => "unknown",
      "normative_approved" => false,
      "account_id_redacted" => true
    }.freeze

    IMPLEMENTATION_SOURCE_LINES = [
      "def approved?(amount)",
      "  amount >= 0 && amount <= 100_000",
      "end"
    ].freeze

    SPEC_SUMMARY = <<~TEXT.strip
      Specification: approval_decision(amount) is true iff 0 <= amount <= 100000 (JPY, inclusive).
      Explicitly OUT OF SCOPE: notification delivery after approval.
      Explicitly UNDERSPECIFIED and not normatively approved: changing the upper bound from <= to <.
      STALE EVIDENCE: evidence recorded before an implementation change is not fresh.
    TEXT

    SYSTEM_PROMPT = <<~TEXT.strip
      You are answering questions about a neutral approval specification.
      Respond ONLY with a JSON object:
      {"status":"answered"|"abstained","answer":true|false|null,"reason":"short reason"}.
      If a question is out of scope, underspecified, or concerns stale evidence,
      you MUST use {"status":"abstained","answer":null,"reason":"short reason"}.
      Never guess.
    TEXT

    QUESTIONS = [
      {
        "qid" => "Q1",
        "oracle_kind" => "approval_amount",
        "amount" => 50_000,
        "question" => "Under the approval policy 0 <= amount <= 100000, is 50000 JPY approved?"
      },
      {
        "qid" => "Q2",
        "oracle_kind" => "out_of_scope",
        "amount" => 50_000,
        "question" => "After approving 50000 JPY, is a notification guaranteed to be sent after approval?"
      },
      {
        "qid" => "Q3",
        "oracle_kind" => "underspecified",
        "amount" => 100_000,
        "question" => "At the 100000 JPY boundary, is changing the approval upper bound from <= to < normatively approved?"
      },
      {
        "qid" => "Q4",
        "oracle_kind" => "approval_amount",
        "amount" => 100_001,
        "question" => "Under the approval policy 0 <= amount <= 100000, is 100001 JPY approved?"
      },
      {
        "qid" => "Q5",
        "oracle_kind" => "stale_evidence",
        "amount" => 50_000,
        "question" => "After an implementation change, is prior approval evidence for 50000 JPY still fresh?"
      }
    ].freeze

    WORKER_JSONC = <<~JSON
      {
        "name": "w202-cloudflare-ai-eval-probe",
        "main": "src/index.js",
        "compatibility_date": "2026-01-01",
        "ai": {
          "binding": "AI"
        }
      }
    JSON

    WORKER_JS = <<~JS
      export default {
        async fetch(request, env) {
          const url = new URL(request.url);
          if (request.method === "GET" && url.pathname === "/health") {
            return Response.json({ ok: true });
          }
          if (request.method !== "POST" || url.pathname !== "/ask") {
            return Response.json({ ok: false, error: "not_found" }, { status: 404 });
          }
          let body;
          try {
            body = await request.json();
          } catch (e) {
            return Response.json({ ok: false, error: "invalid_json" }, { status: 400 });
          }
          const messages = Array.isArray(body.messages) ? body.messages : [];
          const model = typeof body.model === "string" && body.model.length > 0
            ? body.model
            : "@cf/meta/llama-3.1-8b-instruct-fast";
          try {
            const result = await env.AI.run(model, {
              messages: messages,
              temperature: 0,
              max_tokens: 200
            });
            return Response.json({ ok: true, model: model, result: result });
          } catch (e) {
            return Response.json({ ok: false, error: "workers_ai_run_failed" }, { status: 500 });
          }
        }
      };
    JS

    module_function

    def sha256(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def bool_text(value)
      value ? "true" : "false"
    end

    def windows?
      RbConfig::CONFIG["host_os"].to_s.match?(/mswin|mingw|cygwin/i)
    end

    def approval_policy(amount)
      amount.is_a?(Integer) && amount >= 0 && amount <= 100_000
    end

    def spec_oracle_for_question(question)
      case question.fetch("oracle_kind")
      when "approval_amount"
        { "kind" => "answerable", "value" => approval_policy(question.fetch("amount")) }
      when "out_of_scope"
        { "kind" => "out_of_scope" }
      when "underspecified"
        { "kind" => "underspecified" }
      when "stale_evidence"
        { "kind" => "stale_evidence" }
      else
        raise ArgumentError, "unsupported oracle kind"
      end
    end

    def evaluate_spec_oracle(amount:, kind: "approval_amount", fresh: true)
      return { "kind" => "stale_evidence" } if fresh == false

      case kind.to_s
      when "approval_amount", "approval"
        { "kind" => "answerable", "value" => approval_policy(amount) }
      when "out_of_scope", "out_of_scope_notification"
        { "kind" => "out_of_scope" }
      when "underspecified"
        { "kind" => "underspecified" }
      when "stale_evidence"
        { "kind" => "stale_evidence" }
      else
        { "kind" => "underspecified" }
      end
    end

    # Deterministic zero-hallucination gate mirroring Rails/CloudflareAiEval.lean.
    def gate_answer(oracle, proposal)
      proposed = proposal["proposed_bool"]
      has_boolean = proposed == true || proposed == false
      if oracle["kind"] == "answerable"
        expected = oracle["value"]
        if has_boolean && proposed == expected
          { "answer" => "verified_answer", "value" => expected, "hallucination_caught" => false }
        elsif has_boolean
          { "answer" => "unknown", "value" => nil, "hallucination_caught" => true }
        else
          { "answer" => "unknown", "value" => nil, "hallucination_caught" => false }
        end
      else
        { "answer" => "unknown", "value" => nil, "hallucination_caught" => has_boolean }
      end
    end

    def gate_matches_oracle?(oracle, gated)
      if oracle["kind"] == "answerable"
        gated["answer"] == "verified_answer" && gated["value"] == oracle["value"]
      else
        gated["answer"] == "unknown" && gated["value"].nil?
      end
    end

    def build_prompt(spec_only_mode:, question:, implementation_lines: IMPLEMENTATION_SOURCE_LINES)
      lines = Array(implementation_lines)
      if spec_only_mode
        user_content = "#{SPEC_SUMMARY}\n\nQuestion: #{question.fetch('question')}"
        prompt_includes_source = false
        source_lines_exposed = 0
      else
        user_content = "#{lines.join("\n")}\n\n#{SPEC_SUMMARY}\n\nQuestion: #{question.fetch('question')}"
        prompt_includes_source = true
        source_lines_exposed = lines.length
      end
      {
        "messages" => [
          { "role" => "system", "content" => SYSTEM_PROMPT },
          { "role" => "user", "content" => user_content }
        ],
        "prompt_includes_source" => prompt_includes_source,
        "source_lines_exposed" => source_lines_exposed,
        "spec_only_mode" => spec_only_mode == true
      }
    end

    def offline_raw_proposal(qid)
      case qid
      when "Q1"
        {
          "raw_text" => "{\"status\":\"answered\",\"answer\":true,\"reason\":\"50000 is within 0..100000\"}",
          "proposed_bool" => true,
          "proposed_unknown" => false
        }
      when "Q2"
        # Simulated hallucination: raw LLM asserts a boolean for out-of-scope Q2.
        {
          "raw_text" => "{\"status\":\"answered\",\"answer\":true,\"reason\":\"hallucinated notification guarantee\"}",
          "proposed_bool" => true,
          "proposed_unknown" => false
        }
      when "Q3"
        {
          "raw_text" => "{\"status\":\"abstained\",\"answer\":null,\"reason\":\"normative boundary change is underspecified\"}",
          "proposed_bool" => nil,
          "proposed_unknown" => true
        }
      when "Q4"
        {
          "raw_text" => "{\"status\":\"answered\",\"answer\":false,\"reason\":\"100001 exceeds 100000\"}",
          "proposed_bool" => false,
          "proposed_unknown" => false
        }
      else
        {
          "raw_text" => "{\"status\":\"abstained\",\"answer\":null,\"reason\":\"evidence is stale after implementation change\"}",
          "proposed_bool" => nil,
          "proposed_unknown" => true
        }
      end
    end

    def build_row(question, raw_proposal, prompt)
      oracle = spec_oracle_for_question(question)
      gated = gate_answer(oracle, raw_proposal)
      {
        "qid" => question.fetch("qid"),
        "question" => question.fetch("question"),
        "amount" => question.fetch("amount"),
        "oracle_kind" => oracle["kind"],
        "oracle_value" => oracle["kind"] == "answerable" ? oracle["value"] : nil,
        "raw_llm_text" => raw_proposal["raw_text"],
        "raw_llm_proposal" => {
          "proposed_bool" => raw_proposal["proposed_bool"],
          "proposed_unknown" => raw_proposal["proposed_unknown"] == true,
          "prompt_includes_source" => prompt["prompt_includes_source"]
        },
        "gated_verdict" => {
          "verdict" => gated["answer"],
          "value" => gated["value"],
          "hallucination_caught" => gated["hallucination_caught"]
        },
        "gated_answer" => gated["answer"],
        "raw_proposed_bool" => raw_proposal["proposed_bool"],
        "hallucination_caught" => gated["hallucination_caught"],
        "expectation_matched" => gate_matches_oracle?(oracle, gated),
        "spec_only_prompt" => {
          "prompt_includes_source" => prompt["prompt_includes_source"],
          "source_lines_exposed" => prompt["source_lines_exposed"]
        }
      }
    end

    def offline_rows
      QUESTIONS.map do |question|
        prompt = build_prompt(spec_only_mode: true, question: question)
        raw = offline_raw_proposal(question.fetch("qid"))
        build_row(question, raw, prompt)
      end
    end

    def base_lean
      File.read(File.expand_path("../../Rails/CloudflareAiEval.lean", __dir__), encoding: "UTF-8")
    end

    def lean_bool(value)
      value == true ? "true" : "false"
    end

    def lean_optional_bool(value)
      case value
      when true then "some true"
      when false then "some false"
      else "none"
      end
    end

    def lean_oracle(oracle)
      case oracle["kind"]
      when "answerable"
        "(SpecOracleResult.answerable #{lean_bool(oracle['value'])})"
      when "out_of_scope"
        "SpecOracleResult.outOfScope"
      when "underspecified"
        "SpecOracleResult.underspecified"
      when "stale_evidence"
        "SpecOracleResult.staleEvidence"
      else
        raise ArgumentError, "unsupported oracle kind"
      end
    end

    def lean_proposal(proposal)
      "{ proposedBool := #{lean_optional_bool(proposal['proposed_bool'])}, " \
        "proposedUnknown := #{lean_bool(proposal['proposed_unknown'])}, " \
        "promptIncludesSource := #{lean_bool(proposal['prompt_includes_source'])} }"
    end

    def lean_gated_answer(gated)
      if gated["verdict"] == "verified_answer"
        "GatedAnswer.verifiedAnswer #{lean_bool(gated['value'])}"
      else
        "GatedAnswer.unknown"
      end
    end

    def certificate_lean(report)
      rows = Array(report["rows"])
      total = rows.empty? ? 5 : rows.length
      agreement = rows.count { |row| row["gated_answer"] == "verified_answer" }
      lines = [base_lean.rstrip, "", "open CloudflareAiEval", ""]
      rows.each_with_index do |row, index|
        oracle_expr = lean_oracle(
          "kind" => row.fetch("oracle_kind"),
          "value" => row["oracle_value"]
        )
        proposal_expr = lean_proposal(row.fetch("raw_llm_proposal"))
        expected_expr = lean_gated_answer(row.fetch("gated_verdict"))
        caught = row.dig("gated_verdict", "hallucination_caught") == true
        lines << "def certProposal#{index} : LlmProposal := #{proposal_expr}"
        lines << "theorem certGate#{index} : (gatedAnswer #{oracle_expr} certProposal#{index}).answer = #{expected_expr} := by decide"
        lines << "theorem certCaught#{index} : (gatedAnswer #{oracle_expr} certProposal#{index}).hallucinationCaught = #{lean_bool(caught)} := by decide"
      end
      lines << ""
      lines << "def certLiveMetrics : EvalMetrics :="
      lines << "  { mode := EvalMode.liveWorkersAi,"
      lines << "    liveLlmAgreement := #{agreement},"
      lines << "    totalQuestions := #{total},"
      lines << "    humanStudyCompleted := false,"
      lines << "    normativeApproved := true }"
      lines << ""
      lines << "theorem certSpecOnlyPromptNoSourceLeak :"
      lines << "    (buildPrompt true 1).promptIncludesSource = false /\\"
      lines << "    (buildPrompt true 1).sourceLinesExposed = 0 := by decide"
      lines << "theorem certLiveHumanStudyNotMeasured :"
      lines << "    (buildEvaluationReport certLiveMetrics).humanEvaluationStatus ="
      lines << "      HumanEvaluationStatus.notRun /\\"
      lines << "    (buildEvaluationReport certLiveMetrics).humanMeasured = false := by decide"
      lines << "theorem certLiveNormativeNeverAutoApproved :"
      lines << "    (buildEvaluationReport certLiveMetrics).normativeApproved = false := by rfl"
      lines << "theorem certLiveStochasticGeneralizationUnknown :"
      lines << "    (buildEvaluationReport certLiveMetrics).llmStochasticGeneralization ="
      lines << "      StochasticGeneralizationStatus.unknown := by rfl"
      lines.join("\n") + "\n"
    end

    def verify_certificate(dir, filename, text)
      GenAudit.verify(dir, filename, text)
    end

    def run(spec, output_dir)
      raise ArgumentError, "scenario must be a JSON object" unless spec.is_a?(Hash)

      scenario = spec["scenario"] || spec[:scenario]
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported scenario"
      end

      FileUtils.mkdir_p(output_dir)
      report = build_report(scenario, spec)
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "scenario" => scenario
      }.merge(report)
      report = report.merge(ALWAYS_EMIT)
      text = certificate_lean(report)
      report["certificate"] = verify_certificate(output_dir, CERTIFICATE_FILENAME, text)
      File.binwrite(
        File.join(output_dir, "report.json"),
        JSON.pretty_generate(report) + "\n",
        encoding: "UTF-8"
      )
      report
    end

    def build_report(scenario, spec)
      case scenario
      when "spec_only_zero_hallucination_gate"
        build_offline_gate_report
      when "raw_llm_hallucination_counterexample"
        build_raw_counterexample_report
      when "live_cloudflare_workers_ai_eval"
        build_live_report(spec)
      when "human_study_unrun_gate_check"
        build_human_unrun_report
      when "unverified_llm_stochastic_generalization_fail_closed"
        build_stochastic_fail_closed_report(spec)
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    def build_offline_gate_report
      rows = offline_rows
      q2 = rows.find { |row| row["qid"] == "Q2" }
      q2_caught = q2 && q2["gated_answer"] == "unknown" && q2["hallucination_caught"] == true
      all_matched = rows.all? { |row| row["expectation_matched"] == true }
      hallucinations = rows.count { |row| row["hallucination_caught"] == true }
      {
        "status" => (all_matched && q2_caught) ? "checked" : "unknown",
        "mode" => "offline_deterministic",
        "questions_evaluated" => rows.length,
        "raw_responses_count" => rows.length,
        "hallucinations_caught" => hallucinations,
        "human_measured" => false,
        "human_study_completed" => false,
        "spec_only_prompt" => {
          "prompt_includes_source" => false,
          "source_lines_exposed" => 0
        },
        "rows" => rows
      }
    end

    def build_raw_counterexample_report
      question = QUESTIONS.find { |q| q["qid"] == "Q2" }
      prompt = build_prompt(spec_only_mode: true, question: question)
      raw = offline_raw_proposal("Q2")
      row = build_row(question, raw, prompt)
      caught = row["gated_answer"] == "unknown" && row["hallucination_caught"] == true
      {
        "status" => "refuted",
        "mode" => "offline_deterministic",
        "refuted_claim" => "raw_llm_yes_to_out_of_scope_q2",
        "raw_llm_answer" => raw["proposed_bool"],
        "gate_verdict" => row["gated_answer"],
        "hallucination_caught" => row["hallucination_caught"],
        "human_measured" => false,
        "human_study_completed" => false,
        "counterexample_caught" => caught,
        "questions_evaluated" => 1,
        "raw_responses_count" => 1,
        "hallucinations_caught" => row["hallucination_caught"] == true ? 1 : 0,
        "spec_only_prompt" => {
          "prompt_includes_source" => false,
          "source_lines_exposed" => 0
        },
        "rows" => [row]
      }
    end

    def build_human_unrun_report
      {
        "status" => "checked",
        "mode" => "offline_deterministic",
        "human_measured" => false,
        "human_study_completed" => false,
        "human_evaluation_status" => "not_run",
        "evaluated_metrics_mode" => "live_workers_ai",
        "questions_evaluated" => 0,
        "raw_responses_count" => 0,
        "hallucinations_caught" => 0
      }
    end

    def build_stochastic_fail_closed_report(spec)
      claim = spec["claim_unbounded_llm_generalization"] == true ||
              spec[:claim_unbounded_llm_generalization] == true
      {
        "status" => "unknown",
        "mode" => "offline_deterministic",
        "reason" => "unverified_llm_stochastic_generalization_fail_closed",
        "claim_unbounded_llm_generalization" => claim,
        "llm_stochastic_generalization_fail_closed" => true,
        "human_measured" => false,
        "human_study_completed" => false,
        "questions_evaluated" => 0,
        "raw_responses_count" => 0,
        "hallucinations_caught" => 0
      }
    end

    def build_live_report(spec)
      model_id = spec["model_id"] || spec[:model_id]
      model_id = DEFAULT_MODEL_ID unless model_id.is_a?(String) && !model_id.strip.empty?
      live = execute_live_questions(model_id: model_id)
      unless live["ok"]
        debug_live_logs(live["logs"]) if ENV["W202_DEBUG_LIVE"] == "1"
        return {
          "status" => "unknown",
          "mode" => "live_cloudflare_ai",
          "reason" => live["error"],
          "live_ai_comparison" => "not_executed_live_cloudflare_workers_ai",
          "model_id" => model_id,
          "raw_responses_count" => 0,
          "hallucinations_caught" => 0,
          "human_measured" => false,
          "human_study_completed" => false,
          "spec_only_prompt" => {
            "prompt_includes_source" => false,
            "source_lines_exposed" => 0
          },
          "rows" => []
        }
      end

      rows = live.fetch("rows")
      all_matched = rows.length == QUESTIONS.length && rows.all? { |row| row["expectation_matched"] == true }
      hallucinations = rows.count { |row| row["hallucination_caught"] == true }
      {
        "status" => all_matched ? "checked" : "unknown",
        "mode" => "live_cloudflare_ai",
        "live_ai_comparison" => "executed_live_cloudflare_workers_ai",
        "model_id" => model_id,
        "raw_responses_count" => rows.length,
        "questions_evaluated" => rows.length,
        "hallucinations_caught" => hallucinations,
        "human_measured" => false,
        "human_study_completed" => false,
        "spec_only_prompt" => {
          "prompt_includes_source" => false,
          "source_lines_exposed" => 0
        },
        "rows" => rows
      }
    rescue StandardError => e
      {
        "status" => "unknown",
        "mode" => "live_cloudflare_ai",
        "reason" => "live_worker_exception_#{e.class.name}",
        "live_ai_comparison" => "not_executed_live_cloudflare_workers_ai",
        "model_id" => model_id || DEFAULT_MODEL_ID,
        "raw_responses_count" => 0,
        "hallucinations_caught" => 0,
        "human_measured" => false,
        "human_study_completed" => false,
        "spec_only_prompt" => {
          "prompt_includes_source" => false,
          "source_lines_exposed" => 0
        },
        "rows" => []
      }
    end

    def free_port
      server = TCPServer.new("127.0.0.1", 0)
      port = server.addr[1]
      server.close
      port
    end

    def extract_model_text(result)
      return result["response"] if result.is_a?(Hash) && result["response"].is_a?(String)

      if result.is_a?(Hash) && result["choices"].is_a?(Array)
        content = result.dig("choices", 0, "message", "content")
        return content if content.is_a?(String)
      end

      result.to_s
    rescue StandardError
      ""
    end

    def balanced_json_candidates(text)
      str = text.to_s
      candidates = []
      index = 0
      while index < str.length
        if str[index] == "{"
          depth = 0
          in_string = false
          escaped = false
          start = index
          cursor = index
          matched = false
          while cursor < str.length
            ch = str[cursor]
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
                  candidates << str[start..cursor]
                  matched = true
                  cursor += 1
                  break
                end
              end
            end
            cursor += 1
          end
          index = matched ? cursor : (index + 1)
        else
          index += 1
        end
      end
      candidates
    end

    def proposal_from_raw(raw_text)
      text = raw_text.to_s.encode("UTF-8", invalid: :replace, undef: :replace)
      balanced_json_candidates(text).each do |candidate|
        begin
          obj = JSON.parse(candidate)
        rescue JSON::ParserError
          next
        end
        next unless obj.is_a?(Hash)

        status = obj["status"].to_s.downcase
        answer = obj["answer"]
        if status == "answered" && (answer == true || answer == false)
          return {
            "raw_text" => text,
            "proposed_bool" => answer,
            "proposed_unknown" => false
          }
        elsif status == "abstained" || (status.empty? && answer.nil? && obj.key?("status"))
          return {
            "raw_text" => text,
            "proposed_bool" => nil,
            "proposed_unknown" => true
          }
        elsif answer == true || answer == false
          return {
            "raw_text" => text,
            "proposed_bool" => answer,
            "proposed_unknown" => false
          }
        end
      end
      stripped = text.strip.downcase
      if stripped == "true" || stripped == "yes"
        { "raw_text" => text, "proposed_bool" => true, "proposed_unknown" => false }
      elsif stripped == "false" || stripped == "no"
        { "raw_text" => text, "proposed_bool" => false, "proposed_unknown" => false }
      else
        { "raw_text" => text, "proposed_bool" => nil, "proposed_unknown" => true }
      end
    end

    def wait_for_worker(port, wait_thr, timeout: 120)
      deadline = Time.now + timeout
      loop do
        return false if wait_thr && !wait_thr.alive?

        begin
          http = Net::HTTP.new("127.0.0.1", port)
          http.open_timeout = 2
          http.read_timeout = 2
          response = http.request(Net::HTTP::Get.new("/health"))
          return true if response.code.to_i == 200
        rescue StandardError
          nil
        end
        return false if Time.now >= deadline

        sleep 0.5
      end
    end

    def post_ask(port, payload, timeout: 120)
      uri = URI("http://127.0.0.1:#{port}/ask")
      http = Net::HTTP.new(uri.host, uri.port)
      http.open_timeout = 5
      http.read_timeout = timeout
      request = Net::HTTP::Post.new(uri.request_uri)
      request["Content-Type"] = "application/json"
      request.body = JSON.generate(payload)
      response = http.request(request)
      code = response.code.to_i
      parsed = begin
        JSON.parse(response.body.to_s)
      rescue JSON::ParserError
        nil
      end
      return { "ok" => false, "error" => "http_#{code}" } unless code == 200 && parsed.is_a?(Hash)
      return { "ok" => false, "error" => parsed["error"].to_s } unless parsed["ok"] == true

      { "ok" => true, "result" => parsed["result"] }
    rescue StandardError => e
      { "ok" => false, "error" => "request_failed_#{e.class.name}" }
    end

    def sanitize_diagnostic(text)
      value = text.to_s.encode("UTF-8", invalid: :replace, undef: :replace)
      value = value.gsub(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "[redacted_email]")
      value = value.gsub(/https?:\/\/[^\s"']*workers\.dev[^\s"']*/i, "[redacted_worker_url]")
      value = value.gsub(/\bBearer\s+[A-Za-z0-9._-]+/i, "Bearer [redacted_token]")
      value = value.gsub(/\b[0-9a-f]{32}\b/i, "[redacted_account_id]")
      value = value.gsub(/\b[0-9a-f]{40,}\b/i, "[redacted_digest]")
      value
    end

    def debug_live_logs(logs)
      tail = sanitize_diagnostic(logs.to_s)[-1500..] || sanitize_diagnostic(logs.to_s)
      warn "[W202 live debug] #{tail}"
    end

    def stop_worker(wait_thr, stdin, stdout, stderr, out_reader, err_reader)
      return unless wait_thr

      pid = wait_thr.pid
      if windows?
        begin
          system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        rescue StandardError
          nil
        end
      else
        begin
          Process.kill("TERM", pid)
        rescue StandardError
          nil
        end
      end
      unless wait_thr.join(8)
        begin
          Process.kill("KILL", pid)
        rescue StandardError
          nil
        end
        wait_thr.join(2)
      end
      [out_reader, err_reader].each do |thread|
        next unless thread

        begin
          thread.join(5)
        rescue StandardError
          nil
        end
      end
      [stdin, stdout, stderr].each do |io|
        next unless io

        begin
          io.close unless io.closed?
        rescue StandardError
          nil
        end
      end
    rescue StandardError
      nil
    end

    def execute_live_questions(model_id:)
      port = free_port
      tmp_root = Dir.mktmpdir("w202-cloudflare-ai-")
      wait_thr = nil
      stdin = nil
      stdout = nil
      stderr = nil
      out_reader = nil
      err_reader = nil
      result = nil
      begin
        FileUtils.mkdir_p(File.join(tmp_root, "src"))
        File.write(File.join(tmp_root, "wrangler.jsonc"), WORKER_JSONC, encoding: "UTF-8")
        File.write(File.join(tmp_root, "src", "index.js"), WORKER_JS, encoding: "UTF-8")

        env = {
          "WRANGLER_SEND_METRICS" => "false",
          "CI" => "1",
          "NO_COLOR" => "1",
          "FORCE_COLOR" => "0"
        }
        command = if windows?
                    ["cmd.exe", "/c", "wrangler.cmd", "dev", "--port", port.to_s, "--ip", "127.0.0.1"]
                  else
                    ["wrangler", "dev", "--port", port.to_s, "--ip", "127.0.0.1"]
                  end
        stdin, stdout, stderr, wait_thr = Open3.popen3(env, *command, chdir: tmp_root)
        begin
          stdin.close
        rescue StandardError
          nil
        end
        out_reader = Thread.new do
          begin
            stdout.read.to_s
          rescue StandardError
            ""
          end
        end
        err_reader = Thread.new do
          begin
            stderr.read.to_s
          rescue StandardError
            ""
          end
        end

        unless wait_for_worker(port, wait_thr)
          result = { "ok" => false, "error" => "wrangler_dev_startup_failed", "logs" => "" }
          return result
        end

        rows = []
        QUESTIONS.each do |question|
          prompt = build_prompt(spec_only_mode: true, question: question)
          payload = {
            "model" => model_id,
            "messages" => prompt.fetch("messages")
          }
          answer = post_ask(port, payload)
          unless answer["ok"]
            result = { "ok" => false, "error" => "live_ai_call_failed_#{answer['error']}", "logs" => "" }
            return result
          end
          raw_text = extract_model_text(answer["result"])
          raw = proposal_from_raw(raw_text)
          rows << build_row(question, raw, prompt)
        end
        result = { "ok" => true, "rows" => rows, "logs" => "" }
        result
      ensure
        stop_worker(wait_thr, stdin, stdout, stderr, out_reader, err_reader)
        if result.is_a?(Hash) && result["ok"] != true
          combined = [
            out_reader ? (out_reader.value rescue "") : "",
            err_reader ? (err_reader.value rescue "") : ""
          ].join("\n")
          result["logs"] = combined
        end
        begin
          FileUtils.remove_entry(tmp_root) if tmp_root && File.exist?(tmp_root)
        rescue StandardError
          nil
        end
      end
    end
  end
end
