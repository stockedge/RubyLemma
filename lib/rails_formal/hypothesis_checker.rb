# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../../tools/rspec_to_quint"

module RailsFormal
  # Deterministically checks an LLM-proposed (or manual) Quint boolean invariant
  # expression against every scenario extracted from the original RSpec file.
  #
  # Preserves strict epistemic boundaries:
  # - `natural_language_equivalence` is always `"not_checked"`.
  # - `proves_natural_language_predicate` is always `false`.
  # - Any syntax/type error or RSpec scenario falsification fails closed.
  class HypothesisChecker
    ALLOWED_QUINT_VARS = [
      "used",
      "total",
      "requestDays",
      "lastStatus",
      "transactionDepth",
      "approved.size()",
      "requestRows.size()"
    ].freeze

    SAFE_EXPR_PATTERN = /\A[A-Za-z0-9_.\s()+\-*<>=!&|]+\z/.freeze
    FORBIDDEN_TOKENS = /\b(?:module|import|export|action|var|val|def|pure|run|assume|invariant|type|const)\b/.freeze

    def initialize(quint_bin: ENV.fetch("QUINT_BIN", "quint"))
      @quint_bin = quint_bin
    end

    def validate_expression!(expression)
      expr = expression.to_s.strip
      raise ArgumentError, "quint_expression must be nonempty" if expr.empty?
      raise ArgumentError, "quint_expression must be a single-line boolean expression" if expr.include?("\n") || expr.include?("\r")
      raise ArgumentError, "quint_expression contains disallowed characters: #{expr.inspect}" unless expr.match?(SAFE_EXPR_PATTERN)
      raise ArgumentError, "quint_expression contains forbidden Quint declaration keyword" if expr.match?(FORBIDDEN_TOKENS)

      expr
    end

    def check_against_rspec_spec(spec_path:, quint_expression:, max_steps: 10, max_samples: 200)
      expr = begin
        validate_expression!(quint_expression)
      rescue ArgumentError => error
        return {
          "status" => "invalid_expression",
          "reason" => error.message,
          "spec_path" => spec_path,
          "quint_expression" => quint_expression,
          "natural_language_equivalence" => "not_checked",
          "proves_natural_language_predicate" => false,
          "scenario_results" => [],
          "bounded_model_check" => nil
        }
      end

      parsed = RSpecToQuint.parse(spec_path)
      scenarios = parsed.fetch("scenarios")
      scenario_results = []
      bounded_result = nil

      Dir.mktmpdir("rails-formal-hyp-check-") do |tmp_dir|
        scenarios.each_with_index do |scenario, idx|
          name = scenario.fetch("name")
          single_doc = { "format" => parsed.fetch("format"), "scenarios" => [scenario] }
          base_qnt = RSpecToQuint.emit_quint(single_doc)
          augmented_qnt = inject_candidate_check(base_qnt, expr)
          qnt_path = File.join(tmp_dir, "scenario_#{idx}.qnt")
          File.write(qnt_path, augmented_qnt)

          tc_out, tc_err, tc_status = Open3.capture3(@quint_bin, "typecheck", qnt_path)
          unless tc_status.success?
            scenario_results << {
              "scenario" => name,
              "typecheck" => "failed",
              "rspec_consistency" => "not_run",
              "output_excerpt" => "#{tc_out}\n#{tc_err}".lines.first(8).join.strip
            }
            next
          end

          test_out, test_err, test_status = Open3.capture3(
            @quint_bin, "test",
            "--backend=typescript",
            "--max-samples=1",
            "--seed=0x0",
            qnt_path
          )
          scenario_results << {
            "scenario" => name,
            "typecheck" => "passed",
            "rspec_consistency" => test_status.success? ? "passed" : "falsified",
            "output_excerpt" => "#{test_out}\n#{test_err}".lines.first(10).join.strip
          }

          if idx.zero? && test_status.success?
            run_out, run_err, run_status = Open3.capture3(
              @quint_bin, "run",
              "--backend=typescript",
              "--seed=0x0",
              "--max-steps=#{max_steps}",
              "--max-samples=#{max_samples}",
              "--invariant=llm_candidate_invariant",
              qnt_path
            )
            combined = "#{run_out}\n#{run_err}"
            bounded_status = if run_status.success?
                               "ok"
                             elsif combined.include?("Invariant violated")
                               "counterexample"
                             else
                               "error"
                             end
            bounded_result = {
              "scenario_model" => name,
              "max_steps" => max_steps,
              "max_samples" => max_samples,
              "status" => bounded_status,
              "output_excerpt" => combined.lines.first(10).join.strip
            }
          end
        end
      end

      overall = if scenario_results.any? { |r| r.fetch("typecheck") == "failed" }
                  "quint_typecheck_failed"
                elsif scenario_results.any? { |r| r.fetch("rspec_consistency") != "passed" }
                  "falsified_by_rspec_example"
                else
                  "consistent_with_rspec_examples"
                end

      {
        "status" => overall,
        "spec_path" => spec_path,
        "quint_expression" => expr,
        "scenarios_checked" => scenario_results.length,
        "scenarios_passed" => scenario_results.count { |r| r.fetch("rspec_consistency") == "passed" },
        "natural_language_equivalence" => "not_checked",
        "proves_natural_language_predicate" => false,
        "scenario_results" => scenario_results,
        "bounded_model_check" => bounded_result
      }
    end

    def inject_candidate_check(base_qnt, expr)
      unless base_qnt.include?("  invariant within_balance =")
        raise ArgumentError, "unexpected RSpecToQuint output format"
      end

      with_inv = base_qnt.sub(
        "  invariant within_balance =",
        "  val llm_candidate_invariant: bool = (#{expr})\n  invariant within_balance ="
      )

      updated = with_inv.gsub(/^(\s*run [A-Za-z0-9_]+ = .+)$/) do |line|
        "#{line}.expect(llm_candidate_invariant)"
      end
      raise ArgumentError, "no extracted RSpec run found in generated Quint module" unless updated.include?(".expect(llm_candidate_invariant)")

      updated
    end
  end
end
