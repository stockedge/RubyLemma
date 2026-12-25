# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "ripper"
require "tmpdir"
require_relative "gap_178_verifier"

module RailsFormal
  # Issue #178 (E18.178.1 / E18.178.2):
  # Universal Lean <-> Ruby AST equivalence verification between
  # `Rails.SoundnessGap178.Claim` / `checkClaim` in Lean and
  # `RailsFormal::Gap178Verifier.check_guarantee_claim` (backed by the
  # Lean-emitted `RailsFormal::Gap178ClaimChecker.accepted?`) in Ruby.
  #
  # Verifies in the Lean 4 kernel:
  # 1. Universal all-input equivalence theorems (`∀ c : Claim`) over the
  #    independent Ruby AST operational evaluator (`evalRubyClaimExpr`),
  #    using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  # 2. Exact byte-for-byte + SHA-256 + Ripper AST readback match between Lean's
  #    `emitRubyClaimCheckerFile` and `lib/rails_formal/generated/gap_178_claim_checker.rb`.
  # 3. Real CRuby vs Lean kernel differential execution on the 8 canonical cases
  #    (1 positive + 7 GAP.178.2 negative classes) and seeded random claims.
  # 4. Detection of Ruby-only acceptance inversion mutations and generated-file tampering.
  #
  # Explicit TCB boundary: universal equivalence is proved at the Ruby AST +
  # operational semantics level (`RubyClaimExpr` / `evalRubyClaimExpr`).
  # The pretty-printer (`emitRubyClaimExpr`), Ripper parser, and CRuby/MRI
  # runtime remain the explicit TCB.
  module Evd18LeanRubyBridge
    SCHEMA_VERSION = 1
    ISSUE_ID = 178
    WORK_IDS = %w[E18.178.1 E18.178.2].freeze
    V = Gap178Verifier
    GENERATED_RUBY_RELPATH = "lib/rails_formal/generated/gap_178_claim_checker.rb"
    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

    UNIVERSAL_THEOREMS = [
      "Rails.SoundnessGap178.ruby_claim_checker_equiv_all_inputs",
      "Rails.SoundnessGap178.ruby_claim_checker_iff_guarantee",
      "Rails.SoundnessGap178.ruby_claim_checker_sound_all_inputs",
      "Rails.SoundnessGap178.ruby_claim_checker_complete_all_inputs",
      "Rails.SoundnessGap178.ruby_claim_checker_qualifies"
    ].freeze

    STATUS_TO_LEAN = {
      "verified" => ".verified",
      "unknown" => ".unknown",
      "timeout" => ".timeout",
      "unverified" => ".unverified"
    }.freeze

    module_function

    def lean_string(value)
      "\"#{value.to_s.gsub('\\', '\\\\').gsub('"', '\"')}\""
    end

    def lean_opt_bool(value)
      case value
      when true then "some true"
      when false then "some false"
      when nil then "none"
      else raise ArgumentError, "unexpected option bool: #{value.inspect}"
      end
    end

    def ruby_claim_to_lean_term(claim)
      status = STATUS_TO_LEAN.fetch(claim.fetch("status").to_s)
      fields = [
        "claimId := #{lean_string(claim.fetch('claim_id'))}",
        "propositionName := #{lean_string(claim.fetch('proposition_name'))}",
        "expectedPropositionName := #{lean_string(claim.fetch('expected_proposition_name'))}",
        "propositionDigest := #{lean_string(claim.fetch('proposition_digest'))}",
        "expectedPropositionDigest := #{lean_string(claim.fetch('expected_proposition_digest'))}",
        "premiseSatisfiable := #{claim.fetch('premise_satisfiable') == true}",
        "leftObservation := #{lean_opt_bool(claim['left_observation'])}",
        "rightObservation := #{lean_opt_bool(claim['right_observation'])}",
        "observationMapComplete := #{claim.fetch('observation_map_complete') == true}",
        "certificatePresent := #{claim.fetch('certificate_present') == true}",
        "certificateChecked := #{claim.fetch('certificate_checked') == true}",
        "certificatePropositionDigest := #{lean_string(claim.fetch('certificate_proposition_digest'))}",
        "certificateExpectedDigest := #{lean_string(claim.fetch('certificate_expected_digest'))}",
        "dependencyDigest := #{lean_string(claim.fetch('dependency_digest'))}",
        "expectedDependencyDigest := #{lean_string(claim.fetch('expected_dependency_digest'))}",
        "assumptionsClosed := #{claim.fetch('assumptions_closed') == true}",
        "derivationRuleMatches := #{claim.fetch('derivation_rule_matches') == true}",
        "kernelProofBasis := #{claim.fetch('kernel_proof_basis') == true}",
        "equivalenceClaimJustified := #{claim.fetch('equivalence_claim_justified') == true}",
        "domainSize := #{Integer(claim.fetch('domain_size'))}",
        "evidenceCount := #{Integer(claim.fetch('evidence_count'))}",
        "status := #{status}"
      ]
      "{ #{fields.join(', ')} }"
    end

    def canonical_cases
      cases = [{ "id" => "positive_reference", "expected_accept" => true, "claim" => V.positive_guarantee_claim }]
      V::REQUIRED_NEGATIVE_CLASSES.each do |class_id|
        cases << {
          "id" => "negative_#{class_id}",
          "negative_class" => class_id,
          "expected_accept" => false,
          "claim" => V.negative_guarantee_claim(class_id)
        }
      end
      cases
    end

    def random_differential_cases(count: 64, seed: 178)
      rng = Random.new(seed)
      statuses = %w[verified unknown timeout unverified]
      obs_pool = [true, false, nil]
      str_pool = %w[ok alt]

      (0...count).map do |idx|
        base = V.positive_guarantee_claim
        base["claim_id"] = "DIFF-178-#{idx}"
        # Keep ~25% near-positive (0-1 field perturbed) and ~75% broadly randomized
        if idx % 4 == 0
          # Exact positive or single-field perturbation
          field_pick = idx / 4
          case field_pick % 8
          when 0 then base["left_observation"] = false; base["right_observation"] = false
          when 1 then base["proposition_name"] = "alt"
          when 2 then base["left_observation"] = true; base["right_observation"] = false
          when 3 then base["domain_size"] = 0
          when 4 then base["evidence_count"] = 0
          when 5 then base["status"] = "timeout"
          when 6 then base["certificate_checked"] = false
          when 7 then base["dependency_digest"] = "alt"
          end
        else
          base["proposition_name"] = str_pool[rng.rand(str_pool.length)]
          base["expected_proposition_name"] = str_pool[rng.rand(str_pool.length)]
          base["proposition_digest"] = str_pool[rng.rand(str_pool.length)]
          base["expected_proposition_digest"] = str_pool[rng.rand(str_pool.length)]
          base["premise_satisfiable"] = rng.rand < 0.85
          base["left_observation"] = obs_pool[rng.rand(obs_pool.length)]
          base["right_observation"] = obs_pool[rng.rand(obs_pool.length)]
          base["observation_map_complete"] = rng.rand < 0.9
          base["certificate_present"] = rng.rand < 0.9
          base["certificate_checked"] = rng.rand < 0.9
          base["certificate_proposition_digest"] = str_pool[rng.rand(str_pool.length)]
          base["certificate_expected_digest"] = str_pool[rng.rand(str_pool.length)]
          base["dependency_digest"] = str_pool[rng.rand(str_pool.length)]
          base["expected_dependency_digest"] = str_pool[rng.rand(str_pool.length)]
          base["assumptions_closed"] = rng.rand < 0.9
          base["derivation_rule_matches"] = rng.rand < 0.9
          base["kernel_proof_basis"] = rng.rand < 0.9
          base["equivalence_claim_justified"] = rng.rand < 0.9
          base["domain_size"] = rng.rand(0..3)
          base["evidence_count"] = rng.rand(0..3)
          base["status"] = statuses[rng.rand(statuses.length)]
        end
        { "id" => "diff_#{idx}", "claim" => base }
      end
    end

    def evaluate_in_lean(cases, repo_root:, audit_universal: true)
      lean_lines = ["import Rails.SoundnessGap178", ""]
      if audit_universal
        lean_lines << "example : ∀ (c : Rails.SoundnessGap178.Claim),"
        lean_lines << "    Rails.SoundnessGap178.evalRubyClaimExpr"
        lean_lines << "      (Rails.SoundnessGap178.encodeClaimToRubyEnv c)"
        lean_lines << "      Rails.SoundnessGap178.rubyClaimCheckAst ="
        lean_lines << "    some (.bool (Rails.SoundnessGap178.checkClaim c)) :="
        lean_lines << "  Rails.SoundnessGap178.ruby_claim_checker_equiv_all_inputs"
        lean_lines << ""
        lean_lines << "example : ∀ (c : Rails.SoundnessGap178.Claim),"
        lean_lines << "    Rails.SoundnessGap178.evalRubyClaimExpr"
        lean_lines << "      (Rails.SoundnessGap178.encodeClaimToRubyEnv c)"
        lean_lines << "      Rails.SoundnessGap178.rubyClaimCheckAst = some (.bool true) ↔"
        lean_lines << "    Rails.SoundnessGap178.GuaranteeWitness c :="
        lean_lines << "  Rails.SoundnessGap178.ruby_claim_checker_iff_guarantee"
        lean_lines << ""
        UNIVERSAL_THEOREMS.each do |thm|
          lean_lines << "#print axioms #{thm}"
        end
        lean_lines << "#eval IO.println \"===EMIT_BEGIN===\""
        lean_lines << "#eval IO.println Rails.SoundnessGap178.emitRubyClaimCheckerFile"
        lean_lines << "#eval IO.println \"===EMIT_END===\""
        lean_lines << ""
      end

      cases.each_with_index do |c, idx|
        term = ruby_claim_to_lean_term(c["claim"])
        lean_lines << "def caseClaim#{idx} : Rails.SoundnessGap178.Claim := #{term}"
        lean_lines << "#eval IO.println s!\"CASE #{c['id']}={Rails.SoundnessGap178.checkClaim caseClaim#{idx}}:{Rails.SoundnessGap178.rubyClaimCheckerBool caseClaim#{idx}}\""
      end

      Dir.mktmpdir("evd18-lean-bridge") do |dir|
        lean_file = File.join(dir, "BridgeCheck.lean")
        File.write(lean_file, "#{lean_lines.join("\n")}\n", encoding: "utf-8")
        out, err, status = Open3.capture3("lake", "env", "lean", lean_file, chdir: repo_root)
        raise "Lean bridge evaluation failed (exit #{status.exitstatus}): #{err}\n#{out}" unless status.success?

        results = {}
        axioms_by_theorem = {}
        emitted_lines = []
        in_emit = false

        out.each_line do |raw_line|
          line = raw_line.chomp
          if line == "===EMIT_BEGIN==="
            in_emit = true
            next
          elsif line == "===EMIT_END==="
            in_emit = false
            next
          elsif in_emit
            emitted_lines << line
            next
          end

          stripped = line.strip
          if (m = stripped.match(/\ACASE\s+(\S+)=(true|false):(true|false)\z/))
            results[m[1]] = { "check_claim" => (m[2] == "true"), "ruby_ast_eval" => (m[3] == "true") }
          end
        end

        out.scan(/^'(\S+)'\s+depends on axioms:\s+\[([^\]]*)\]/m) do |thm, list|
          axioms_by_theorem[thm] = list.split(",").map(&:strip).reject(&:empty?)
        end
        out.scan(/^'(\S+)'\s+does not depend on any axioms/) do |thm|
          axioms_by_theorem[thm] = []
        end

        {
          "cases" => results,
          "axioms_by_theorem" => axioms_by_theorem,
          "emitted_ruby" => emitted_lines.empty? ? nil : "#{emitted_lines.join("\n")}\n"
        }
      end
    end

    def verify_emitted_ruby(emitted_ruby:, generated_ruby_path:)
      unless File.file?(generated_ruby_path)
        return { "matched" => false, "reason" => "missing_generated_ruby_file", "path" => generated_ruby_path }
      end

      actual = File.read(generated_ruby_path, encoding: "utf-8").gsub("\r\n", "\n")
      expected = emitted_ruby.to_s.gsub("\r\n", "\n")
      actual_sha = Digest::SHA256.hexdigest(actual)
      expected_sha = Digest::SHA256.hexdigest(expected)
      ripper_ast = Ripper.sexp(actual)
      exact_match = (actual == expected) && !ripper_ast.nil?

      {
        "matched" => exact_match,
        "reason" => exact_match ? nil : (ripper_ast.nil? ? "ripper_parse_failed" : "emitted_ruby_mismatch"),
        "path" => generated_ruby_path,
        "actual_sha256" => actual_sha,
        "expected_sha256" => expected_sha,
        "ripper_parsed" => !ripper_ast.nil?
      }
    end

    def verify_correspondence(
      repo_root:,
      ruby_checker: V.method(:check_guarantee_claim),
      generated_ruby_path: nil,
      differential_count: 64,
      differential_seed: 178
    )
      gen_path = generated_ruby_path || File.join(repo_root, GENERATED_RUBY_RELPATH)
      canon = canonical_cases
      diff = random_differential_cases(count: differential_count, seed: differential_seed)
      all_cases = canon + diff

      lean_eval = evaluate_in_lean(all_cases, repo_root: repo_root, audit_universal: true)
      lean_results = lean_eval.fetch("cases")
      axioms_by_theorem = lean_eval.fetch("axioms_by_theorem")

      theorems_present = UNIVERSAL_THEOREMS.all? { |t| axioms_by_theorem.key?(t) }
      unapproved_axioms = axioms_by_theorem.each_with_object({}) do |(thm, axs), acc|
        bad = axs - ALLOWED_AXIOMS
        acc[thm] = bad unless bad.empty?
      end
      universal_theorems_verified = theorems_present && unapproved_axioms.empty?

      emitted_check = verify_emitted_ruby(
        emitted_ruby: lean_eval["emitted_ruby"],
        generated_ruby_path: gen_path
      )

      rows = canon.map do |c|
        id = c["id"]
        ruby_out = ruby_checker.call(c["claim"])
        ruby_accept = ruby_out["status"] == "accepted" && ruby_out["guarantee"] == true
        lean_pair = lean_results.fetch(id)
        lean_accept = lean_pair.fetch("check_claim")
        lean_ast_accept = lean_pair.fetch("ruby_ast_eval")
        {
          "id" => id,
          "expected_accept" => c["expected_accept"],
          "ruby_accept" => ruby_accept,
          "lean_accept" => lean_accept,
          "lean_ruby_ast_accept" => lean_ast_accept,
          "matched" => (ruby_accept == lean_accept && lean_accept == lean_ast_accept && ruby_accept == c["expected_accept"])
        }
      end

      diff_mismatches = []
      diff.each do |c|
        id = c["id"]
        ruby_out = ruby_checker.call(c["claim"])
        ruby_accept = ruby_out["status"] == "accepted" && ruby_out["guarantee"] == true
        lean_pair = lean_results.fetch(id)
        lean_accept = lean_pair.fetch("check_claim")
        lean_ast_accept = lean_pair.fetch("ruby_ast_eval")
        unless ruby_accept == lean_accept && lean_accept == lean_ast_accept
          diff_mismatches << {
            "id" => id,
            "ruby_accept" => ruby_accept,
            "lean_accept" => lean_accept,
            "lean_ruby_ast_accept" => lean_ast_accept
          }
        end
      end

      all_canon_matched = rows.all? { |r| r["matched"] }

      status =
        if !universal_theorems_verified
          "theorem_audit_failed"
        elsif !emitted_check["matched"]
          "emitted_ruby_mismatch"
        elsif !all_canon_matched || !diff_mismatches.empty?
          "mismatch_detected"
        else
          "verified"
        end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_lean_ruby_correspondence",
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "status" => status,
        "correspondence_scope" => "universal_ruby_ast_equivalence_proved",
        "universal_ast_correspondence_proved" => universal_theorems_verified,
        "universal_all_input_correspondence_proved" => universal_theorems_verified,
        "universal_theorems" => UNIVERSAL_THEOREMS,
        "axioms_by_theorem" => axioms_by_theorem,
        "unapproved_axioms" => unapproved_axioms,
        "emitted_ruby_check" => emitted_check,
        "differential_testing" => {
          "seed" => differential_seed,
          "count" => diff.length,
          "matched_count" => diff.length - diff_mismatches.length,
          "mismatches" => diff_mismatches
        },
        "tcb_boundary" => {
          "proved_in_lean_kernel_for_all_inputs" => [
            "Rails.SoundnessGap178.ruby_claim_checker_equiv_all_inputs (∀ c : Claim)",
            "Rails.SoundnessGap178.ruby_claim_checker_iff_guarantee (∀ c : Claim)",
            "Rails.SoundnessGap178.ruby_claim_checker_sound_all_inputs (∀ c : Claim)",
            "Rails.SoundnessGap178.ruby_claim_checker_complete_all_inputs (∀ c : Claim)",
            "Rails.SoundnessGap178.ruby_claim_checker_qualifies"
          ],
          "explicit_tcb_not_proved_in_lean" => [
            "Lean->Ruby pretty-printer (emitRubyClaimExpr / emitRubyClaimCheckerFile)",
            "Ruby Ripper readback parser",
            "CRuby/MRI interpreter runtime"
          ]
        },
        "guarantee_boundary" => "Universal all-input equivalence between Rails.SoundnessGap178.checkClaim and the Ruby claim-checker AST operational semantics (evalRubyClaimExpr) is proved in the Lean 4 kernel (∀ c : Claim) with standard axioms only, and the emitted Ruby module is verified by byte/SHA-256 + Ripper AST readback + canonical and randomized CRuby differential tests. The pretty-printer, Ripper parser, and CRuby/MRI runtime remain the explicit TCB.",
        "cases" => rows
      }
    end
  end
end
