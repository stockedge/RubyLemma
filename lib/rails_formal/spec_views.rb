# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "replay_evidence"
require_relative "semantic_diff"
require_relative "proof_carrying"
require_relative "trusted_approval"

module RailsFormal
  # Human-facing views generated from the same refinement/model documents that
  # the proof pipeline uses. They are deliberately traceable: every box, edge,
  # and permission row carries a source path or an explicit boundary.
  module SpecViews
    class InvalidModel < ArgumentError; end

    # Extracts the executable fragment of a Quint module: variables, constants,
    # action branches (guards and assignments), assumptions, and invariants.
    # This is intentionally a small parser, not a Quint implementation. A body it
    # cannot parse is reported as a parse error and callers fail closed.
    class QuintModel
      DECLARATION = /\A(?<indent>\s*)(?:(?<pure>pure)\s+)?(?<keyword>val|var|action|assume|invariant|type)\b(?<rest>.*)\z/

      attr_reader :path, :source, :sha256

      def self.parse(source, path: nil)
        new(source, path: path).parse
      end

      def initialize(source, path: nil)
        @source = source.to_s
        @path = path
        @sha256 = Digest::SHA256.hexdigest(@source)
      end

      def parse
        cleaned = strip_comments(@source)
        errors = balanced?(cleaned) ? [] : ["unbalanced braces or parentheses"]
        module_name = cleaned[/\bmodule\s+([A-Za-z_][A-Za-z0-9_.]*)\s*\{/, 1]
        lines = cleaned.lines
        declarations = collect_declarations(lines, errors)
        variables = declarations.select { |row| row[:keyword] == "var" }.map do |row|
          name, type = row[:rest].strip.split(":", 2)
          { "name" => name.to_s.strip, "type" => type.to_s.strip, "line" => row[:line] }
        end
        constants = declarations.select { |row| %w[val].include?(row[:keyword]) && row[:pure] }.to_h do |row|
          rest = row[:rest].strip
          name = rest[/\A([A-Za-z_][A-Za-z0-9_]*)/, 1]
          value = rest.split("=", 2)[1].to_s.strip
          [name, literal_value(value)]
        end
        assumptions = declarations.select { |row| row[:keyword] == "assume" }.map do |row|
          name, expression = split_assignment(row[:rest])
          { "id" => name, "expression" => expression, "line" => row[:line] }
        end
        invariants = declarations.select { |row| row[:keyword] == "invariant" }.map do |row|
          name, expression = split_assignment(row[:rest])
          { "id" => name, "expression" => expression, "line" => row[:line] }
        end
        actions = declarations.select { |row| row[:keyword] == "action" }.map do |row|
          parse_action(row, errors)
        end
        parse_status = errors.empty? ? "parsed" : "parse_error"
        {
          "schema_version" => 1,
          "kind" => "rails_formal_quint_model",
          "path" => path,
          "sha256" => sha256,
          "module" => module_name,
          "variables" => variables,
          "constants" => constants,
          "assumptions" => assumptions,
          "invariants" => invariants,
          "actions" => actions,
          "parse_status" => parse_status,
          "errors" => errors,
          "source_lines" => lines.length,
          "limitations" => [
            "Only the declaration/action/assignment fragment used by the sample models is parsed.",
            "Quint semantics such as type checking, imports, instances, and temporal operators are not evaluated.",
            "Branch guards and updates are preserved as source text for downstream checks."
          ]
        }
      end

      private

      def strip_comments(text)
        output = +""
        index = 0
        in_string = false
        while index < text.length
          char = text[index]
          if in_string
            output << char
            if char == "\\"
              index += 1
              output << text[index] if index < text.length
            elsif char == '"'
              in_string = false
            end
            index += 1
          elsif char == '"'
            in_string = true
            output << char
            index += 1
          elsif text[index, 2] == "//"
            index = text.index("\n", index) || text.length
          elsif text[index, 2] == "/*"
            closing = text.index("*/", index + 2) || text.length
            output << text[index...closing].gsub(/[^\n]/, "")
            index = closing + 2
          else
            output << char
            index += 1
          end
        end
        output
      end

      def balanced?(text)
        stack = []
        in_string = false
        text.each_char.with_index do |char, index|
          if in_string
            if char == "\\"
              next
            elsif char == '"'
              in_string = false
            end
            next
          end
          in_string = true if char == '"'
          stack << char if ["(", "{", "["].include?(char)
          next unless [")", "}", "]"].include?(char)

          expected = { ")" => "(", "}" => "{", "]" => "[" }.fetch(char)
          return false unless stack.pop == expected
          _ = index
        end
        stack.empty? && !in_string
      end

      def collect_declarations(lines, errors)
        rows = []
        lines.each_with_index do |line, index|
          match = DECLARATION.match(line.chomp)
          next unless match

          keyword = match[:keyword]
          rest = match[:rest]
          rows << { keyword: keyword, pure: !match[:pure].nil?, indent: match[:indent].length,
                    rest: rest, line: index + 1 }
        end
        rows.each_with_index do |row, index|
          next unless row[:keyword] == "action"

          start_line = row[:line]
          next_row = rows[(index + 1)..]&.find { |candidate| candidate[:line] > start_line && candidate[:indent] <= row[:indent] && candidate[:keyword] != "type" }
          end_line = next_row ? next_row[:line] - 1 : lines.length
          row[:body] = lines[(start_line - 1)...end_line].join
          errors << "action at line #{start_line} has an empty body" if row[:body].split("=", 2)[1].to_s.strip.empty?
        end
        rows
      end

      def parse_action(row, errors)
        name, body = row[:body].to_s.split("=", 2)
        name = name.to_s.sub(/\A\s*action\s+/, "").strip
        body = body.to_s.strip
        if body.start_with?("any")
          parsed = parse_any_body(body, name, row[:line], errors)
          return {
            "id" => name,
            "line" => row[:line],
            "branch_mode" => "any",
            "composition" => parsed[:composition],
            "branches" => parsed[:branches],
            "unsupported_members" => parsed[:unsupported]
          }
        end
        branch_mode = body.start_with?("if") ? "if_else" : "single"
        branches = body.start_with?("if") ? parse_if_chain(body, name, row[:line], errors) : [branch("true", body, row[:line])]
        errors << "action #{name} at line #{row[:line]} parsed no branches" if branches.empty?
        {
          "id" => name,
          "line" => row[:line],
          "branch_mode" => branch_mode,
          "composition" => [],
          "branches" => branches,
          "unsupported_members" => []
        }
      rescue InvalidModel => error
        errors << "action #{name} at line #{row[:line]}: #{error.message}"
        {
          "id" => name,
          "line" => row[:line],
          "branch_mode" => "invalid",
          "composition" => [],
          "branches" => [],
          "unsupported_members" => []
        }
      end

      def parse_any_body(body, action, line, errors)
        rest = body.sub(/\Aany\b\s*/, "")
        inner, trailing = take_group(rest, "{", "}")
        cleaned_trailing = trailing.to_s.strip
        cleaned_trailing = "" if cleaned_trailing == "}"
        errors << "action #{action} at line #{line} has unparsed text: #{cleaned_trailing[0, 40].inspect}" unless cleaned_trailing.empty?
        composition = []
        branches = []
        unsupported = []
        split_top_level(inner, ",").each do |item|
          stripped = item.strip
          next if stripped.empty?

          if stripped.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
            composition << stripped
          elsif stripped.start_with?("if")
            branches.concat(parse_if_chain(stripped, action, line, errors))
          elsif stripped.start_with?("all") || stripped.include?("'")
            branches << branch("true", stripped, line)
          else
            unsupported << stripped
          end
        end
        { composition: composition, branches: branches, unsupported: unsupported }
      end

      def split_top_level(text, delimiter)
        parts = []
        current = +""
        depth = 0
        in_string = false
        text.each_char.with_index do |char, index|
          if in_string
            current << char
            in_string = false if char == '"' && text[index - 1] != "\\"
            next
          end
          if char == '"'
            in_string = true
            current << char
          elsif ["(", "{", "["].include?(char)
            depth += 1
            current << char
          elsif [")", "}", "]"].include?(char)
            depth -= 1
            current << char
          elsif char == delimiter && depth.zero?
            parts << current
            current = +""
          else
            current << char
          end
        end
        parts << current unless current.empty?
        parts
      end

      def parse_if_chain(text, action, line, errors)
        branches = []
        rest = text.strip
        while rest.start_with?("if")
          rest = rest.sub(/\Aif\b\s*/, "")
          guard, rest = take_group(rest, "(", ")")
          block, rest = take_group(rest, "{", "}")
          branches << branch(guard, block, line)
          rest = rest.lstrip
          break unless rest.start_with?("else")

          rest = rest.sub(/\Aelse\b\s*/, "").lstrip
          if rest.start_with?("if")
            next
          end
          block, rest = take_group(rest, "{", "}")
          branches << branch("true", block, line)
          break
        end
        cleaned_rest = rest.strip
        cleaned_rest = "" if cleaned_rest == "}"
        errors << "action #{action} at line #{line} has unparsed text: #{cleaned_rest[0, 40].inspect}" unless cleaned_rest.empty?
        branches
      end

      def branch(guard, block, line)
        updates = {}
        block.to_s.scan(/([A-Za-z_][A-Za-z0-9_]*)'\s*=\s*([^,\n}]+)/) do |name, expression|
          updates[name] = expression.strip
        end
        { "guard" => guard.strip, "updates" => updates, "line" => line }
      end

      def take_group(text, open, close)
        stripped = text.lstrip
        raise InvalidModel, "expected #{open}" unless stripped.start_with?(open)

        depth = 0
        in_string = false
        start = nil
        stripped.each_char.with_index do |char, index|
          if in_string
            in_string = false if char == '"' && stripped[index - 1] != "\\"
            next
          end
          if char == '"'
            in_string = true
          elsif char == open
            depth += 1
            start = index + 1 if depth == 1
          elsif char == close
            depth -= 1
            return [stripped[start...index], stripped[(index + 1)..]] if depth.zero?
          end
        end
        raise InvalidModel, "unbalanced #{open}#{close}"
      end

      def composition_members(body)
        inner = body.sub(/\Aany\b\s*/, "")
        inner = inner[inner.index("{")..] if inner.include?("{")
        inner = inner.delete_prefix("{").delete_suffix("}")
        inner.split(",").map(&:strip).reject(&:empty?)
      end

      def split_assignment(rest)
        name, expression = rest.split("=", 2)
        [name.to_s.strip, expression.to_s.strip]
      end

      def literal_value(text)
        case text
        when /\A-?\d+\z/ then Integer(text)
        when "true" then true
        when "false" then false
        when /\A".*"\z/ then text[1...-1]
        else text
        end
      end
    end

    # Versioned and independently approved descriptive (implementation-derived)
    # and normative (human-approved) specifications. The registry never edits a
    # normative entry in place and rejects CI/auto approval or rationale that
    # weakens a requirement to match an implementation bug.
    class SpecificationRegistry
      AUTO_APPROVERS = %w[system ci bot automated auto agent].freeze
      BUG_JUSTIFICATION = /(implementation|code|observed).{0,80}(bug|defect|mismatch|behavio[u]?r)|to match (the )?(implementation|code)|auto.?weaken/i
      NORMATIVE_PROVENANCE = %w[human_requirement stakeholder_requirement regulatory_requirement].freeze
      DESCRIPTIVE_PROVENANCE = %w[implementation_derivation observation inferred_from_code].freeze

      def initialize(descriptive: [], normative: [], domains: {}, previous_normative: [], smt: true,
                     reviewer_keys: {}, trusted_reviewers: [], revoked_approval_ids: [], now: Time.now.utc)
        @descriptive = Array(descriptive)
        @normative = Array(normative)
        @domains = domains
        @previous_normative = Array(previous_normative)
        @smt = smt
        @reviewer_keys = reviewer_keys || {}
        @trusted_reviewers = trusted_reviewers || []
        @revoked_approval_ids = Array(revoked_approval_ids).map(&:to_s)
        @now = now
        @verified_approvals = {}
      end

      def report
        problems = []
        entries = {}
        (@descriptive + @normative).group_by { |entry| entry.fetch("id") }.each do |id, rows|
          descriptive = rows.find { |row| row["kind"] == "descriptive" }
          normative = rows.find { |row| row["kind"] == "normative" }
          problems << "#{id}: multiple descriptive entries" if rows.count { |row| row["kind"] == "descriptive" } > 1
          problems << "#{id}: multiple normative entries" if rows.count { |row| row["kind"] == "normative" } > 1
          entries[id] = { "descriptive" => descriptive, "normative" => normative }
        end

        (entries.keys - @normative.map { |row| row["id"] }).each { |id| problems << "#{id}: descriptive entry has no normative requirement" }
        @normative.each { |entry| problems.concat(validate_normative(entry)) }
        @descriptive.each { |entry| problems.concat(validate_descriptive(entry)) }

        comparisons = []
        entries.each do |id, pair|
          next unless pair["descriptive"] && pair["normative"]

          comparison = compare_pair(id, pair["descriptive"], pair["normative"])
          comparisons << comparison
          problems.concat(comparison.fetch("problems"))
        end
        weakening = weakening_checks
        problems.concat(weakening.fetch("problems"))
        approval_checks = @normative.map do |entry|
          verification = verified_approval(entry)
          { "id" => entry["id"], "valid" => verification.fetch("valid"),
            "approval_id" => verification.dig("approval", "approval_id"),
            "reviewer" => verification.dig("approval", "reviewer"),
            "issues" => verification.fetch("issues") }
        end
        status = if weakening.fetch("status") == "invalid" || problems.any? { |problem| problem.start_with?("error:") }
          "invalid"
        elsif problems.any? || approval_checks.any? { |check| !check.fetch("valid") }
          "needs_review"
        else
          "approved"
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_specification_registry",
          "status" => status,
          "smt_enabled" => @smt,
          "descriptive_version" => version_set(@descriptive),
          "normative_version" => version_set(@normative),
          "entries" => entries.map do |id, pair|
            {
              "id" => id,
              "descriptive" => pair["descriptive"] ? summary(pair["descriptive"]) : nil,
              "normative" => pair["normative"] ? summary(pair["normative"]) : nil
            }
          end,
          "comparisons" => comparisons,
          "weakening_checks" => weakening.fetch("checks"),
          "approval_checks" => approval_checks,
          "approval_required" => @normative.reject { |entry| verified_approval(entry).fetch("valid") }.map { |entry| entry["id"] },
          "problems" => problems,
          "rules" => [
            "Descriptive and normative specifications have separate versions and provenance.",
            "Normative approval requires a signed record from a configured reviewer key with normative-requirement authority.",
            "Approval is bound to the requirement id, version, formal digest, natural-language digest, and validity window.",
            "A CI/bot/self-declared approval and a bare reviewer name are rejected.",
            "Semantic equality is approved only after a real SMT check; finite enumeration alone is not equality.",
            "A normative requirement is never rewritten automatically to match implementation behavior; weakening requires an explicit human requirement-change record."
          ],
          "limitations" => [
            "The registry checks the supplied documents and key configuration; it cannot prove that the reviewer understood them.",
            "Finite-domain comparisons do not establish semantic equivalence.",
            "A solver timeout, unknown, or unsupported result keeps the comparison unverified.",
            "The reviewer key map is trusted input; key custody and revocation are external responsibilities."
          ]
        }
      end

      def to_markdown
        data = report
        lines = ["# Specification Registry", "", "Status: `#{data.fetch('status')}`", "",
                 "| ID | Descriptive | Normative | Approval |", "|---|---|---|---|"]
        data.fetch("entries").each do |entry|
          descriptive = entry["descriptive"] || {}
          normative = entry["normative"] || {}
          lines << "| #{entry['id']} | v#{descriptive['version'] || '-'} | v#{normative['version'] || '-'} | #{normative.dig('approval', 'status') || 'unapproved'} |"
        end
        lines.concat(["", "## Natural language and formal correspondence", ""])
        data.fetch("entries").each do |entry|
          normative = entry["normative"]
          next unless normative

          lines << "### #{entry['id']} (normative v#{normative['version']})"
          lines << ""
          lines << "- Natural language: #{normative.dig('natural_language', 'text') || '(missing)'}"
          lines << "- Formal: `#{normative.dig('formal', 'expression') || '(missing)'}`"
          lines << "- Ambiguities: #{Array(normative['ambiguities']).empty? ? 'none declared' : Array(normative['ambiguities']).map { |item| item['text'] }.join('; ')}"
          lines << "- Counterexamples: #{Array(normative['counterexamples']).empty? ? 'none declared' : Array(normative['counterexamples']).map { |item| item['description'] || item }.join('; ')}"
          lines << ""
        end
        lines.concat(["## Problems", ""])
        data.fetch("problems").each { |problem| lines << "- #{problem}" }
        lines << ""
        lines.join("\n")
      end

      def self.approve(entry, approver: nil, rationale: nil, approved_at: nil, change_request: nil,
                       approval: nil, reviewer_keys: {}, trusted_reviewers: [], now: Time.now.utc,
                       revoked_approval_ids: [])
        raise ArgumentError, "only normative entries can be approved" unless entry["kind"] == "normative"
        raise ArgumentError, "approver must be a human, not #{approver.inspect}" if AUTO_APPROVERS.include?(approver.to_s.downcase)
        raise ArgumentError, "normative entry must declare a version" if entry["version"].to_s.strip.empty?
        if approval.nil?
          raise ArgumentError,
                "a reviewer name alone is not approval; pass an authenticated, signed approval record with reviewer keys"
        end
        raise ArgumentError, "approval must be an object" unless approval.is_a?(Hash)

        reason = (rationale || approval["reason"]).to_s
        raise ArgumentError, "rationale is required" if reason.strip.empty?
        if reason.match?(BUG_JUSTIFICATION) && (change_request || approval["change_request"]).to_s.strip.empty?
          raise ArgumentError, "normative weakening that cites implementation behavior requires an explicit requirement-change record"
        end

        verified = TrustedApproval.verify(
          approval, reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers, now: now,
          revoked_ids: revoked_approval_ids,
          expected: {
            "requirement_id" => entry["id"],
            "requirement_version" => entry["version"],
            "formal_sha256" => formal_hash(entry),
            "natural_language_sha256" => natural_language_hash(entry)
          },
          required_authority: "normative_requirement_approval", subject_scope: entry["id"]
        )
        if approver && approver.to_s != verified["reviewer"].to_s
          raise ArgumentError, "approver #{approver.inspect} does not match the signed reviewer"
        end
        if AUTO_APPROVERS.include?(verified["reviewer"].to_s.downcase)
          raise ArgumentError, "automated reviewer #{verified['reviewer'].inspect} cannot approve a normative requirement"
        end
        approval_record = verified.merge(
          "status" => "approved",
          "approver" => verified["reviewer"],
          "approved_at" => approved_at || verified["issued_at"],
          "rationale" => reason,
          "change_request" => change_request || verified["change_request"],
          "approved_formal_sha256" => formal_hash(entry),
          "approved_natural_language_sha256" => natural_language_hash(entry)
        )
        key_entry = TrustedApproval.reviewer_key_entry(reviewer_keys, verified["reviewer"])
        if key_entry["key"].to_s.length >= 16
          approval_record = TrustedApproval.sign(approval_record, key: key_entry["key"])
        end
        entry.merge(
          "approval" => approval_record,
          "history" => Array(entry["history"]) + [{
            "action" => "approved", "approver" => verified["reviewer"],
            "at" => approved_at || verified["issued_at"], "approval_id" => verified["approval_id"]
          }]
        )
      end

      def self.formal_hash(entry)
        Digest::SHA256.hexdigest(JSON.generate(entry.fetch("formal")))
      end

      def self.natural_language_hash(entry)
        natural = entry.fetch("natural_language")
        text = natural.is_a?(Hash) ? natural["text"] : natural
        Digest::SHA256.hexdigest(text.to_s)
      end

      private

      def validate_normative(entry)
        problems = []
        problems << "error: #{entry['id']}: normative entry must declare a version" if entry["version"].to_s.strip.empty?
        provenance = entry["provenance"] || {}
        problems << "error: #{entry['id']}: normative provenance must be human/stakeholder, got #{provenance['kind'].inspect}" unless NORMATIVE_PROVENANCE.include?(provenance["kind"])
        problems << "error: #{entry['id']}: normative entry needs a natural-language requirement" if entry["natural_language"].to_s.strip.empty?
        formal = entry["formal"]
        problems << "error: #{entry['id']}: normative entry needs a formal expression" unless formal.is_a?(Hash) && formal["expression"].to_s.strip != ""
        verification = verified_approval(entry)
        problems.concat(verification.fetch("issues"))
        approval = entry["approval"] || {}
        if approval["approved_formal_sha256"] && approval["approved_formal_sha256"] != self.class.formal_hash(entry)
          problems << "error: #{entry['id']}: approval is stale because the formal expression changed"
        end
        if approval["approved_natural_language_sha256"] && approval["approved_natural_language_sha256"] != self.class.natural_language_hash(entry)
          problems << "error: #{entry['id']}: approval is stale because the natural-language requirement changed"
        end
        if verification.fetch("valid") && approval["reason"].to_s.strip.empty?
          problems << "error: #{entry['id']}: approval has no change rationale"
        end
        if verification.fetch("valid") && approval["requirement_id"] != entry["id"]
          problems << "error: #{entry['id']}: approval is bound to a different requirement"
        end
        if verification.fetch("valid") && approval["requirement_version"] != entry["version"]
          problems << "error: #{entry['id']}: approval is bound to a different requirement version"
        end
        ambiguities = Array(entry["ambiguities"])
        ambiguities.each do |ambiguity|
          problems << "#{entry['id']}: unresolved ambiguity #{ambiguity['text'].inspect}" unless ambiguity["resolution"].to_s.strip != ""
        end
        open_counterexamples = Array(entry["counterexamples"]).select { |item| item.is_a?(Hash) && item["status"] == "open" }
        problems << "error: #{entry['id']}: approved requirement has #{open_counterexamples.length} open counterexample(s)" if open_counterexamples.any?
        problems << "#{entry['id']}: correspondence between natural language and formal expression is not declared" if Array(entry["correspondence"]).empty?
        problems
      end

      def validate_descriptive(entry)
        problems = []
        provenance = entry["provenance"] || {}
        unless DESCRIPTIVE_PROVENANCE.include?(provenance["kind"])
          problems << "error: #{entry['id']}: descriptive provenance must be implementation-derived, got #{provenance['kind'].inspect}"
        end
        problems << "#{entry['id']}: descriptive spec has no source hash" if provenance["sha256"].to_s.strip.empty?
        problems
      end

      def compare_pair(id, descriptive, normative)
        problems = []
        left = descriptive.dig("formal", "expression")
        right = normative.dig("formal", "expression")
        return { "id" => id, "status" => "incomparable", "problems" => ["#{id}: descriptive or normative formal expression missing"] } unless left && right

        domains = @domains[id] || @domains
        report = begin
          SemanticDiff.expressions(old_source: left, new_source: right, domains: domains, smt: @smt)
        rescue SemanticDiff::InvalidDiff => error
          { "status" => "incomparable", "error" => error.message, "witnesses" => [] }
        end
        smt = report["smt"]
        semantic_status = report.fetch("status")
        comparison_status = if semantic_status == "differences_found"
          "differences_found"
        elsif semantic_status == "no_observed_difference" && report["domain_size"].to_i.positive?
          if !@smt || !smt.is_a?(Hash)
            "unverified_no_smt"
          elsif smt["status"] == "equivalent_over_allowed_domain"
            "equivalent_with_smt"
          elsif smt["status"] == "distinguishable"
            "differences_found"
          else
            "unverified_smt_#{smt['status']}"
          end
        else
          "incomplete"
        end

        if semantic_status == "differences_found"
          problems << "#{id}: implementation-derived spec differs from the approved normative requirement (#{report.fetch('witness_count')} witness(es)); the normative spec must not be weakened automatically"
        elsif smt.is_a?(Hash) && smt["status"] == "distinguishable"
          problems << "#{id}: SMT found a difference outside the supplied finite domain; the normative spec must not be weakened automatically"
        elsif semantic_status == "incomparable"
          problems << "#{id}: descriptive and normative specs are incomparable; no equality claim"
        elsif @smt && smt.is_a?(Hash) && smt["status"] == "solver_unavailable"
          problems << "#{id}: SMT was requested but the solver is unavailable; no symbolic equality claim"
        elsif @smt && smt.is_a?(Hash) && %w[unknown timeout unsupported solver_error].include?(smt["status"])
          problems << "#{id}: SMT returned #{smt['status']}; no symbolic equality claim"
        elsif semantic_status == "incomplete" || report["domain_size"].to_i.zero?
          problems << "#{id}: semantic comparison is incomplete (empty or unevaluable domain); no equality claim"
        elsif !@smt || !smt.is_a?(Hash)
          problems << "#{id}: symbolic SMT equivalence was not checked; finite enumeration alone is not equality"
        elsif comparison_status == "equivalent_with_smt"
          # The finite domain and the solver agree; the report is still not a
          # proof that the human requirement was understood.
        else
          problems << "#{id}: semantic comparison has no accepted equivalence result"
        end
        { "id" => id, "status" => comparison_status, "semantic_status" => semantic_status,
          "witnesses" => report.fetch("witnesses", []), "domain_size" => report["domain_size"],
          "smt" => smt, "problems" => problems }
      end

      def weakening_checks
        problems = []
        checks = @previous_normative.map do |previous|
          current = @normative.find { |entry| entry["id"] == previous["id"] }
          next unless current
          next unless previous.dig("formal", "expression") && current.dig("formal", "expression")

          domains = @domains[current["id"]] || @domains
          forward = SemanticDiff.implication(left_source: previous.dig("formal", "expression"),
                                             right_source: current.dig("formal", "expression"), domains: domains, smt: @smt)
          reverse = SemanticDiff.implication(left_source: current.dig("formal", "expression"),
                                             right_source: previous.dig("formal", "expression"), domains: domains, smt: @smt)
          next { "id" => current["id"], "status" => "inconclusive", "reason" => forward["error"] || "no comparable expressions" } unless %w[holds_over_supplied_domain does_not_hold].include?(forward["status"]) && %w[holds_over_supplied_domain does_not_hold].include?(reverse["status"])

          # New is weaker when an old-allowed behavior is no longer allowed:
          # reverse implication (new -> old) fails.
          weakening = reverse.fetch("status") == "does_not_hold"
          approval = current["approval"] || {}
          verification = verified_approval(current)
          provenance = current["provenance"] || {}
          auto = AUTO_APPROVERS.include?(approval["approver"].to_s.downcase) || provenance["kind"].to_s == "implementation_derivation"
          bug = approval["rationale"].to_s.match?(BUG_JUSTIFICATION)
          change_request = approval["change_request"].to_s
          status = if !weakening
            "no_weakening_observed"
          elsif auto || bug
            problems << "error: #{current['id']}: rejected automatic weakening of a normative requirement"
            "rejected_auto_weakening"
          elsif !verification.fetch("valid") || change_request.strip.empty?
            problems << "error: #{current['id']}: normative weakening lacks an authenticated human requirement-change record"
            "unapproved_weakening"
          elsif !@smt || forward.dig("smt", "status") != "unsat_implies" || reverse.dig("smt", "status") != "sat_counterexample"
            problems << "error: #{current['id']}: normative weakening lacks a symbolic SMT check"
            "unverified_weakening"
          else
            "approved_requirement_change"
          end
          { "id" => current["id"], "status" => status, "witnesses" => reverse.fetch("witnesses", []),
            "smt" => forward["smt"] || reverse["smt"] }
        end.compact
        status = problems.empty? ? "valid" : "invalid"
        { "status" => status, "problems" => problems, "checks" => checks }
      end

      def version_set(entries)
        entries.map { |entry| { "id" => entry["id"], "version" => entry["version"], "hash" => Digest::SHA256.hexdigest(JSON.generate(entry)) } }
      end

      def summary(entry)
        {
          "version" => entry["version"],
          "kind" => entry["kind"],
          "provenance" => entry["provenance"],
          "formal" => entry["formal"],
          "natural_language" => entry["natural_language"].is_a?(Hash) ? entry["natural_language"] : { "text" => entry["natural_language"] },
          "approval" => entry["approval"],
          "ambiguities" => entry["ambiguities"] || [],
          "counterexamples" => entry["counterexamples"] || [],
          "correspondence" => entry["correspondence"] || [],
          "hash" => Digest::SHA256.hexdigest(JSON.generate(entry))
        }
      end

      def approved?(entry)
        verified_approval(entry).fetch("valid")
      end

      # Verify the signed approval against the current entry content, subject,
      # version, authority, validity window, and revocation state. A cached
      # result is safe because entries are not mutated during a report.
      def verified_approval(entry)
        @verified_approvals[entry.object_id] ||= begin
          approval = entry["approval"]
          if !approval.is_a?(Hash) || approval["status"] != "approved"
            { "valid" => false, "issues" => ["error: #{entry['id']}: signed human approval is required before the normative requirement is used"] }
          else
            begin
              verified = TrustedApproval.verify(
                approval, reviewer_keys: @reviewer_keys, trusted_reviewers: @trusted_reviewers,
                now: @now, revoked_ids: @revoked_approval_ids,
                expected: {
                  "requirement_id" => entry["id"],
                  "requirement_version" => entry["version"],
                  "formal_sha256" => self.class.formal_hash(entry),
                  "natural_language_sha256" => self.class.natural_language_hash(entry)
                },
                required_authority: "normative_requirement_approval", subject_scope: entry["id"]
              )
              if AUTO_APPROVERS.include?(verified["reviewer"].to_s.downcase)
                raise TrustedApproval::Invalid, "automated reviewer #{verified['reviewer'].inspect} cannot approve"
              end
              { "valid" => true, "approval" => verified, "issues" => [] }
            rescue TrustedApproval::Invalid => error
              { "valid" => false, "issues" => ["error: #{entry['id']}: approval is not authenticated: #{error.message}"] }
            end
          end
        end
      end
    end

    # #39 Specification map: concepts, operations, permission matrix, Mermaid
    # state diagram, invariants, and evidence/boundary links.
    class SpecificationMap
      ALLOWED_AUTH_OPS = %w[const eq neq and or not supervises if outcome].freeze
      AUTH_OUTCOMES = %w[allowed denied conditional unknown].freeze
      DEFAULT_MAX_STATES = 2000
      DEFAULT_MAX_TRANSITIONS = 10_000
      HEX64 = /\A[0-9a-f]{64}\z/

      def initialize(model:, refinement:, plan:, proof_bindings: [], quint: nil, registry: nil, root: nil,
                     authorization_ir: nil, authorization_source_path: nil, verified_evidence: nil,
                     route_inventory: nil, reference_ir: nil, max_states: nil, max_transitions: nil)
        @model = model
        @refinement = refinement
        @plan = plan
        @proof_bindings = proof_bindings
        @quint = normalize_quint(quint)
        @registry = registry
        @root = root
        @authorization_ir = authorization_ir
        @authorization_source_path = authorization_source_path
        @verified_evidence = verified_evidence
        @route_inventory = route_inventory
        @reference_ir = reference_ir
        @max_states = max_states
        @max_transitions = max_transitions
      end

      def to_h
        validate!
        quint_summary = @quint ? quint_summary(@quint) : nil
        projected = quint_state_model
        states_data = projected ? projected.fetch("states") : @model.fetch("states")
        transitions_data = projected ? projected.fetch("transitions") : transitions(projected)
        curated_transitions_data = transitions(projected)
        perm_matrix = permission_matrix
        rules_view = rule_links
        route_coverage_data = route_coverage_report
        governance_data = governance_summary
        validation_data = validation_report(
          perm_matrix: perm_matrix,
          curated_transitions_data: curated_transitions_data,
          projected: projected,
          rules_view: rules_view,
          route_coverage: route_coverage_data,
          governance: governance_data
        )
        {
          "schema_version" => 1,
          "kind" => "rails_formal_specification_map",
          "workflow" => @model.fetch("workflow"),
          "source" => @model.fetch("source"),
          "source_kind" => @model["source_kind"] || "curated_model_document",
          "source_sha256" => model_source_digest,
          "concepts" => concepts,
          "operations" => operations,
          "states" => states_data,
          "initial_states" => initial_labels_for(projected),
          "state_basis" => projected ? projected.fetch("state_basis") : state_basis,
          "transitions" => transitions_data,
          "curated_transitions" => curated_transitions_data,
          "invariants" => invariants,
          "permission_matrix" => perm_matrix,
          "route_coverage" => route_coverage_data,
          "governance" => governance_data,
          "validation" => validation_data,
          "properties" => properties,
          "rule_links" => rules_view,
          "proof_bindings" => @proof_bindings,
          "boundaries" => @model.fetch("boundaries") + plan_boundaries + quint_boundaries,
          "evidence" => {
            "abstract_state" => @refinement.fetch("abstract_state"),
            "observations" => @refinement.fetch("observations"),
            "effect_contract" => @refinement.fetch("effect_contract")
          },
          "quint" => quint_summary,
          "quint_derived" => quint_derived(quint_summary),
          "quint_state_model" => projected,
          "verification" => verification_summary(quint_summary, projected, curated_transitions_data, perm_matrix,
                                                  validation_data),
          "assurance" => assurance_summary(projected, perm_matrix),
          "limitations" => [
            "The map is a view of curated and generated model documents; it does not prove that the Rails implementation refines every arrow.",
            "An invariant appears here only because a model or proof names it; its verified status requires backed evidence, never a bare plan status.",
            "Unmodelled callbacks, jobs, caches, and DBMS isolation remain outside the diagram.",
            "Requirements without a formal source or verified evidence are labelled unverified, not stated as facts.",
            "Generated Quint states explore full concrete state signatures first and then project onto declared predicates over finite domains; truncation, out-of-domain updates, and unsupported constructs are reported explicitly.",
            "Validation findings cover only the supplied model, Quint projection, routes, links, and registry; an empty finding list is not a whole-system proof."
          ]
        }
      end

      def to_markdown
        SpecificationMapRenderer.new(to_h).to_markdown
      end

      # Compares the explored concrete states and projected abstract edges
      # against an independent reference exploration / canonical transition IR.
      def diff_with_reference_ir(reference_ir)
        projected = quint_state_model
        raise InvalidModel, "cannot diff without a Quint state projection" unless projected
        raise InvalidModel, "reference_ir must be a Hash" unless reference_ir.is_a?(Hash)

        diff_projected_with_reference(projected, reference_ir)
      end

      def diff_projected_with_reference(projected, reference_ir)
        actual_concrete = projected.fetch("concrete_states").map { |s| canonical_concrete_key_from_hash(s) }.sort.uniq
        ref_concrete = Array(reference_ir["concrete_states"]).map { |s| canonical_concrete_key_from_hash(s) }.sort.uniq

        actual_edges = projected.fetch("transitions").map { |t| [t.fetch("from"), t.fetch("to"), t.fetch("operation")] }.sort.uniq
        ref_edges = Array(reference_ir["abstract_edges"]).map { |e| [e.fetch("from"), e.fetch("to"), e.fetch("operation") || e.fetch("action")] }.sort.uniq

        missing_concrete = ref_concrete - actual_concrete
        extra_concrete = actual_concrete - ref_concrete
        missing_edges = ref_edges - actual_edges
        extra_edges = actual_edges - ref_edges
        matched = missing_concrete.empty? && extra_concrete.empty? && missing_edges.empty? && extra_edges.empty?
        {
          "matched" => matched,
          "missing_concrete_states" => missing_concrete,
          "extra_concrete_states" => extra_concrete,
          "missing_abstract_edges" => missing_edges,
          "extra_abstract_edges" => extra_edges
        }
      end

      # Builds the declaration consumed by Simulator from the same Quint
      # projection. This is how the interactive view shows real Quint action
      # guards/updates instead of a separate hand-written simulator fixture.
      def quint_simulator_model
        projected = quint_state_model
        return nil unless projected

        states = projected.fetch("state_basis").map do |label, basis|
          { "id" => label, "values" => basis.fetch("signature") }
        end
        transitions = projected.fetch("transitions").each_with_index.map do |transition, index|
          {
            "id" => "#{transition['operation']}[#{transition['branch']}]",
            "action" => transition["operation"],
            "from" => transition["from"],
            "to" => transition["to"],
            "guard" => transition["guard"],
            "updates" => transition["updates"],
            "basis" => "quint_state_projection",
            "branch" => transition["branch"],
            "modality" => transition["modality"],
            "witness_count" => transition["witness_count"],
            "index" => index
          }
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_quint_simulator_model",
          "workflow" => @model.fetch("workflow"),
          "constants" => @quint.fetch("constants", {}),
          "states" => states,
          "initial" => projected.fetch("initial"),
          "initial_states" => projected.fetch("initial_labels"),
          "transitions" => transitions,
          "business_attributes" => Array(@model.dig("quint_projection", "state_variables")),
          "scope" => {
            "implementation_link" => "Quint projection only; Rails replay must be supplied separately",
            "completeness" => projected.fetch("completeness"),
            "gaps" => ["The simulator follows the declared finite projection; unmodelled Rails callbacks, SQL isolation, jobs, and external services are outside it."]
          }
        }
      end

      private

      def validate!
        %w[workflow source concepts states transitions invariants boundaries].each do |key|
          raise InvalidModel, "spec model is missing #{key}" unless @model.key?(key)
        end
        raise InvalidModel, "states must be a nonempty array" unless @model["states"].is_a?(Array) && !@model["states"].empty?
        raise InvalidModel, "transitions must be an array" unless @model["transitions"].is_a?(Array)
        raise InvalidModel, "refinement has no operations" unless @refinement["operations"].is_a?(Hash)
        raise InvalidModel, "quint model parse failed: #{@quint.fetch('errors').join('; ')}" if @quint && @quint["parse_status"] != "parsed"
      end

      def normalize_quint(quint)
        return nil if quint.nil?
        return quint.to_h if quint.respond_to?(:to_h)

        quint
      end

      def quint_summary(quint)
        {
          "path" => quint["path"],
          "sha256" => quint["sha256"],
          "module" => quint["module"],
          "variables" => quint["variables"],
          "actions" => quint["actions"],
          "invariants" => quint["invariants"],
          "assumptions" => quint["assumptions"],
          "parse_status" => quint["parse_status"]
        }
      end

      def quint_boundaries
        return [] unless @quint

        ["Quint fragment parsed with a bounded action/assignment parser; full Quint semantics remains external.", *Array(@quint["errors"]).map { |error| "Quint parse error: #{error}" }]
      end

      def initial_labels_for(projected)
        return projected.fetch("initial_labels") if projected
        if @model["initial_states"].is_a?(Array) && !@model["initial_states"].empty?
          return @model["initial_states"].map(&:to_s).uniq
        end
        return [@model["initial"].to_s] if @model["initial"] && !@model["initial"].to_s.strip.empty?

        ["unknown"]
      end

      def canonical_concrete_key(values, domain_keys)
        domain_keys.map { |name| [name, values.fetch(name)] }.freeze
      end

      def canonical_concrete_key_from_hash(hash)
        hash.transform_keys(&:to_s).sort_by { |k, _| k }
      end

      def resolve_init_branches(actions_by_id, init_action, visited = {})
        return [] unless init_action
        return [] if visited[init_action["id"]]

        visited = visited.merge(init_action["id"] => true)
        branches = Array(init_action["branches"]).map { |b| [init_action["id"], b] }
        Array(init_action["composition"]).each do |member_id|
          member = actions_by_id[member_id]
          raise InvalidModel, "init composition references unknown action #{member_id.inspect}" unless member

          branches.concat(resolve_init_branches(actions_by_id, member, visited))
        end
        unless Array(init_action["unsupported_members"]).empty?
          raise InvalidModel, "init contains unsupported members: #{init_action['unsupported_members'].inspect}"
        end
        branches
      end

      # 39.R1 / 39.R2 / 39.R3:
      # 1. Derive initial concrete states exclusively from the real Quint `init`
      #    action (fail closed if `init` is missing, empty, or produces no valid
      #    concrete states; never fall back to a hardcoded `"none"`).
      # 2. Explore the full finite concrete state space using the canonical
      #    concrete-state signature as the visited key — NEVER an abstract label.
      # 3. Project concrete states and concrete transitions onto business labels
      #    AFTER exploration, binding every abstract edge to its concrete
      #    transition witnesses (`from_concrete`, `to_concrete`, `action`,
      #    `guard_bindings`, etc.) and computing `may`/`must` modality.
      def quint_state_model
        return nil unless @quint && @quint["parse_status"] == "parsed"

        projection = @model["quint_projection"]
        return nil unless projection.is_a?(Hash)

        domains = projection.fetch("domains")
        raise InvalidModel, "quint_projection.domains must be a non-empty Hash" unless domains.is_a?(Hash) && !domains.empty?

        domain_keys = domains.keys.map(&:to_s).sort
        labels = Array(projection["labels"])
        constants = @quint.fetch("constants", {})
        actions = Array(@quint["actions"])
        actions_by_id = actions.to_h { |a| [a["id"], a] }

        init_action = actions_by_id["init"]
        raise InvalidModel, "Quint model is missing required init action" unless init_action

        init_branches = resolve_init_branches(actions_by_id, init_action)
        raise InvalidModel, "Quint init action has no executable branches" if init_branches.empty?

        initial_concrete_states = []
        seen_init = {}
        init_branches.each do |_src_id, branch|
          updates = branch["updates"] || {}
          raise InvalidModel, "Quint init branch has empty updates" if updates.empty?

          # Evaluate init updates; all domain variables must be assigned by init.
          evaluated = apply_quint_updates({}, updates, constants)
          missing_vars = domain_keys.reject { |k| evaluated.key?(k) }
          unless missing_vars.empty?
            raise InvalidModel, "Quint init branch did not assign variables: #{missing_vars.join(', ')}"
          end
          unless quint_values_valid?(evaluated, domains)
            raise InvalidModel, "Quint init produced out-of-domain state: #{evaluated.inspect}"
          end

          normalized = domain_keys.to_h { |k| [k, evaluated.fetch(k)] }
          key = canonical_concrete_key(normalized, domain_keys)
          unless seen_init[key]
            seen_init[key] = true
            initial_concrete_states << normalized
          end
        end
        raise InvalidModel, "Quint init produced no initial concrete states" if initial_concrete_states.empty?

        state_budget = (@max_states || projection["max_states"] || DEFAULT_MAX_STATES).to_i
        transition_budget = (@max_transitions || projection["max_transitions"] || DEFAULT_MAX_TRANSITIONS).to_i
        raise InvalidModel, "state budget must be positive" unless state_budget.positive?
        raise InvalidModel, "transition budget must be positive" unless transition_budget.positive?

        unsupported_actions = []
        unsupported_guards = []
        out_of_domain_transitions = []
        truncated = false
        truncation_reason = nil

        # Validate compositions and collect executable non-init actions.
        executable_actions = []
        actions.each do |action|
          next if action["id"] == "init"

          unless Array(action["unsupported_members"]).empty?
            unsupported_actions << {
              "action" => action["id"],
              "reason" => "unsupported composition members: #{action['unsupported_members'].join(', ')}"
            }
          end
          Array(action["composition"]).each do |member_id|
            next if actions_by_id.key?(member_id)

            unsupported_actions << {
              "action" => action["id"],
              "member" => member_id,
              "reason" => "composition references unknown action #{member_id.inspect}"
            }
          end
          executable_actions << action unless Array(action["branches"]).empty?
        end

        visited_concrete = {}
        queue = []
        initial_concrete_states.each do |state|
          key = canonical_concrete_key(state, domain_keys)
          if visited_concrete.length >= state_budget
            truncated = true
            truncation_reason = "state budget exceeded (#{state_budget})"
            break
          end
          next if visited_concrete.key?(key)

          visited_concrete[key] = state
          queue << state
        end

        concrete_transitions = []
        until queue.empty? || truncated
          values = queue.shift
          environment = constants.merge(values)

          executable_actions.each do |action|
            break if truncated

            branch_mode = action["branch_mode"] || (Array(action["branches"]).length > 1 ? "if_else" : "single")
            Array(action["branches"]).each_with_index do |branch, index|
              break if truncated

              guard_result = begin
                quint_guard_true?(branch["guard"], environment)
              rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
                unsupported_guards << {
                  "action" => action["id"],
                  "branch" => index,
                  "guard" => branch["guard"],
                  "error" => "#{error.class}: #{error.message}"
                }
                :error
              end
              break if guard_result == :error && branch_mode == "if_else"
              next unless guard_result == true

              next_raw = begin
                apply_quint_updates(values, branch["updates"] || {}, constants)
              rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
                unsupported_guards << {
                  "action" => action["id"],
                  "branch" => index,
                  "guard" => branch["guard"],
                  "error" => "update failed: #{error.class}: #{error.message}"
                }
                :error
              end
              break if next_raw == :error && branch_mode == "if_else"
              next if next_raw == :error

              next_values = domain_keys.to_h { |k| [k, next_raw.fetch(k)] }
              unless quint_values_valid?(next_values, domains)
                out_of_domain_transitions << {
                  "from_concrete" => values,
                  "to_concrete" => next_values,
                  "action" => action["id"],
                  "branch" => index,
                  "guard" => branch["guard"]
                }
                break if branch_mode == "if_else"
                next
              end

              if concrete_transitions.length >= transition_budget
                truncated = true
                truncation_reason = "transition budget exceeded (#{transition_budget})"
                break
              end

              next_key = canonical_concrete_key(next_values, domain_keys)
              unless visited_concrete.key?(next_key)
                if visited_concrete.length >= state_budget
                  truncated = true
                  truncation_reason = "state budget exceeded (#{state_budget})"
                  break
                end
                visited_concrete[next_key] = next_values
                queue << next_values
              end

              witness = {
                "from_concrete" => values,
                "to_concrete" => next_values,
                "action" => action["id"],
                "branch" => index,
                "guard" => branch["guard"],
                "guard_bindings" => extract_guard_bindings(branch["guard"], values, constants),
                "updates" => branch["updates"] || {},
                "source_sha256" => @quint["sha256"],
                "stutter" => (values == next_values)
              }
              concrete_transitions << witness

              # Sequential if / else if / else: only the first matching branch fires.
              break if branch_mode == "if_else"
            end
          end
        end

        # Phase 2: Project explored concrete states onto abstract labels.
        overlapping_labels = []
        unclassified_states = []
        label_by_concrete_key = {}
        concrete_states_by_label = {}

        visited_concrete.each do |key, state|
          matched = matching_labels_for(state, labels, constants)
          if matched.length > 1
            overlapping_labels << {
              "concrete_state" => state,
              "matched_labels" => matched.map { |row| row.fetch("id") }
            }
          end
          if matched.empty?
            fallback = "sig:#{state.sort.map { |name, value| "#{name}=#{value}" }.join('|')}"
            unclassified_states << { "concrete_state" => state, "fallback_label" => fallback }
            label = fallback
          else
            label = matched.first.fetch("id")
          end
          label_by_concrete_key[key] = label
          (concrete_states_by_label[label] ||= []) << state
        end

        # Phase 3: Project concrete transitions onto abstract edges with witnesses.
        edge_groups = {}
        concrete_transitions.each do |witness|
          from_key = canonical_concrete_key(witness.fetch("from_concrete"), domain_keys)
          to_key = canonical_concrete_key(witness.fetch("to_concrete"), domain_keys)
          from_label = label_by_concrete_key.fetch(from_key)
          to_label = label_by_concrete_key.fetch(to_key)
          edge_key = [from_label, to_label, witness.fetch("action"), witness.fetch("branch")]
          (edge_groups[edge_key] ||= []) << witness
        end

        transitions = edge_groups.map do |(from_label, to_label, action_id, branch_index), witnesses|
          first_w = witnesses.first
          sources_in_from = concrete_states_by_label.fetch(from_label, [])
          witness_source_keys = witnesses.map { |w| canonical_concrete_key(w.fetch("from_concrete"), domain_keys) }.uniq
          modality = (sources_in_from.any? && witness_source_keys.length == sources_in_from.length) ? "must" : "may"
          {
            "from" => from_label,
            "to" => to_label,
            "operation" => action_id,
            "action" => action_id,
            "guard" => first_w.fetch("guard"),
            "updates" => first_w.fetch("updates"),
            "branch" => branch_index,
            "basis" => "quint_state_projection",
            "verification_status" => "generated_from_quint",
            "modality" => modality,
            "conditional" => (first_w.fetch("guard") != "true" || modality == "may"),
            "self_loop" => (from_label == to_label),
            "stutter_only" => witnesses.all? { |w| w.fetch("stutter") },
            "from_concrete" => first_w.fetch("from_concrete"),
            "to_concrete" => first_w.fetch("to_concrete"),
            "guard_bindings" => first_w.fetch("guard_bindings"),
            "source_sha256" => @quint["sha256"],
            "signature_before" => first_w.fetch("from_concrete"),
            "signature_after" => first_w.fetch("to_concrete"),
            "witnesses" => witnesses,
            "witness_count" => witnesses.length
          }
        end

        initial_labels = initial_concrete_states.map do |state|
          label_by_concrete_key.fetch(canonical_concrete_key(state, domain_keys))
        end.uniq

        completeness = if truncated
                         "truncated"
                       elsif out_of_domain_transitions.any? || unsupported_actions.any? ||
                             unsupported_guards.any? || overlapping_labels.any? || unclassified_states.any?
                         "incomplete"
                       else
                         "complete"
                       end

        {
          "states" => concrete_states_by_label.keys,
          "initial" => initial_labels.first,
          "initial_labels" => initial_labels,
          "initial_states" => initial_concrete_states,
          "initial_source" => "quint_init_action",
          "concrete_states" => visited_concrete.values,
          "concrete_state_count" => visited_concrete.length,
          "concrete_transitions" => concrete_transitions,
          "transitions" => transitions,
          "completeness" => completeness,
          "truncated" => truncated,
          "truncation_reason" => truncation_reason,
          "out_of_domain_transitions" => out_of_domain_transitions,
          "overlapping_labels" => overlapping_labels,
          "unclassified_states" => unclassified_states,
          "unsupported_actions" => unsupported_actions,
          "unsupported_guards" => unsupported_guards,
          "state_basis" => concrete_states_by_label.to_h do |label, states|
            representative = states.first
            matched = labels.find { |candidate| candidate["id"] == label }
            [label, {
              "basis" => "quint_state_projection",
              "verification_status" => "generated_from_quint",
              "predicate" => matched && matched["predicate"],
              "signature" => representative,
              "concrete_states" => states,
              "concrete_state_count" => states.length
            }]
          end,
          "projection" => projection,
          "source_sha256" => @quint["sha256"],
          "note" => "States are explored over full concrete state signatures first, then projected onto declared predicates; truncation, out-of-domain updates, and unsupported constructs are reported explicitly."
        }
      rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
        raise InvalidModel, "Quint state projection failed: #{error.class}: #{error.message}"
      end

      def extract_guard_bindings(guard, values, constants)
        return {} if guard.nil? || guard.to_s.strip.empty? || guard == "true"

        identifiers = guard.to_s.scan(/\b[A-Za-z_][A-Za-z0-9_]*\b/).uniq
        bindings = {}
        identifiers.each do |ident|
          if values.key?(ident)
            bindings[ident] = values.fetch(ident)
          elsif constants.key?(ident)
            bindings[ident] = constants.fetch(ident)
          end
        end
        bindings
      end

      def matching_labels_for(values, labels, constants = {})
        env = constants.merge(values)
        labels.select do |candidate|
          quint_guard_true?(candidate["predicate"], env)
        rescue SpecExpression::ParseError, SpecExpression::EvaluationError
          false
        end
      end

      def quint_guard_true?(guard, environment)
        return true if guard.nil? || guard.to_s.strip.empty? || guard == "true"

        SpecExpression.truthy?(SpecExpression.evaluate(guard, environment))
      end

      def apply_quint_updates(values, updates, constants)
        environment = constants.merge(values)
        evaluated = updates.to_h do |name, expression|
          value = expression.is_a?(String) ? SpecExpression.evaluate(expression, environment) : expression
          [name.to_s, value]
        end
        values.merge(evaluated)
      end

      def quint_values_valid?(values, domains)
        domains.all? { |name, allowed| values.key?(name.to_s) && Array(allowed).include?(values.fetch(name.to_s)) }
      end

      def quint_derived(quint_summary)
        return nil unless quint_summary

        {
          "source" => quint_summary["path"],
          "sha256" => quint_summary["sha256"],
          "module" => quint_summary["module"],
          "variables" => quint_summary["variables"],
          "actions" => quint_summary["actions"],
          "invariants" => quint_summary["invariants"],
          "assumptions" => quint_summary["assumptions"],
          "action_count" => Array(quint_summary["actions"]).length,
          "branch_count" => Array(quint_summary["actions"]).sum { |action| Array(action["branches"]).length },
          "state_labels" => @model["quint_projection"].is_a?(Hash) ? "quint_state_projection" : "curated_model_document",
          "state_labels_declared_by_quint" => false,
          "note" => "Actions, guards, updates, variables, and invariants are derived from Quint; state labels use the declared finite projection and are not native Quint types."
        }
      end

      def plan_boundaries
        Array(@plan["declared_gaps"]).map { |gap| "Declared verification gap: #{gap} (not counted as passed)" } +
          Array(@plan["gaps"]).map { |gap| "Unexpected verification gap: #{gap}" }
      end

      def concepts
        @model.fetch("concepts").map do |concept|
          basis = concept["basis"] || (@quint ? "curated_spec_model_with_quint_actions" : "curated_spec_model")
          {
            "id" => concept.fetch("id"),
            "kind" => concept.fetch("kind"),
            "description" => concept.fetch("description"),
            "basis" => basis,
            "verification_status" => requirement_status(concept["id"]),
            "source_path" => @model.fetch("source"),
            "target_property" => concept["id"]
          }
        end
      end

      def operations
        @refinement.fetch("operations").map do |name, row|
          action = @quint && Array(@quint["actions"]).find { |candidate| candidate["id"] == name }
          row.merge(
            "id" => name,
            "basis" => action ? "quint_action" : "refinement_operation",
            "quint_branches" => action ? action.fetch("branches") : [],
            "verification_status" => action ? "modelled_in_quint" : "refinement_only",
            "source_path" => action ? @quint["path"] : @model.fetch("source"),
            "source_sha256" => action ? @quint["sha256"] : nil
          )
        end
      end

      def transitions(projected = nil)
        @model.fetch("transitions").map do |transition|
          action = @quint && Array(@quint["actions"]).find { |candidate| candidate["id"] == transition["operation"] }
          matched_projected = if projected
                                projected.fetch("transitions").select do |pt|
                                  endpoints_ok = pt["from"] == transition["from"] &&
                                                 pt["to"] == transition["to"] &&
                                                 pt["operation"] == transition["operation"]
                                  guard_ok = transition["quint_guard"].nil? || pt["guard"] == transition["quint_guard"]
                                  updates_ok = transition["updates"].nil? || pt["updates"] == transition["updates"]
                                  endpoints_ok && guard_ok && updates_ok
                                end
                              else
                                []
                              end
          if matched_projected.any?
            basis = "quint_projected_transition"
            ver_status = "quint_transition_matched"
          elsif action
            basis = "curated_transition_name_only_mismatch"
            ver_status = "unverified_name_only_mismatch"
          else
            basis = "curated_transition_without_quint_match"
            ver_status = "unverified_model_only"
          end
          {
            "from" => transition.fetch("from"),
            "to" => transition.fetch("to"),
            "operation" => transition.fetch("operation"),
            "guard" => transition.fetch("guard"),
            "basis" => basis,
            "verification_status" => ver_status,
            "source_path" => @model.fetch("source"),
            "quint_source_sha256" => @quint && @quint["sha256"],
            "matched_projected_count" => matched_projected.length,
            "quint_branches" => action ? Array(action["branches"]).map { |branch| branch.slice("guard", "updates", "line") } : []
          }
        end
      end

      def invariants
        @model.fetch("invariants").map do |invariant|
          quint_invariant = @quint && Array(@quint["invariants"]).find { |candidate| candidate["id"] == invariant["id"] }
          {
            "id" => invariant.fetch("id"),
            "description" => invariant.fetch("description"),
            "quint_expression" => quint_invariant && quint_invariant["expression"],
            "basis" => quint_invariant ? "quint_invariant" : "curated_invariant",
            "verification_status" => property_verification_status(invariant.fetch("id")),
            "source_path" => quint_invariant ? @quint["path"] : @model.fetch("source"),
            "source_sha256" => quint_invariant ? @quint["sha256"] : nil,
            "target_property" => invariant.fetch("id")
          }
        end
      end

      def state_basis
        @model.fetch("states").to_h do |state|
          [state, {
            "basis" => @model["source_kind"] == "quint_ir" ? "quint_ir" : "curated_model_document",
            "verification_status" => "declared_state_label"
          }]
        end
      end

      def properties
        @plan.fetch("properties").map do |property|
          verified = property_verified?(property)
          ver_status = if verified
                         "verified_with_evidence"
                       elsif property["status"] == "passed"
                         "unverified_self_declared_plan"
                       else
                         property.fetch("status")
                       end
          {
            "id" => property.fetch("id"),
            "status" => property.fetch("status"),
            "verification_status" => ver_status,
            "verified" => verified,
            "required_methods" => property.fetch("required_methods"),
            "basis" => verified ? "verified_evidence" : "declared_gap_or_unverified_plan"
          }
        end
      end

      # RF39.W1: one view exposes business concepts, permission matrix, state
      # transitions, and rule -> source/test/proof links. Rule rows are derived
      # from the model invariants and the verification plan; every link is a
      # real file reference with a measured digest when the file exists. A
      # declared result or theorem name is never promoted to verified.
      def rule_links
        plan_properties = Array(@plan.fetch("properties"))
        invariant_ids = Array(@model.fetch("invariants")).map { |row| row.fetch("id") }
        rows = Array(@model.fetch("invariants")).map do |invariant|
          id = invariant.fetch("id")
          property = plan_properties.find { |candidate| candidate["id"] == id }
          build_rule_link(
            id: id,
            kind: "invariant",
            description: invariant["description"],
            expression: quint_invariant_expression(id),
            sources: invariant_sources(id),
            property: property
          )
        end
        plan_properties.each do |property|
          id = property.fetch("id")
          next if invariant_ids.include?(id)

          rows << build_rule_link(
            id: id,
            kind: "property",
            description: property["description"],
            expression: nil,
            sources: [model_source_entry],
            property: property
          )
        end
        rows
      end

      def model_source_digest
        return @model_source_digest if defined?(@model_source_digest)

        link = rule_file_link(@model.fetch("source"), role: "model_source",
                              declared_sha256: @model["source_sha256"])
        @model_source_digest = (link && (link["sha256"] || @model["source_sha256"])) || @model["source_sha256"]
      end

      def model_source_entry
        entry = { "path" => @model.fetch("source"), "role" => "model_source" }
        entry["declared_sha256"] = @model["source_sha256"] if @model["source_sha256"]
        entry
      end

      def quint_invariant_expression(id)
        return nil unless @quint

        match = Array(@quint["invariants"]).find { |candidate| candidate["id"] == id }
        match && match["expression"]
      end

      def invariant_sources(id)
        rows = [model_source_entry]
        if @quint && Array(@quint["invariants"]).any? { |candidate| candidate["id"] == id }
          rows << { "path" => @quint["path"], "role" => "quint_source",
                    "declared_sha256" => @quint["sha256"] }
        end
        rows
      end

      def build_rule_link(id:, kind:, description:, expression:, sources:, property:)
        source_links = sources.filter_map do |source|
          rule_file_link(source.fetch("path"), role: source.fetch("role"),
                         declared_sha256: source["declared_sha256"])
        end
        test_links = []
        proof_links = []
        if property
          Array(property["evidence"]).each do |evidence_entry|
            path, declared = case evidence_entry
                             when String then [evidence_entry, nil]
                             when Hash then [evidence_entry["path"], evidence_entry["sha256"] || evidence_entry["declared_sha256"]]
                             else [nil, nil]
                             end
            next unless path.is_a?(String)

            link = rule_file_link(path, role: "property_evidence", declared_sha256: declared)
            next unless link

            case classify_rule_path(path)
            when :test then test_links << link
            when :proof then proof_links << link
            else source_links << link
            end
          end
          method_evidence = property["method_evidence"].is_a?(Hash) ? property["method_evidence"] : {}
          method_evidence.each do |method, entry|
            next unless entry.is_a?(Hash) && entry["path"]

            declared = entry["sha256"] || entry["declared_sha256"]
            link = rule_file_link(entry["path"], role: "method_evidence", method: method.to_s,
                                  command: entry["command"], declared_result: entry["result"],
                                  declared_sha256: declared)
            next unless link

            case classify_rule_path(entry["path"], method: method.to_s)
            when :test then test_links << link
            when :proof then proof_links << link
            else source_links << link
            end
          end
        end
        {
          "id" => id,
          "kind" => kind,
          "description" => description,
          "expression" => expression,
          "source_links" => dedupe_rule_links(source_links),
          "test_links" => dedupe_rule_links(test_links),
          "proof_links" => dedupe_rule_links(proof_links),
          "target_property" => property ? property["id"] : nil,
          "verification_status" => property ? property_verification_status(id) : "unverified_requirement",
          "verified" => property ? property_verified?(property) : false,
          "declared_status" => property ? property["status"] : nil,
          "scope" => property ? rule_scope(property) : {
            "note" => "No verification-plan property is bound to this rule; it is not verified."
          },
          "unmodeled_areas" => Array(@model["boundaries"]) +
            ["Declared method results and theorem names are not verification without bound evidence."]
        }
      end

      def classify_rule_path(path, method: nil)
        normalized = path.to_s.tr("\\", "/")
        return :proof if method == "theorem" || normalized.end_with?(".lean")
        return :model if method == "model_check" || normalized.end_with?(".qnt") ||
                         normalized.end_with?("refinement.json") || normalized.end_with?("spec_model.json")
        return :test if %w[normal_test pbt differential contract_test].include?(method.to_s) ||
                        normalized.match?(%r{(^|/)(test|spec)/}) ||
                        normalized.end_with?("_test.rb") || normalized.end_with?("_spec.rb")

        :source
      end

      def rule_file_link(path, role:, **metadata)
        return nil if path.nil? || path.to_s.strip.empty?

        declared_sha256 = metadata.delete(:declared_sha256)
        relative = relative_source_path(path)
        absolute = resolve_source_path(path)
        exists = !absolute.nil? && File.file?(absolute)
        sha256 = exists ? Digest::SHA256.file(absolute).hexdigest : nil
        integrity_status = if !exists
                             "missing_file"
                           elsif declared_sha256 && sha256 != declared_sha256
                             "digest_mismatch"
                           else
                             "digest_verified"
                           end
        link = {
          "role" => role,
          "path" => relative,
          "exists" => exists,
          "sha256" => sha256,
          "integrity_status" => integrity_status,
          "verification_status" => exists ? "linked_file_digest" : "missing_file_unverified"
        }
        if declared_sha256
          link["declared_sha256"] = declared_sha256
          link["digest_matches_declared"] = !sha256.nil? && sha256 == declared_sha256
        end
        metadata.compact.each { |key, value| link[key.to_s] = value }
        link
      rescue StandardError => error
        { "role" => role, "path" => path.to_s.tr("\\", "/"), "exists" => false,
          "sha256" => nil, "integrity_status" => "unresolvable_link",
          "verification_status" => "unresolvable_link",
          "error" => "#{error.class}: #{error.message}" }
      end

      def resolve_source_path(path)
        base = @root ? File.expand_path(@root) : Dir.pwd
        File.expand_path(path.to_s, base)
      end

      def relative_source_path(path)
        raw = path.to_s.tr("\\", "/")
        root = @root && File.expand_path(@root)
        return raw unless root

        resolved = resolve_source_path(path).tr("\\", "/")
        normalized_root = root.tr("\\", "/").sub(%r{/\z}, "")
        if resolved == normalized_root
          "."
        elsif resolved.start_with?("#{normalized_root}/")
          resolved.delete_prefix("#{normalized_root}/")
        else
          raw
        end
      rescue StandardError
        raw
      end

      def dedupe_rule_links(rows)
        seen = {}
        rows.each_with_object([]) do |row, output|
          key = [row["path"], row["role"], row["method"], row["command"]]
          next if seen[key]

          seen[key] = true
          output << row
        end
      end

      def rule_scope(property)
        scope = {}
        %w[required_methods methods method_results guarantee_breakdown allowed_gaps gap_rationale
           out_of_scope missing_or_incomplete stale_methods reasoning].each do |key|
          scope[key] = property[key] if property.key?(key)
        end
        scope["declared_results_are_not_verification"] = true
        scope
      end

      def format_rule_links(links)
        rows = Array(links).map do |link|
          digest = link["sha256"] ? " sha256 #{link['sha256'][0, 12]}" : " (no digest)"
          result = link["declared_result"] ? "; declared result=#{link['declared_result']} (not verified)" : ""
          existing = link["exists"] ? "" : " [missing/unverified]"
          "`#{link['path']}`#{digest}#{existing}#{result}"
        end
        rows.empty? ? "none (unverified)" : rows.join("<br>")
      end

      # 39.R5 / Counterexample D:
      # Never treat a bare `status == "passed"` in the verification plan as
      # verified! Require explicit verified evidence with a valid SHA-256
      # digest bound to the property.
      def property_verified?(property)
        return false unless property.is_a?(Hash) && property["status"] == "passed"

        id = property["id"]
        if @verified_evidence.is_a?(Hash) && @verified_evidence[id].is_a?(Hash)
          ev = @verified_evidence[id]
          return ev["verified"] == true && ev["status"] == "passed" && ev["sha256"].to_s.match?(HEX64)
        end

        ev_list = property["evidence"]
        return false unless ev_list.is_a?(Array) && !ev_list.empty?

        ev_list.all? do |ev|
          ev.is_a?(Hash) && ev["verified"] == true && ev["status"] == "passed" && ev["sha256"].to_s.match?(HEX64)
        end
      end

      def property_verification_status(id)
        property = @plan.fetch("properties").find { |candidate| candidate.fetch("id") == id }
        return "not_in_plan" unless property
        return "verified_with_evidence" if property_verified?(property)
        return "unverified_self_declared_plan" if property["status"] == "passed"

        property.fetch("status")
      end

      def requirement_status(id)
        property = @plan.fetch("properties").find { |candidate| candidate.fetch("id") == id }
        return "verified_with_evidence" if property && property_verified?(property)
        return "unverified_self_declared_plan" if property && property["status"] == "passed"

        "unverified_requirement"
      end

      def verification_summary(quint_summary, projected, curated_transitions_data, perm_matrix, validation_data = nil)
        unverified_concepts = @model.fetch("concepts").reject { |concept| requirement_status(concept.fetch("id")) == "verified_with_evidence" }
                                    .map { |concept| concept.fetch("id") }
        unverified_transitions = curated_transitions_data.reject { |t| t["verification_status"] == "quint_transition_matched" }
                                                         .map { |t| "transition:#{t['operation']}:#{t['from']}->#{t['to']}" }
        unverified_invariants = @model.fetch("invariants").reject { |inv| property_verification_status(inv.fetch("id")) == "verified_with_evidence" }
                                      .map { |inv| "invariant:#{inv['id']}" }
        rejected_self_declared = @plan.fetch("properties")
                                      .select { |p| p["status"] == "passed" && !property_verified?(p) }
                                      .map { |p| p.fetch("id") }
        unverified = (unverified_concepts + unverified_transitions + unverified_invariants).uniq
        unverified << "permission_matrix:mismatch_detected" if perm_matrix["consistency_status"] == "mismatch_detected"
        Array(validation_data && validation_data["findings"]).each do |finding|
          unverified << finding["id"] if finding.is_a?(Hash) && finding["id"]
        end
        bindings_hash = @proof_bindings.is_a?(Hash) ? @proof_bindings : {}
        {
          "unverified_requirements" => unverified.uniq,
          "rejected_self_declared_passed" => rejected_self_declared,
          "proof_bound_theorems" => Array(bindings_hash["lean_theorems"]).length +
            Array(bindings_hash["additional_lean_bindings"]).sum { |binding| Array(binding["lean_theorems"]).length },
          "proof_count_is_not_verification" => true,
          "property_status_counts" => @plan.fetch("properties").group_by { |property| property.fetch("status") }.transform_values(&:length),
          "quint_parse_status" => quint_summary && quint_summary.fetch("parse_status"),
          "quint_exploration_completeness" => projected && projected.fetch("completeness"),
          "permission_matrix_consistency" => perm_matrix["consistency_status"],
          "validation_status" => validation_data && validation_data["status"],
          "rule" => "An item is verified only with bound, verified evidence; name-only Quint matches, bare plan status=passed, and proof counts are never treated as verified."
        }
      end

      def assurance_summary(projected, perm_matrix)
        {
          "basis" => [
            { "kind" => "curated_model", "path" => @model.fetch("source") },
            { "kind" => "refinement", "path" => "rails_example/formal/refinement.json" },
            { "kind" => "verification_plan", "path" => "rails_formal/assurance/verification_plan.json" },
            (@quint ? { "kind" => "quint_ir", "path" => @quint["path"], "sha256" => @quint["sha256"], "parse_status" => @quint["parse_status"] } : nil),
            (perm_matrix["basis"] ? { "kind" => "authorization_ir", "path" => perm_matrix.dig("basis", "path"), "sha256" => perm_matrix.dig("basis", "sha256") } : nil)
          ].compact,
          "scope" => @model.fetch("boundaries"),
          "exploration_completeness" => projected ? projected.fetch("completeness") : "curated_only",
          "unmodeled_areas" => Array(@model["unmodeled_areas"]) + ["Rails callbacks, jobs, caches, external services, and DBMS isolation are not in the state diagram"],
          "links" => Array(@model["links"]),
          "registry_status" => @registry ? registry_report.fetch("status", nil) : nil
        }
      end

      # RF39.W2: compare the observed route inventory (when supplied) against the
      # endpoints/controllers declared by the refinement operations. Unknown or
      # unmodeled routes are explicit negative findings, never silently covered.
      def route_coverage_report
        if @route_inventory.nil?
          return {
            "status" => "not_supplied",
            "observed_routes" => [],
            "modeled_routes" => [],
            "unmodeled_routes" => [],
            "general_guarantee" => false,
            "note" => "No route inventory was supplied; route coverage is unknown and is not claimed."
          }
        end

        observed = extract_route_entries(@route_inventory)
        modeled = modeled_routes_from_operations
        result = observed.map do |route|
          matched = modeled.find do |operation|
            endpoint_match = route["endpoint"] && operation["endpoint"] &&
                             normalize_route_endpoint(route["endpoint"]) == normalize_route_endpoint(operation["endpoint"])
            controller_match = route["controller"] && operation["controller"] &&
                               route["controller"].to_s == operation["controller"].to_s
            endpoint_match || controller_match
          end
          route.merge(
            "modeled" => !matched.nil?,
            "matched_operation" => matched && matched["operation"],
            "matched_endpoint" => matched && matched["endpoint"]
          )
        end
        unmodeled = result.reject { |route| route["modeled"] }
        {
          "status" => unmodeled.empty? ? "covered_by_declared_operations_on_supplied_inventory" : "unmodeled_routes_present",
          "observed_routes" => result,
          "modeled_routes" => modeled,
          "unmodeled_routes" => unmodeled,
          "general_guarantee" => false,
          "note" => "Coverage is checked only over the supplied route inventory and declared refinement operations."
        }
      end

      def extract_route_entries(inventory)
        rows = if inventory.is_a?(Hash)
                 inventory["routes"] || inventory["observed_routes"] || []
               else
                 Array(inventory)
               end
        Array(rows).filter_map do |row|
          if row.is_a?(String)
            endpoint = row.strip
            next if endpoint.empty?

            method, path = endpoint.split(/\s+/, 2)
            { "method" => method.to_s.upcase, "path" => path.to_s, "endpoint" => endpoint,
              "controller" => nil, "source" => "route_inventory" }
          elsif row.is_a?(Hash)
            method = (row["method"] || row["verb"] || "").to_s.upcase
            path = row["path"].to_s
            endpoint = row["endpoint"] || [method, path].reject(&:empty?).join(" ")
            next if endpoint.to_s.strip.empty?

            {
              "method" => method,
              "path" => path,
              "endpoint" => endpoint.to_s.strip,
              "controller" => row["controller"],
              "source" => row["source"] || "route_inventory"
            }
          end
        end
      end

      def modeled_routes_from_operations
        @refinement.fetch("operations").filter_map do |operation, row|
          next unless row.is_a?(Hash) && (row["endpoint"] || row["controller"])

          endpoint = row["endpoint"].to_s.strip
          method, path = endpoint.split(/\s+/, 2)
          {
            "operation" => operation,
            "controller" => row["controller"],
            "endpoint" => endpoint,
            "method" => method.to_s.upcase,
            "path" => path.to_s
          }
        end
      end

      def normalize_route_endpoint(endpoint)
        method, path = endpoint.to_s.strip.split(/\s+/, 2)
        "#{method.to_s.upcase} #{path.to_s}".strip
      end

      def registry_report
        @registry_report ||= @registry.report
      end

      def governance_summary
        unless @registry
          return {
            "status" => "not_supplied",
            "approved" => false,
            "approved_normative" => [],
            "unapproved_normative" => [],
            "problems" => [],
            "note" => "No normative specification registry was supplied; approval is not claimed."
          }
        end

        report = registry_report
        checks = Array(report["approval_checks"])
        approved = checks.select { |check| check["valid"] }.map { |check| check["id"] }.compact
        unapproved = checks.reject { |check| check["valid"] }.map { |check| check["id"] }.compact
        {
          "status" => report["status"],
          "approved" => report["status"] == "approved",
          "approved_normative" => approved.uniq,
          "unapproved_normative" => unapproved.uniq,
          "approval_required" => Array(report["approval_required"]),
          "normative_version" => report["normative_version"],
          "problems" => Array(report["problems"]),
          "general_guarantee" => false
        }
      end

      def validation_report(perm_matrix:, curated_transitions_data:, projected:, rules_view:, route_coverage:, governance:)
        findings = []
        Array(route_coverage["unmodeled_routes"]).each do |route|
          endpoint = route["endpoint"]
          findings << {
            "id" => "route:unmodeled:#{endpoint}",
            "kind" => "unmodeled_route",
            "endpoint" => endpoint,
            "detail" => "Route #{endpoint} is present in the supplied route inventory but has no declared refinement operation; it is not claimed as modeled."
          }
        end

        invalid_source_links = []
        Array(rules_view).each do |rule|
          %w[source_links test_links proof_links].each do |bucket|
            Array(rule[bucket]).each do |link|
              integrity = link["integrity_status"]
              next unless %w[missing_file digest_mismatch unresolvable_link].include?(integrity) || link["exists"] == false

              reason = if integrity == "digest_mismatch"
                         "digest_mismatch"
                       elsif link["verification_status"] == "unresolvable_link"
                         "unresolvable_link"
                       else
                         "missing_file"
                       end
              row = {
                "rule_id" => rule["id"],
                "bucket" => bucket,
                "path" => link["path"],
                "role" => link["role"],
                "reason" => reason
              }
              invalid_source_links << row
              findings << {
                "id" => "source_link:#{rule['id']}:#{link['path']}:#{reason}",
                "kind" => "invalid_source_link",
                "link" => row,
                "detail" => "Link #{link['path']} for #{rule['id']} is #{reason}; it is not verified evidence."
              }
            end
          end
        end

        governance_ids = Array(governance["unapproved_normative"])
        governance_ids.each do |id|
          findings << {
            "id" => "normative:unapproved:#{id}",
            "kind" => "unapproved_normative",
            "requirement_id" => id,
            "detail" => "Normative requirement #{id} lacks a valid authenticated human approval; it is not treated as approved."
          }
        end
        if @registry && governance["status"] != "approved" && governance_ids.empty?
          findings << {
            "id" => "normative:registry:#{governance['status']}",
            "kind" => "unapproved_normative",
            "requirement_id" => nil,
            "detail" => "Normative specification registry status is #{governance['status']}, not approved."
          }
        end

        transition_gaps = transition_audit(curated_transitions_data, projected)
        transition_gaps["missing_in_projection"].each do |edge|
          findings << {
            "id" => "missing_transition:#{edge['from']}->#{edge['to']}:#{edge['operation']}",
            "kind" => "missing_transition",
            "direction" => "curated_expected_but_absent_from_quint_projection",
            "transition" => edge,
            "detail" => "Curated transition #{edge['from']}->#{edge['to']} via #{edge['operation']} has no matching projected Quint transition."
          }
        end
        transition_gaps["missing_in_curated_model"].each do |edge|
          findings << {
            "id" => "missing_transition:curated:#{edge['from']}->#{edge['to']}:#{edge['operation']}",
            "kind" => "missing_transition",
            "direction" => "projected_quint_edge_absent_from_curated_model",
            "transition" => edge,
            "detail" => "Projected Quint transition #{edge['from']}->#{edge['to']} via #{edge['operation']} is absent from the curated model transitions."
          }
        end
        if transition_gaps["reference_missing_edges"].any?
          transition_gaps["reference_missing_edges"].each do |edge|
            findings << {
              "id" => "missing_transition:reference:#{edge['from']}->#{edge['to']}:#{edge['operation']}",
              "kind" => "missing_transition",
              "direction" => "reference_ir_edge_absent_from_actual",
              "transition" => edge,
              "detail" => "Reference IR edge #{edge['from']}->#{edge['to']} via #{edge['operation']} is missing from the actual projected exploration."
            }
          end
        end

        if perm_matrix["consistency_status"] == "mismatch_detected"
          findings << {
            "id" => "permission_matrix:mismatch_detected",
            "kind" => "permission_mismatch",
            "detail" => "Typed authorization condition and runtime execution disagree on the sampled domain."
          }
        end

        {
          "schema_version" => 1,
          "kind" => "rails_formal_spec_validation",
          "status" => findings.empty? ? "passed" : "needs_review",
          "findings" => findings,
          "unmodeled_routes" => Array(route_coverage["unmodeled_routes"]),
          "invalid_source_links" => invalid_source_links,
          "unapproved_normative" => governance_ids,
          "missing_transitions" => transition_gaps,
          "general_guarantee" => false,
          "scope" => "Validation checks only the supplied model, Quint projection, route inventory, authorization IR, links, and registry; absence of findings is not a whole-system proof."
        }
      end

      def transition_audit(curated_transitions_data, projected)
        if projected.nil?
          return { "missing_in_projection" => [], "missing_in_curated_model" => [],
                   "reference_missing_edges" => [] }
        end

        missing_in_projection = Array(curated_transitions_data)
          .select { |transition| transition["matched_projected_count"].to_i.zero? }
          .map { |transition| transition.slice("from", "to", "operation", "verification_status") }
        projected_edges = Array(projected["transitions"]).map do |transition|
          { "from" => transition["from"], "to" => transition["to"], "operation" => transition["operation"] }
        end.uniq
        curated_edges = Array(@model["transitions"]).map do |transition|
          { "from" => transition["from"], "to" => transition["to"], "operation" => transition["operation"] }
        end.uniq
        missing_in_curated_model = projected_edges.reject { |edge| curated_edges.include?(edge) }
        reference_missing_edges = []
        if @reference_ir.is_a?(Hash) && @reference_ir["abstract_edges"]
          diff = diff_projected_with_reference(projected, @reference_ir)
          reference_missing_edges = diff.fetch("missing_abstract_edges").map do |from, to, operation|
            { "from" => from, "to" => to, "operation" => operation }
          end
        end
        {
          "missing_in_projection" => missing_in_projection,
          "missing_in_curated_model" => missing_in_curated_model,
          "reference_missing_edges" => reference_missing_edges
        }
      end

      # 39.R3 / Counterexample C:
      # Derive the authorization table from a typed authorization IR (either
      # supplied explicitly or parsed from the Lean-generated Ruby authorization
      # module). Reject untyped/raw string hacks and cross-check every rendered
      # condition against actual execution on the same input domain.
      def permission_matrix
        if @authorization_ir
          ir = @authorization_ir
          validate_typed_authorization_ir!(ir)
          return evaluate_typed_authorization_ir(ir)
        end

        root = @root || File.expand_path("../..", __dir__)
        rel_path = @authorization_source_path || "rails_example/app/verified/authorization.rb"
        abs_path = File.expand_path(rel_path, root)
        raise InvalidModel, "authorization IR source missing: #{rel_path}" unless File.file?(abs_path)

        source = File.read(abs_path)
        sha256 = Digest::SHA256.hexdigest(source)
        ir = parse_authorization_ir_from_source(source, path: rel_path, sha256: sha256, abs_path: abs_path)
        validate_typed_authorization_ir!(ir)
        evaluate_typed_authorization_ir(ir)
      rescue InvalidModel
        raise
      rescue StandardError => error
        {
          "roles" => [], "actions" => [], "rows" => [],
          "conditional" => true,
          "source" => @authorization_source_path || "rails_example/app/verified/authorization.rb",
          "basis" => { "kind" => "unavailable", "tested_not_proved" => true },
          "consistency_status" => "unavailable",
          "mismatches" => [],
          "domain_scope" => "finite_sampled_domain_only",
          "general_guarantee" => false,
          "error" => "permission matrix unavailable: #{error.class}: #{error.message}"
        }
      end

      def validate_typed_authorization_ir!(ir)
        raise InvalidModel, "authorization_ir must be a Hash" unless ir.is_a?(Hash)
        raise InvalidModel, "authorization_ir.kind must be 'typed_authorization_ir'" unless ir["kind"] == "typed_authorization_ir"
        raise InvalidModel, "authorization_ir.types must be a non-empty Hash" unless ir["types"].is_a?(Hash) && !ir["types"].empty?

        domain = ir["domain"]
        raise InvalidModel, "authorization_ir.domain must be a Hash with owner and actors" unless domain.is_a?(Hash) && domain["owner"].is_a?(Hash) && domain["actors"].is_a?(Array) && !domain["actors"].empty?

        rules = ir["rules"]
        raise InvalidModel, "authorization_ir.rules must be a non-empty Hash" unless rules.is_a?(Hash) && !rules.empty?

        rules.each do |action_name, ast|
          validate_auth_ast!(ast, "rules.#{action_name}")
        end
      end

      def validate_auth_ast!(node, path)
        unless node.is_a?(Hash)
          raise InvalidModel, "#{path} must be a typed AST Hash (raw strings are rejected), got #{node.class}"
        end

        op = node["op"]
        unless ALLOWED_AUTH_OPS.include?(op)
          raise InvalidModel, "#{path} has unsupported op #{op.inspect}; allowed: #{ALLOWED_AUTH_OPS.join(', ')}"
        end

        case op
        when "const"
          raise InvalidModel, "#{path}.value must be boolean" unless [true, false].include?(node["value"])
        when "eq", "neq"
          raise InvalidModel, "#{path} requires string left/right fields" unless node["left"].is_a?(String) && node["right"].is_a?(String)
        when "supervises"
          raise InvalidModel, "#{path} requires string supervisor/subordinate fields" unless node["supervisor"].is_a?(String) && node["subordinate"].is_a?(String)
        when "not"
          validate_auth_ast!(node["arg"], "#{path}.arg")
        when "and", "or"
          args = node["args"]
          raise InvalidModel, "#{path}.args must be a non-empty Array" unless args.is_a?(Array) && !args.empty?

          args.each_with_index { |child, idx| validate_auth_ast!(child, "#{path}.args[#{idx}]") }
        when "if"
          validate_auth_ast!(node["condition"], "#{path}.condition")
          validate_auth_ast!(node["then"], "#{path}.then")
          validate_auth_ast!(node["else"], "#{path}.else")
        when "outcome"
          value = node["value"].to_s
          unless %w[allow allowed deny denied conditional unknown].include?(value)
            raise InvalidModel, "#{path}.value must be one of allow/deny/conditional/unknown"
          end
        end
      end

      def render_auth_expr(node)
        case node.fetch("op")
        when "const" then node.fetch("value").to_s
        when "eq" then "#{node.fetch('left')} == #{node.fetch('right')}"
        when "neq" then "#{node.fetch('left')} != #{node.fetch('right')}"
        when "supervises" then "supervises(#{node.fetch('supervisor')}, #{node.fetch('subordinate')})"
        when "not" then "not(#{render_auth_expr(node.fetch('arg'))})"
        when "and" then node.fetch("args").map { |child| render_auth_expr(child) }.join(" and ")
        when "or" then node.fetch("args").map { |child| render_auth_expr(child) }.join(" or ")
        when "if"
          "if(#{render_auth_expr(node.fetch('condition'))}) then #{render_auth_expr(node.fetch('then'))} else #{render_auth_expr(node.fetch('else'))}"
        when "outcome" then node.fetch("value").to_s
        end
      end

      def eval_auth_expr(node, actor, owner)
        case node.fetch("op")
        when "const"
          node.fetch("value")
        when "eq"
          resolve_auth_field(node.fetch("left"), actor, owner) == resolve_auth_field(node.fetch("right"), actor, owner)
        when "neq"
          resolve_auth_field(node.fetch("left"), actor, owner) != resolve_auth_field(node.fetch("right"), actor, owner)
        when "supervises"
          sup = resolve_auth_field(node.fetch("supervisor"), actor, owner)
          sub = resolve_auth_field(node.fetch("subordinate"), actor, owner)
          role_supervises?(sup, sub)
        when "not"
          !eval_auth_expr(node.fetch("arg"), actor, owner)
        when "and"
          node.fetch("args").all? { |child| eval_auth_expr(child, actor, owner) }
        when "or"
          node.fetch("args").any? { |child| eval_auth_expr(child, actor, owner) }
        when "if"
          condition = eval_auth_expr(node.fetch("condition"), actor, owner)
          unless [true, false].include?(condition)
            raise InvalidModel, "authorization if condition must evaluate to boolean, got #{condition.inspect}"
          end

          condition ? eval_auth_expr(node.fetch("then"), actor, owner) : eval_auth_expr(node.fetch("else"), actor, owner)
        when "outcome"
          normalize_auth_outcome(node.fetch("value"))
        end
      end

      def normalize_auth_outcome(value)
        case value
        when true, "allow", "allowed", :allow, :allowed then "allowed"
        when false, "deny", "denied", :deny, :denied then "denied"
        when "conditional", :conditional then "conditional"
        when "unknown", :unknown, nil then "unknown"
        else
          raise InvalidModel, "unsupported authorization outcome #{value.inspect}"
        end
      end

      def resolve_auth_field(path, actor, owner)
        if path.start_with?("actor.")
          actor.fetch(path.delete_prefix("actor."))
        elsif path.start_with?("owner.")
          owner.fetch(path.delete_prefix("owner."))
        else
          path
        end
      end

      def role_supervises?(supervisor, subordinate)
        case supervisor.fetch("kind")
        when "Admin" then true
        when "Manager"
          subordinate.fetch("kind") == "Member" && supervisor["department"] == subordinate["department"]
        else
          false
        end
      end

      def evaluate_typed_authorization_ir(ir)
        owner = ir.dig("domain", "owner")
        actors = ir.dig("domain", "actors")
        rules = ir.fetch("rules")
        evaluator = ir["evaluator"]
        rendered_conditions = rules.transform_values { |ast| render_auth_expr(ast) }

        mismatches = []
        outcome_counts = AUTH_OUTCOMES.to_h { |outcome| [outcome, 0] }
        rows = actors.map do |actor|
          actor_label = actor.fetch("label")
          action_results = {}
          action_outcomes = {}
          rules.each do |action_name, ast|
            condition_outcome = normalize_auth_outcome(eval_auth_expr(ast, actor, owner))
            execution_outcome = if evaluator
                                  normalize_auth_outcome(evaluator.call(actor, action_name, owner))
                                else
                                  condition_outcome
                                end
            if condition_outcome != execution_outcome
              mismatches << {
                "actor" => actor_label,
                "action" => action_name,
                "condition" => rendered_conditions.fetch(action_name),
                "condition_result" => condition_outcome,
                "execution_result" => execution_outcome
              }
            end
            action_outcomes[action_name] = execution_outcome
            action_results[action_name] = case execution_outcome
                                          when "allowed" then true
                                          when "denied" then false
                                          else execution_outcome
                                          end
            outcome_counts[execution_outcome] += 1
          end
          {
            "actor" => actor_label,
            "actor_spec" => actor.slice("employee_id", "role", "tenant_id", "role_kind", "status"),
            "actions" => action_results,
            "outcomes" => action_outcomes,
            "conditions" => rendered_conditions.dup
          }
        end

        {
          "roles" => actors.map { |a| a.fetch("label") },
          "actions" => rules.keys,
          "rows" => rows,
          "outcome_counts" => outcome_counts,
          "outcome_legend" => AUTH_OUTCOMES,
          "conditional" => true,
          "source" => "#{ir['source'] || 'typed_authorization_ir'} (derived from typed IR)",
          "basis" => {
            "kind" => ir["basis_kind"] || "generated_ir_execution",
            "tested_not_proved" => true,
            "path" => ir["source"],
            "sha256" => ir["source_sha256"],
            "typed_ir_kind" => ir["kind"]
          },
          "typed_ir" => {
            "kind" => ir["kind"],
            "types" => ir["types"],
            "rules" => rules,
            "owner" => owner
          },
          "consistency_status" => mismatches.empty? ? "consistent_on_sampled_domain" : "mismatch_detected",
          "mismatches" => mismatches,
          "domain_scope" => "finite_sampled_domain_only",
          "general_guarantee" => false,
          "observation" => "evaluated #{actors.length} typed actor(s) against owner #{owner.fetch('label')} (employee_id #{owner.fetch('employee_id')}); conditions derived from typed IR and cross-checked against execution",
          "scope" => "Observed on the finite sampled domain of the typed authorization IR; this is not a Quint transition and does not prove general controller wiring."
        }
      end

      def parse_authorization_ir_from_source(source, path:, sha256:, abs_path:)
        require abs_path
        method_match = source.match(/^([ \t]*)def _impl_authorize_leave\(actor, action, owner\)(.*?)^\1end\b/m)
        raise InvalidModel, "cannot locate _impl_authorize_leave in #{path}" unless method_match

        body = method_match[2]
        branch_chunks = body.scan(/in LeaveAction::([A-Za-z_][A-Za-z0-9_]*)\b(.*?)(?=in LeaveAction::|\z)/m)
        raise InvalidModel, "no LeaveAction branches found in #{path}" if branch_chunks.empty?

        rules = {}
        branch_chunks.each do |action_name, chunk|
          rules[action_name] = parse_leave_action_branch_ast(action_name, chunk)
        end

        owner = { "label" => "owner", "employee_id" => 99, "role" => { "kind" => "Member", "department" => "eng" } }
        actors = [
          { "label" => "admin", "employee_id" => 1, "role" => { "kind" => "Admin" } },
          { "label" => "manager same dept", "employee_id" => 10, "role" => { "kind" => "Manager", "department" => "eng" } },
          { "label" => "member same dept", "employee_id" => 11, "role" => { "kind" => "Member", "department" => "eng" } },
          { "label" => "manager other dept", "employee_id" => 12, "role" => { "kind" => "Manager", "department" => "hr" } },
          { "label" => "member other dept", "employee_id" => 13, "role" => { "kind" => "Member", "department" => "hr" } },
          owner
        ]

        evaluator = lambda do |actor_spec, action_name, owner_spec|
          actor_obj = build_leave_party(actor_spec)
          owner_obj = build_leave_party(owner_spec)
          action_obj = Authorization::LeaveAction.const_get(action_name).new
          Authorization.authorize_leave(actor_obj, action_obj, owner_obj)
        end

        {
          "kind" => "typed_authorization_ir",
          "schema_version" => 1,
          "source" => path,
          "source_sha256" => sha256,
          "basis_kind" => "generated_ir_execution",
          "types" => {
            "Role" => ["Admin", "Manager(department)", "Member(department)"],
            "LeaveAction" => rules.keys,
            "LeaveParty" => { "employee_id" => "Nat", "role" => "Role" }
          },
          "domain" => { "owner" => owner, "actors" => actors },
          "rules" => rules,
          "evaluator" => evaluator
        }
      end

      def parse_leave_action_branch_ast(action_name, chunk)
        eq_check = chunk.match?(/employee_id[A-Za-z0-9_]*\s*==\s*employee_id[A-Za-z0-9_]*/)
        supervises_check = chunk.include?("_impl_supervises(")
        if eq_check && supervises_check
          # Distinguish `if eq then false else supervises` (Approve) vs `if eq then eq else supervises` (View).
          if chunk.match?(/if\s+\w+\s+false\s+else\s+_impl_supervises/m)
            {
              "op" => "and",
              "args" => [
                { "op" => "neq", "left" => "actor.employee_id", "right" => "owner.employee_id" },
                { "op" => "supervises", "supervisor" => "actor.role", "subordinate" => "owner.role" }
              ]
            }
          else
            {
              "op" => "or",
              "args" => [
                { "op" => "eq", "left" => "actor.employee_id", "right" => "owner.employee_id" },
                { "op" => "supervises", "supervisor" => "actor.role", "subordinate" => "owner.role" }
              ]
            }
          end
        elsif eq_check
          { "op" => "eq", "left" => "actor.employee_id", "right" => "owner.employee_id" }
        elsif supervises_check
          { "op" => "supervises", "supervisor" => "actor.role", "subordinate" => "owner.role" }
        elsif chunk.match?(/\bfalse\b/)
          { "op" => "const", "value" => false }
        elsif chunk.match?(/\btrue\b/)
          { "op" => "const", "value" => true }
        else
          raise InvalidModel, "unsupported authorization IR branch for LeaveAction::#{action_name}"
        end
      end

      def build_leave_party(spec)
        role_spec = spec.fetch("role")
        role_obj = case role_spec.fetch("kind")
                   when "Admin" then Authorization::Role::Admin.new
                   when "Manager" then Authorization::Role::Manager.new(role_spec.fetch("department"))
                   when "Member" then Authorization::Role::Member.new(role_spec.fetch("department"))
                   else raise InvalidModel, "unknown role kind #{role_spec['kind'].inspect}"
                   end
        Authorization::LeaveParty.new(spec.fetch("employee_id"), role_obj)
      end

      def cell(row, action)
        outcome = row["outcomes"].is_a?(Hash) ? row["outcomes"][action] : nil
        return outcome.to_s if outcome

        value = row.fetch("actions")[action]
        value ? "yes" : "no"
      end
    end

    # #41 Typed, bidirectional provenance graph over requirements, specs, tests,
    # code, contracts, proofs, and counterexamples, including assumptions,
    # verified #29/#65 approval binding, hashes, drift, stale links, typed
    # references, duplicate/conflict rejection, and unresolved contradictions.
    class ProvenanceGraph
      GRAPH_SCHEMA_VERSION = 3
      SUPPORTED_INPUT_SCHEMA_VERSIONS = [1, 2, 3].freeze
      SECTIONS = %w[
        business_rules approved_specs requirements specs tests rspec code contracts
        quint lean proofs counterexamples assumptions dependencies
      ].freeze
      SECTION_KINDS = {
        "business_rules" => "business_rule",
        "approved_specs" => "approved_spec",
        "requirements" => "requirement",
        "specs" => "spec",
        "tests" => "test",
        "rspec" => "rspec",
        "code" => "code",
        "contracts" => "contract",
        "quint" => "quint",
        "lean" => "lean",
        "proofs" => "proof",
        "counterexamples" => "counterexample",
        "assumptions" => "assumption",
        "dependencies" => "dependency"
      }.freeze
      RELATIONS = {
        "business_rules" => %w[dependencies spec_ids assumption_ids],
        "approved_specs" => %w[rule_ids requirement_ids assumption_ids],
        "requirements" => %w[dependencies assumption_ids],
        "specs" => %w[requirement_ids rule_ids assumption_ids],
        "tests" => %w[spec_ids rspec_ids assumption_ids],
        "rspec" => %w[spec_ids code_ids assumption_ids],
        "code" => %w[test_ids rspec_ids spec_ids assumption_ids],
        "contracts" => %w[spec_ids code_ids assumption_ids],
        "quint" => %w[spec_ids assumption_ids dependency_ids],
        "lean" => %w[spec_ids contract_ids assumption_ids],
        "proofs" => %w[spec_ids contract_ids assumption_ids],
        "counterexamples" => %w[spec_ids requirement_ids rule_ids],
        "assumptions" => [],
        "dependencies" => []
      }.freeze
      RELATION_TARGETS = {
        "business_rules" => {
          "dependencies" => %w[business_rule dependency],
          "spec_ids" => %w[approved_spec spec],
          "assumption_ids" => %w[assumption]
        },
        "approved_specs" => {
          "rule_ids" => %w[business_rule],
          "requirement_ids" => %w[requirement],
          "assumption_ids" => %w[assumption]
        },
        "requirements" => {
          "dependencies" => %w[requirement business_rule],
          "assumption_ids" => %w[assumption]
        },
        "specs" => {
          "requirement_ids" => %w[requirement],
          "rule_ids" => %w[business_rule],
          "assumption_ids" => %w[assumption]
        },
        "tests" => {
          "spec_ids" => %w[spec approved_spec],
          "rspec_ids" => %w[rspec],
          "assumption_ids" => %w[assumption]
        },
        "rspec" => {
          "spec_ids" => %w[approved_spec spec],
          "code_ids" => %w[code],
          "assumption_ids" => %w[assumption]
        },
        "code" => {
          "test_ids" => %w[test rspec],
          "rspec_ids" => %w[rspec],
          "spec_ids" => %w[approved_spec spec],
          "assumption_ids" => %w[assumption]
        },
        "contracts" => {
          "spec_ids" => %w[spec approved_spec],
          "code_ids" => %w[code],
          "assumption_ids" => %w[assumption]
        },
        "quint" => {
          "spec_ids" => %w[approved_spec spec],
          "assumption_ids" => %w[assumption],
          "dependency_ids" => %w[dependency business_rule]
        },
        "lean" => {
          "spec_ids" => %w[approved_spec spec],
          "contract_ids" => %w[contract],
          "assumption_ids" => %w[assumption]
        },
        "proofs" => {
          "spec_ids" => %w[spec approved_spec],
          "contract_ids" => %w[contract],
          "assumption_ids" => %w[assumption]
        },
        "counterexamples" => {
          "spec_ids" => %w[spec approved_spec],
          "requirement_ids" => %w[requirement],
          "rule_ids" => %w[business_rule]
        },
        "assumptions" => {},
        "dependencies" => {}
      }.freeze
      APPROVED_INTENT_KINDS = %w[business_rule requirement approved_spec].freeze
      RULE_COVERAGE_KINDS = %w[
        approved_spec spec code rspec test lean proof quint contract counterexample
      ].freeze

      def initialize(root:, provenance:, extra_evidence: [], reviewer_keys: {},
                     trusted_reviewers: [], revoked_approval_ids: [], now: Time.now.utc,
                     expected_commit: nil)
        @root = File.expand_path(root)
        @provenance = provenance
        @extra_evidence = Array(extra_evidence)
        @reviewer_keys = reviewer_keys || {}
        @trusted_reviewers = trusted_reviewers || []
        @revoked_approval_ids = Array(revoked_approval_ids).map(&:to_s)
        @now = now
        repository = @provenance["repository"].is_a?(Hash) ? @provenance["repository"] : {}
        declared_commit = @provenance["commit"] || repository["commit"] || repository["revision"]
        @declared_commit = declared_commit && !declared_commit.to_s.strip.empty? ? declared_commit.to_s : nil
        @expected_commit = expected_commit && !expected_commit.to_s.strip.empty? ? expected_commit.to_s : nil
        @target_commit = @expected_commit || @declared_commit
      end

      def to_h
        nodes = []
        nodes_by_id = {}
        duplicate_nodes = []
        invalid_node_ids = []
        edges = []
        seen_edge_keys = {}
        duplicate_edges = []
        type_mismatched_edges = []
        ambiguous_references = []
        self_loops = []
        mismatched_support = []

        sections = @provenance.transform_keys(&:to_s)
        unsourced_edge_declarations = unsourced_edges

        # Pass 1: Build all kind-qualified nodes without overwriting or dropping duplicates.
        sections.each do |section, entries|
          next unless SECTIONS.include?(section)

          kind = SECTION_KINDS.fetch(section)
          Array(entries).each_with_index do |entry, idx|
            node, id_error = build_node(section, kind, entry)
            invalid_node_ids << id_error if id_error
            nid = node.fetch("id")
            if nodes_by_id.key?(nid)
              duplicate_nodes << {
                "id" => nid,
                "section" => section,
                "index" => idx,
                "reason" => "duplicate node id within kind #{kind.inspect}; overwriting or uniq-dropping is forbidden"
              }
            else
              nodes_by_id[nid] = node
            end
            nodes << node
          end
        end

        @extra_evidence.each do |evidence|
          eid = "evidence:#{evidence.fetch('path')}"
          node = {
            "id" => eid,
            "kind" => "evidence",
            "local_id" => evidence.fetch("path"),
            "label" => evidence.fetch("path"),
            "path" => evidence.fetch("path"),
            "status" => evidence["status"] || "unverified",
            "verification_status" => "unverified",
            "basis_kind" => evidence["kind"] || "external_evidence"
          }
          if nodes_by_id.key?(eid)
            duplicate_nodes << { "id" => eid, "section" => "extra_evidence", "reason" => "duplicate evidence node id" }
          else
            nodes_by_id[eid] = node
          end
          nodes << node
        end

        # Pass 2: Build typed edges using strict kind-qualified resolution.
        edge_counter = 0
        sections.each do |section, entries|
          next unless SECTIONS.include?(section)

          kind = SECTION_KINDS.fetch(section)
          Array(entries).each do |entry|
            from_id = qualified_id(kind, entry.fetch("id"))
            source_node = nodes_by_id[from_id]
            RELATIONS.fetch(section, []).each do |relation|
              allowed_kinds = RELATION_TARGETS.fetch(section).fetch(relation)
              relation_name = relation == "dependencies" ? "dependency" : relation.delete_suffix("s")
              edge_kind = "#{kind}_#{relation_name}"
              Array(entry[relation]).each do |raw_ref|
                resolution = resolve_target_ref(raw_ref, allowed_kinds, nodes_by_id)
                target_id = resolution.fetch(:target_id)
                edge_counter += 1
                edge_id = "edge:#{edge_counter}:#{from_id}->#{target_id}:#{edge_kind}"

                if resolution[:error] == :type_mismatch
                  type_mismatched_edges << {
                    "edge_id" => edge_id,
                    "from" => from_id,
                    "to" => target_id,
                    "relation" => relation,
                    "allowed_target_kinds" => allowed_kinds,
                    "actual_target_kind" => resolution[:actual_kind],
                    "reason" => "target kind #{resolution[:actual_kind].inspect} is not allowed for #{section}.#{relation}"
                  }
                elsif resolution[:error] == :ambiguous
                  ambiguous_references << {
                    "edge_id" => edge_id,
                    "from" => from_id,
                    "reference" => raw_ref,
                    "candidates" => resolution[:candidates],
                    "reason" => "ambiguous unqualified reference #{raw_ref.inspect}"
                  }
                end

                self_loops << edge_id if from_id == target_id

                edge_key = [from_id, target_id, edge_kind]
                if seen_edge_keys[edge_key]
                  duplicate_edges << { "edge_id" => edge_id, "from" => from_id, "to" => target_id, "kind" => edge_kind }
                else
                  seen_edge_keys[edge_key] = edge_id
                end

                target_node = nodes_by_id[target_id]
                support = evaluate_support_status(source_node, target_node)
                if support[:status] == "mismatched_subject"
                  mismatched_support << {
                    "edge_id" => edge_id,
                    "from" => from_id,
                    "to" => target_id,
                    "reason" => support[:reason]
                  }
                end

                edges << {
                  "edge_id" => edge_id,
                  "from" => from_id,
                  "to" => target_id,
                  "kind" => edge_kind,
                  "direction" => "forward",
                  "link_status" => "declared",
                  "support_status" => support[:status],
                  "support_reason" => support[:reason]
                }
              end
            end
          end
        end

        input_schema_version = @provenance["schema_version"]
        unsupported_schema_versions = if input_schema_version.nil? || SUPPORTED_INPUT_SCHEMA_VERSIONS.include?(input_schema_version)
          []
        else
          [{ "schema_version" => input_schema_version,
             "supported" => SUPPORTED_INPUT_SCHEMA_VERSIONS,
             "reason" => "unsupported provenance graph input schema_version" }]
        end
        missing_links = edges.reject { |edge| nodes_by_id.key?(edge.fetch("to")) }
        cycles = cycles(nodes, edges)
        external_nodes = nodes.select { |node| node["status"] == "external" }.map { |node| node.fetch("id") }
        invalid_path_nodes = nodes.select { |node| node["status"] == "invalid_path" }.map { |node| node.fetch("id") }
        invalid_span_nodes = nodes.select { |node| node["status"] == "invalid_span" }.map { |node| node.fetch("id") }
        source_span_issues = nodes.filter_map do |node|
          issue = node["source_span_issue"]
          issue ? issue.merge("node" => node.fetch("id")) : nil
        end
        source_span_drift = source_span_issues.select { |row| row["type"] == "source_span_drift" }.map { |row| row["node"] }.uniq
        different_commit_evidence = nodes.select { |node| node["commit_status"] == "mismatched" }.map do |node|
          {
            "id" => node.fetch("id"),
            "expected_commit" => @target_commit,
            "actual_commit" => node["commit"] || node["revision"],
            "commit" => node["commit"],
            "revision" => node["revision"]
          }
        end
        commit_unbound_nodes = nodes.select { |node| node["commit_status"] == "unbound" }.map { |node| node.fetch("id") }
        commit_binding_errors = if @expected_commit && @declared_commit && @expected_commit != @declared_commit
          [{
            "expected_commit" => @expected_commit,
            "declared_commit" => @declared_commit,
            "reason" => "provenance document commit differs from the expected target commit"
          }]
        else
          []
        end
        orphan_rules = orphan_rules(nodes, edges)
        unproven_links = edges.reject { |edge| edge["support_status"] == "verified_support" }.map do |edge|
          {
            "edge_id" => edge.fetch("edge_id"),
            "from" => edge.fetch("from"),
            "to" => edge.fetch("to"),
            "kind" => edge.fetch("kind"),
            "support_status" => edge.fetch("support_status"),
            "support_reason" => edge["support_reason"]
          }
        end
        stale = nodes.select do |node|
          %w[missing drift unverified external invalid_path invalid_span stale_commit].include?(node["status"])
        end.map { |node| node.fetch("id") } +
                missing_links.map { |edge| "#{edge['from']} -> #{edge['to']}" }
        contradictions = Array(@provenance["contradictions"]).select { |row| row["status"] != "resolved" }
        inferred = nodes.select { |node| node["intent_kind"] == "inferred" || node["basis_kind"] == "inferred_hypothesis" }
        approved_intent = nodes.select { |node| node["approval_status"] == "verified_approved" }.map { |node| node.fetch("id") }
        unverified_approvals = nodes.select { |node| node["approval_status"] == "unverified_approval" }.map { |node| node.fetch("id") }
        revoked_approvals = nodes.select { |node| node["approval_status"] == "revoked" }.map { |node| node.fetch("id") }
        stale_approvals = nodes.select { |node| node["approval_status"] == "stale_approval" }.map { |node| node.fetch("id") }
        unapproved = nodes.select do |node|
          APPROVED_INTENT_KINDS.include?(node["kind"]) && node["approval_status"] != "verified_approved"
        end

        status = if cycles.any? || missing_links.any? || contradictions.any? ||
                    duplicate_nodes.any? || invalid_node_ids.any? || type_mismatched_edges.any? ||
                    ambiguous_references.any? || duplicate_edges.any? || self_loops.any? ||
                    mismatched_support.any? || revoked_approvals.any? || invalid_path_nodes.any? ||
                    invalid_span_nodes.any? || commit_binding_errors.any? ||
                    unsourced_edge_declarations.any? || unsupported_schema_versions.any? ||
                    nodes.any? { |node| node["status"] == "missing" }
          "invalid"
        elsif stale.any? || inferred.any? || unapproved.any? || external_nodes.any? ||
              unverified_approvals.any? || stale_approvals.any? ||
              orphan_rules.any? || different_commit_evidence.any? || commit_unbound_nodes.any? ||
              nodes.any? { |node| node["status"] == "unverified" }
          "needs_review"
        else
          "valid"
        end

        backward_edges = edges.map do |edge|
          edge.merge(
            "edge_id" => edge.fetch("edge_id"),
            "from" => edge.fetch("to"),
            "to" => edge.fetch("from"),
            "kind" => "reverse_#{edge['kind']}",
            "direction" => "backward"
          )
        end

        assumption_rows = nodes.flat_map do |node|
          Array(node["assumptions"]).map { |assumption| { "node" => node.fetch("id"), "assumption" => assumption } }
        end
        assumption_rows += nodes.select { |node| node["kind"] == "assumption" }.map do |node|
          { "node" => node.fetch("id"), "assumption" => node["statement"] || node["label"] }
        end

        {
          "schema_version" => GRAPH_SCHEMA_VERSION,
          "kind" => "rails_formal_provenance_graph",
          "graph_version" => @provenance["graph_version"] || @provenance["version"] || "1",
          "graph_digest" => Digest::SHA256.hexdigest(JSON.generate(canonical_input(@provenance))),
          "status" => status,
          "nodes" => nodes,
          "edges" => edges,
          "forward_edges" => edges,
          "backward_edges" => backward_edges,
          "duplicate_nodes" => duplicate_nodes,
          "invalid_node_ids" => invalid_node_ids,
          "type_mismatched_edges" => type_mismatched_edges,
          "ambiguous_references" => ambiguous_references,
          "duplicate_edges" => duplicate_edges,
          "self_loops" => self_loops,
          "missing_links" => missing_links.map { |e| { "edge_id" => e["edge_id"], "from" => e["from"], "to" => e["to"] } },
          "mismatched_support" => mismatched_support,
          "external_nodes" => external_nodes,
          "cycles" => cycles,
          "stale_links" => stale.uniq,
          "drift" => nodes.select { |node| node["status"] == "drift" }.map { |node| node.fetch("id") },
          "source_span_issues" => source_span_issues,
          "source_span_drift" => source_span_drift,
          "target_commit" => @target_commit,
          "different_commit_evidence" => different_commit_evidence,
          "commit_unbound_nodes" => commit_unbound_nodes,
          "commit_binding_errors" => commit_binding_errors,
          "orphan_rules" => orphan_rules,
          "unproven_links" => unproven_links,
          "unsourced_edge_declarations" => unsourced_edge_declarations,
          "unresolved_contradictions" => contradictions,
          "approved_intent" => approved_intent,
          "unverified_approvals" => unverified_approvals,
          "revoked_approvals" => revoked_approvals,
          "stale_approvals" => stale_approvals,
          "inferred_hypotheses" => inferred.map { |node| node.fetch("id") },
          "unapproved_requirements" => unapproved.map { |node| node.fetch("id") },
          "unsupported_schema_versions" => unsupported_schema_versions,
          "assumptions" => assumption_rows.uniq,
          "limitations" => [
            "Edges are declared support links; declared_only status is strictly separated from verified_support.",
            "A missing, tampered, external, or drifted artifact is never counted as present or verified.",
            "Approved intent requires cryptographic verification via TrustedApproval (#29/#65); self-declared approved flags are rejected.",
            "Approval authority, subject, version, content hash, property, reason, scope, validity, and revocation are checked; stale approvals are not approved intent.",
            "An inferred hypothesis is displayed separately and never counted as approved intent.",
            "Unproven links are listed in unproven_links; status=valid certifies declaration, hash, and binding structure only, not that every declared link is semantically proved.",
            "A node's source_span is bound to the repository file lines; out-of-range spans and mismatched expected span digests are never counted as present.",
            "When a target commit is declared or supplied, path-bearing evidence from another commit or without commit binding is stale and never verified.",
            "Business rules without any linked specification, implementation, test, proof, or counterexample are reported in orphan_rules.",
            "Summary-only edge declarations are rejected and never converted into graph edges without an explicit source reference field.",
            "The graph cannot detect an unmodelled dependency that no document declares, and status=valid does not prove whole-system business truth."
          ]
        }
      end

      def trace(node_id)
        graph = to_h
        forward = graph.fetch("forward_edges").group_by { |edge| edge.fetch("from") }.transform_values { |rows| rows.map { |row| row.fetch("to") } }
        backward = graph.fetch("backward_edges").group_by { |edge| edge.fetch("from") }.transform_values { |rows| rows.map { |row| row.fetch("to") } }
        { "node" => graph.fetch("nodes").find { |node| node.fetch("id") == node_id },
          "downstream" => walk(node_id, forward),
          "upstream" => walk(node_id, backward) }
      end

      def to_mermaid
        graph = to_h
        lines = ["flowchart LR"]
        graph.fetch("nodes").each do |node|
          label = (node["label"] || node["path"] || node.fetch("id")).to_s.gsub('"', "'")
          shape = case node.fetch("kind")
                  when "requirement" then ["([", "])"]
                  when "proof" then ["[[", "]]"]
                  when "counterexample" then ["{{", "}}"]
                  else ["[", "]"]
                  end
          lines << "  #{mermaid_id(node.fetch('id'))}#{shape[0]}\"#{label} (#{node['status']})\"#{shape[1]}"
        end
        graph.fetch("edges").each do |edge|
          lines << "  #{mermaid_id(edge.fetch('from'))} -->|#{edge.fetch('kind')}| #{mermaid_id(edge.fetch('to'))}"
        end
        lines.join("\n")
      end

      private

      def qualified_id(kind, raw_id)
        str = raw_id.to_s
        if str.include?(":")
          prefix, local = str.split(":", 2)
          prefix == kind ? str : "#{kind}:#{local}"
        else
          "#{kind}:#{str}"
        end
      end

      def resolve_target_ref(raw_ref, allowed_kinds, nodes_by_id)
        ref = raw_ref.to_s
        if ref.include?(":")
          ref_kind, _local = ref.split(":", 2)
          unless allowed_kinds.include?(ref_kind)
            return { target_id: ref, error: :type_mismatch, actual_kind: ref_kind }
          end
          { target_id: ref, error: nil }
        elsif allowed_kinds.length == 1
          { target_id: "#{allowed_kinds.first}:#{ref}", error: nil }
        else
          candidates = allowed_kinds.map { |k| "#{k}:#{ref}" }.select { |cid| nodes_by_id.key?(cid) }
          if candidates.length > 1
            { target_id: ref, error: :ambiguous, candidates: candidates }
          elsif candidates.length == 1
            { target_id: candidates.first, error: nil }
          else
            { target_id: "#{allowed_kinds.first}:#{ref}", error: nil }
          end
        end
      end

      def evaluate_support_status(source_node, target_node)
        return { status: "unverified", reason: "source or target node missing" } unless source_node && target_node
        return { status: "unverified", reason: "source node status is #{source_node['status']}" } unless source_node["status"] == "present"

        src_prop = source_node["target_property"] || source_node["subject_property"]
        tgt_prop = target_node["property_id"] || target_node["target_property"]
        if src_prop && !src_prop.to_s.strip.empty? && tgt_prop && !tgt_prop.to_s.strip.empty? && src_prop.to_s != tgt_prop.to_s
          return {
            status: "mismatched_subject",
            reason: "source binds to property #{src_prop.inspect} but linked target is #{tgt_prop.inspect}"
          }
        end

        src_spec_sha = source_node["target_spec_sha256"]
        if src_spec_sha && target_node["hash"] && src_spec_sha != target_node["hash"]
          return {
            status: "mismatched_subject",
            reason: "source target_spec_sha256 does not match linked target hash"
          }
        end

        if source_node["verification_status"] == "verified" &&
           ((!src_prop.to_s.strip.empty? && src_prop.to_s == tgt_prop.to_s) ||
            (src_spec_sha && src_spec_sha == target_node["hash"]))
          { status: "verified_support", reason: "verified execution/proof bound to target subject" }
        else
          { status: "declared_only", reason: "link declared with valid file hash; semantic support not independently verified" }
        end
      end

      def verify_node_approval(section, local_id, entry, actual_hash, expected_hash)
        record = entry["approval_record"] || entry["approval"]
        kind = SECTION_KINDS.fetch(section, section)
        claims_approved = entry["approved"] == true || entry["intent_kind"] == "approved"
        requires_approval = claims_approved || section == "approved_specs"

        if record.is_a?(Hash)
          if record["revoked"] == true || !record["revoked_at"].to_s.strip.empty? ||
             @revoked_approval_ids.include?(record["approval_id"].to_s)
            return { status: "revoked", approved: false, intent_kind: "revoked", approver: record["reviewer"], error: "approval was revoked" }
          end

          content_sha = actual_hash || expected_hash
          expected = {}
          subject_bound = false
          if record.key?("requirement_id")
            expected["requirement_id"] = local_id
            subject_bound = true
          end
          if record.key?("subject")
            expected["subject"] = local_id
            subject_bound = true
          end
          if kind == "business_rule" && record.key?("rule_id")
            expected["rule_id"] = local_id
            subject_bound = true
          end
          if kind == "approved_spec" && !subject_bound
            return {
              status: "unverified_approval", approved: false, intent_kind: "unverified",
              approver: record["reviewer"],
              error: "approved_spec approval does not bind the spec subject id"
            }
          end

          if entry["version"] && !entry["version"].to_s.strip.empty?
            expected["version"] = entry["version"]
          end
          if content_sha
            expected["sha256"] = content_sha
          end
          if entry["property_id"] && !entry["property_id"].to_s.strip.empty?
            expected["property_id"] = entry["property_id"] if kind == "approved_spec" || record.key?("property_id")
          end
          if entry["statement"] && record.key?("statement_sha256")
            expected["statement_sha256"] = Digest::SHA256.hexdigest(entry["statement"].to_s)
          end

          if kind == "approved_spec"
            rule_ids = Array(entry["rule_ids"]).map(&:to_s)
            record_rule = record["rule_id"]
            record_rule = Array(record["rule_ids"]).first if record_rule.nil? && record.key?("rule_ids")
            if rule_ids.any? && (record_rule.nil? || !rule_ids.include?(record_rule.to_s))
              return {
                status: "unverified_approval", approved: false, intent_kind: "unverified",
                approver: record["reviewer"],
                error: "approved_spec approval rule_id does not match the linked business rule"
              }
            end
          end

          begin
            verified = TrustedApproval.verify(
              record,
              reviewer_keys: @reviewer_keys,
              trusted_reviewers: @trusted_reviewers,
              now: @now,
              revoked_ids: @revoked_approval_ids,
              expected: expected,
              required_authority: "approve_spec",
              subject_scope: local_id
            )
            if record["reason"].to_s.strip.empty?
              return { status: "unverified_approval", approved: false, intent_kind: "unverified", approver: record["reviewer"], error: "approval missing reason" }
            end
            { status: "verified_approved", approved: true, intent_kind: "approved", approver: verified["reviewer"], error: nil }
          rescue TrustedApproval::Invalid => e
            msg = e.message.to_s
            st = if msg.include?("revoked")
              "revoked"
            elsif msg.include?("does not match") || msg.include?("expired") || msg.include?("not yet valid")
              "stale_approval"
            else
              "unverified_approval"
            end
            { status: st, approved: false, intent_kind: st == "revoked" ? "revoked" : "unverified", approver: record["reviewer"], error: msg }
          end
        elsif requires_approval
          # Self-declared approved=true / intent_kind="approved" without verified TrustedApproval record is NEVER trusted!
          error = if section == "approved_specs"
            "approved_spec requires a verified TrustedApproval record bound to subject, rule, property, version, and hash (#29/#65)"
          else
            "self-declared approval without verified TrustedApproval record (#29/#65)"
          end
          { status: "unverified_approval", approved: false, intent_kind: "unverified", approver: entry["approver"], error: error }
        elsif entry["intent_kind"] == "inferred" || entry["basis_kind"] == "inferred_hypothesis"
          { status: "inferred_hypothesis", approved: false, intent_kind: "inferred", approver: nil, error: nil }
        elsif %w[business_rule requirement].include?(kind)
          { status: "unapproved", approved: false, intent_kind: "unapproved", approver: nil, error: nil }
        else
          { status: "not_applicable", approved: false, intent_kind: entry["intent_kind"], approver: nil, error: nil }
        end
      end

      def build_node(section, kind, entry)
        raw_id = entry.fetch("id").to_s
        id_error = nil
        if raw_id.include?(":")
          prefix, local_id = raw_id.split(":", 2)
          if prefix != kind
            id_error = { "raw_id" => raw_id, "section" => section, "expected_kind" => kind, "reason" => "node id kind prefix mismatch" }
          end
          id = "#{kind}:#{local_id}"
        else
          local_id = raw_id
          id = "#{kind}:#{local_id}"
        end

        path = entry["path"]
        expected = entry["sha256"] || entry["expected_sha256"]
        actual = nil
        status = if path.nil?
          %w[assumption dependency].include?(kind) ? "declared" : "unverified"
        elsif path.to_s.start_with?("external:")
          "external"
        else
          absolute = File.expand_path(path, @root)
          if !absolute.start_with?("#{@root}/") && absolute != @root
            "invalid_path"
          elsif !File.file?(absolute)
            "missing"
          else
            actual = Digest::SHA256.file(absolute).hexdigest
            if expected && actual != expected
              "drift"
            elsif expected.nil?
              "unverified"
            else
              "present"
            end
          end
        end

        span = entry["source_span"] || entry["span"]
        span_status = "not_applicable"
        span_digest = nil
        span_issue = nil
        if span
          unless span.is_a?(Hash)
            span_status = "invalid"
            span_issue = { "type" => "invalid_span", "reason" => "source_span must be an object" }
            status = "invalid_span"
          else
            start_line = span["start_line"]
            end_line = span["end_line"]
            unless start_line.is_a?(Integer) && end_line.is_a?(Integer) && start_line >= 1 && end_line >= start_line
              span_status = "invalid"
              span_issue = {
                "type" => "invalid_span",
                "span" => span,
                "reason" => "source_span requires integer start_line/end_line with 1 <= start_line <= end_line"
              }
              status = "invalid_span"
            end
            if span_issue.nil?
              span_absolute = path.nil? ? nil : File.expand_path(path, @root)
              inside_root = span_absolute && (span_absolute.start_with?("#{@root}/") || span_absolute == @root)
              if inside_root && File.file?(span_absolute)
                lines = File.readlines(span_absolute)
                if end_line > lines.length
                  span_status = "out_of_range"
                  span_issue = {
                    "type" => "invalid_span",
                    "span" => span,
                    "line_count" => lines.length,
                    "reason" => "source_span end_line exceeds file line count"
                  }
                  status = "invalid_span"
                else
                  span_digest = Digest::SHA256.hexdigest(lines[(start_line - 1)...end_line].join)
                  expected_span_digest = entry["source_span_sha256"] || span["sha256"]
                  if expected_span_digest && expected_span_digest.to_s != span_digest
                    span_status = "mismatch"
                    span_issue = {
                      "type" => "source_span_drift",
                      "span" => { "start_line" => start_line, "end_line" => end_line },
                      "expected_sha256" => expected_span_digest.to_s,
                      "actual_sha256" => span_digest,
                      "reason" => "source_span content digest does not match expected source span"
                    }
                    status = "drift" if status == "present"
                  elsif expected_span_digest
                    span_status = "present"
                  else
                    span_status = "unattested"
                  end
                end
              elsif status != "present" && status != "drift"
                span_status = "unverified"
              end
            end
          end
        end

        commit_status = "unchecked"
        if @target_commit
          commit_values = [entry["commit"], entry["revision"]].compact.map(&:to_s).reject(&:empty?)
          if path.nil? || path.to_s.strip.empty?
            commit_status = "not_required"
          elsif commit_values.empty?
            commit_status = "unbound"
            status = "stale_commit" if status == "present"
          elsif commit_values.all? { |value| value == @target_commit }
            commit_status = "matched"
          else
            commit_status = "mismatched"
            status = "stale_commit" if status == "present"
          end
        end

        approval_info = verify_node_approval(section, local_id, entry, actual, expected)
        verification_status = if status != "present"
          "unverified"
        elsif entry["execution_status"] == "failed" || entry["execution_status"] == "unknown"
          entry["execution_status"]
        elsif entry["lean_verified"] == true || entry["execution_status"] == "passed" || entry["attestation_verified"] == true
          "verified"
        else
          "present_unattested"
        end

        default_basis = {
          "business_rules" => "approved_intent", "approved_specs" => "approved_specification",
          "requirements" => "approved_intent", "specs" => "formal_specification",
          "tests" => "executable_test", "rspec" => "rspec_execution_test",
          "code" => "implementation", "contracts" => "contract", "quint" => "quint_model",
          "lean" => "lean_proof", "proofs" => "proof", "counterexamples" => "counterexample",
          "assumptions" => "assumption", "dependencies" => "dependency"
        }.fetch(section, "declared")

        node = {
          "id" => id,
          "kind" => kind,
          "local_id" => local_id,
          "label" => entry["label"] || entry["title"] || entry["statement"] || id,
          "path" => path,
          "revision" => entry["revision"],
          "commit" => entry["commit"],
          "source_span" => entry["source_span"] || entry["span"],
          "source_span_sha256" => span_digest,
          "source_span_status" => span_status,
          "source_span_issue" => span_issue,
          "commit_status" => commit_status,
          "version" => entry["version"],
          "hash" => actual,
          "expected_sha256" => expected,
          "status" => status,
          "verification_status" => verification_status,
          "drift" => status == "drift",
          "approver" => approval_info[:approver],
          "approved" => approval_info[:approved],
          "approval_status" => approval_info[:status],
          "approval_error" => approval_info[:error],
          "intent_kind" => approval_info[:intent_kind],
          "basis_kind" => entry["basis_kind"] || (approval_info[:intent_kind] == "inferred" ? "inferred_hypothesis" : default_basis),
          "property_id" => entry["property_id"],
          "target_property" => entry["target_property"],
          "subject_property" => entry["subject_property"],
          "target_spec_sha256" => entry["target_spec_sha256"],
          "theorem_name" => entry["theorem_name"],
          "verification_scope" => entry["verification_scope"],
          "assumptions" => Array(entry["assumptions"]),
          "contradiction" => entry["contradiction"],
          "statement" => entry["statement"]
        }
        [node, id_error]
      end

      def unsourced_edges
        declarations = []
        if @provenance.key?("edges")
          append_unsourced_edges(declarations, "provenance.edges", @provenance["edges"])
        end
        %w[summary edge_summary link_summary].each do |key|
          value = @provenance[key]
          next unless value.is_a?(Hash)
          next unless value.key?("edges") || value.key?("links")

          field = value.key?("edges") ? "edges" : "links"
          append_unsourced_edges(declarations, "provenance.#{key}.#{field}", value[field])
        end
        declarations
      end

      def append_unsourced_edges(declarations, source, value)
        if value.is_a?(Array)
          value.each do |edge|
            declarations << { "source" => source, "edge" => edge }
          end
        elsif !value.nil?
          declarations << { "source" => source, "edge" => value, "reason" => "edge declaration must be an array" }
        end
      end

      def orphan_rules(nodes, edges)
        neighbors = Hash.new { |hash, key| hash[key] = [] }
        edges.each do |edge|
          neighbors[edge.fetch("from")] << edge.fetch("to")
          neighbors[edge.fetch("to")] << edge.fetch("from")
        end
        nodes.select { |node| node["kind"] == "business_rule" }.map { |node| node.fetch("id") }.uniq.filter_map do |id|
          covered = neighbors[id].any? do |other_id|
            RULE_COVERAGE_KINDS.include?(other_id.split(":", 2).first.to_s)
          end
          id unless covered
        end
      end

      def canonical_input(value)
        case value
        when Hash
          value.keys.map(&:to_s).sort.each_with_object({}) do |key, out|
            original = value.key?(key) ? key : value.keys.find { |candidate| candidate.to_s == key }
            out[key] = canonical_input(value[original])
          end
        when Array
          value.map { |item| canonical_input(item) }
        else
          value
        end
      end

      def walk(start, adjacency)
        visited = {}
        queue = [start]
        until queue.empty?
          node = queue.shift
          Array(adjacency[node]).each do |child|
            next if visited[child]

            visited[child] = true
            queue << child
          end
        end
        visited.keys
      end

      def cycles(nodes, edges)
        adjacency = edges.group_by { |edge| edge.fetch("from") }.transform_values { |rows| rows.map { |row| row.fetch("to") } }
        visiting = {}
        visited = {}
        found = []
        walk = lambda do |node, path|
          return if visited[node]

          if visiting[node]
            start = path.index(node) || 0
            found << (path[start..] + [node])
            return
          end
          visiting[node] = true
          Array(adjacency[node]).each { |child| walk.call(child, path + [node]) }
          visiting.delete(node)
          visited[node] = true
        end
        nodes.each { |node| walk.call(node.fetch("id"), []) }
        found.uniq
      end

      def mermaid_id(id)
        id.gsub(/[^A-Za-z0-9_]/, "_")
      end
    end

    # #41 legacy issue/evidence graph retained for the assurance ledger. New
    # typed provenance work should use ProvenanceGraph.
    class EvidenceGraph
      def initialize(root:, resolution:, catalog:, plan: nil, provenance: nil)
        @root = File.expand_path(root)
        @resolution = resolution
        @catalog = catalog
        @plan = plan
        @provenance = provenance
      end

      def to_h
        nodes = []
        edges = []
        issues = @catalog.fetch("issues")
        entries = @resolution.fetch("issues")
        issues.each do |issue|
          number = issue.fetch("number")
          entry = entries.fetch(number.to_s)
          node_id = "issue:#{number}"
          nodes << { "id" => node_id, "kind" => "issue", "label" => issue.fetch("title"), "status" => entry.fetch("status") }
          Array(issue["dependencies"]).each do |dependency|
            next if dependency == "なし" || dependency.to_s.empty?

            dep_number = dependency[/#?(\d+)/, 1]
            edges << { "from" => node_id, "to" => "issue:#{dep_number}", "kind" => "depends_on" } if dep_number
          end
          entry.fetch("evidence").each do |evidence|
            evidence_id = "evidence:#{evidence.fetch('path')}"
            nodes << evidence_node(evidence, evidence_id)
            edges << { "from" => node_id, "to" => evidence_id, "kind" => "supported_by" }
          end
        end
        @plan&.fetch("properties", [])&.each do |property|
          nodes << { "id" => "property:#{property.fetch('id')}", "kind" => "property", "label" => property.fetch("id"), "status" => property.fetch("status") }
        end
        graph = { "schema_version" => 1, "kind" => "rails_formal_evidence_graph", "nodes" => nodes.uniq, "edges" => edges.uniq }
        graph["cycles"] = cycles(graph)
        graph["stale_evidence"] = nodes.select { |node| node["kind"] == "evidence" && node["stale"] }.map { |node| node.fetch("path") }
        graph["status"] = if !graph["cycles"].empty? || !graph["stale_evidence"].empty?
          "invalid"
        elsif nodes.any? { |node| node["kind"] == "evidence" && node["path"].to_s.start_with?("external:") }
          "partial_external"
        else
          "valid"
        end
        graph["limitations"] = [
          "Edges are the checked-in support links, not an automatic semantic dependency proof.",
          "A stale digest rejects the graph; a missing external source is reported as partial rather than silently accepted."
        ]
        graph["provenance"] = ProvenanceGraph.new(root: @root, provenance: @provenance).to_h if @provenance
        graph
      end

      def to_mermaid
        graph = to_h
        lines = ["flowchart LR"]
        graph.fetch("nodes").each do |node|
          label = (node["label"] || node["path"] || node.fetch("id")).to_s.gsub('"', "'")
          lines << "  #{mermaid_id(node.fetch('id'))}[\"#{label} (#{node['status']})\"]"
        end
        graph.fetch("edges").each { |edge| lines << "  #{mermaid_id(edge.fetch('from'))} -->|#{edge.fetch('kind')}| #{mermaid_id(edge.fetch('to'))}" }
        lines.join("\n")
      end

      private

      def evidence_node(evidence, id)
        if evidence["path"].to_s.start_with?("external:")
          return { "id" => id, "kind" => "evidence", "path" => evidence.fetch("path"), "status" => "external",
                   "stale" => false, "boundary" => evidence.fetch("boundary") }
        end
        absolute = File.expand_path(evidence.fetch("path"), @root)
        exists = absolute.start_with?("#{@root}/") && File.file?(absolute)
        actual = exists ? ProofCarrying.digest_file(absolute) : nil
        stale = evidence["sha256"] && actual != evidence["sha256"]
        { "id" => id, "kind" => "evidence", "path" => evidence.fetch("path"), "status" => exists ? "present" : "missing",
          "sha256" => actual, "expected_sha256" => evidence["sha256"], "stale" => stale,
          "boundary" => evidence.fetch("boundary") }
      end

      def cycles(graph)
        adjacency = graph.fetch("edges").group_by { |edge| edge.fetch("from") }.transform_values { |edges| edges.map { |edge| edge.fetch("to") } }
        visiting = {}
        visited = {}
        found = []
        walk = lambda do |node, path|
          return if visited[node]
          if visiting[node]
            start = path.index(node) || 0
            found << (path[start..] + [node])
            return
          end
          visiting[node] = true
          Array(adjacency[node]).each { |child| walk.call(child, path + [node]) }
          visiting.delete(node)
          visited[node] = true
        end
        graph.fetch("nodes").each { |node| walk.call(node.fetch("id"), []) }
        found.uniq
      end

      def mermaid_id(id)
        id.gsub(/[^A-Za-z0-9_]/, "_")
      end
    end

    # #42 Executable spec simulator. With a model it exposes enabled actions and
    # applies guards/updates; with a recorded trace it replays it. It never
    # pretends that a simulated step is a live Rails execution.
    class Simulator
      COMMANDS = %w[state step back reset diff counterexample enabled do apply transition set explain replay scope help quit].freeze

      def initialize(trace_input = nil, trace: nil, counterexample: nil, model: nil, initial_state: nil, scope: nil,
                     live_replay: nil, trace_path: nil, root: nil, timeout_seconds: 300)
        trace = trace || trace_input
        @trace = trace && (trace["trace"].is_a?(Hash) ? trace.fetch("trace") : trace)
        @counterexample = counterexample
        @model = model
        model_scope = model.is_a?(Hash) && model["scope"].is_a?(Hash) ? model["scope"] : {}
        @scope = model_scope.merge(scope || {}) do |key, old_value, new_value|
          key == "gaps" ? Array(old_value) + Array(new_value) : new_value
        end
        @root = File.expand_path(root || Dir.pwd)
        @trace_path = trace_path && File.expand_path(trace_path.to_s, @root)
        @timeout_seconds = timeout_seconds
        @live_claim = live_replay
        @live_claim_error = live_claim_error(live_replay)
        @live_result = nil
        @live_result_epoch = nil
        @epoch = 0
        @state_changed_since_claim = false
        raise InvalidModel, "live replay claim must be an object" if live_replay && !live_replay.is_a?(Hash)

        if model
          @model_states = Array(model.fetch("states")).to_h { |state| [state.fetch("id"), state] }
          @state_id = initial_state || model.fetch("initial")
          raise InvalidModel, "unknown initial state #{@state_id.inspect}" unless @model_states.key?(@state_id)
          @world = @model_states.fetch(@state_id).fetch("values", {}).transform_keys(&:to_s)
          @history = [snapshot]
        elsif @trace
          @states = @trace.fetch("states")
          raise InvalidModel, "trace must have at least one state" unless @states.is_a?(Array) && !@states.empty?

          @position = 0
        else
          raise InvalidModel, "a trace or model is required"
        end
      end

      def run_script(commands)
        logs = []
        Array(commands).each do |command|
          stripped = command.strip
          case stripped
          when "state"
            logs << { "command" => command, "state" => current_values }
          when /\Astep(?:\s+(\d+))?\z/
            count = Regexp.last_match(1)&.to_i || 1
            logs << step(count, command)
          when "back"
            logs << back
          when "reset"
            logs << reset
          when "diff"
            logs << diff_log
          when "enabled"
            logs << { "command" => command, "enabled" => enabled_actions }
          when /\A(?:do|apply|transition)\s+(.+)\z/
            logs << apply_action(Regexp.last_match(1).strip)
          when /\Aset\s+(\w+)\s+(.+)\z/
            logs << set_condition(Regexp.last_match(1), Regexp.last_match(2).strip)
          when "counterexample"
            logs << { "command" => command, "counterexample" => @counterexample }
          when "explain"
            logs << { "command" => command, "explanation" => explain_counterexample }
          when "replay"
            logs << { "command" => command, "replay" => replay_evidence(execute: true) }
          when "scope"
            logs << { "command" => command, "scope" => simulation_scope }
          when "help"
            logs << { "command" => command, "commands" => COMMANDS }
          when "quit"
            break
          else
            logs << { "command" => command, "error" => "unknown command" }
          end
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_simulator_log",
          "status" => simulation_status,
          "evidence_level" => evidence_level,
          "live_claimed" => !@live_claim.nil?,
          "position" => @model ? @history.length - 1 : @position,
          "state_count" => @model ? @history.length : @states.length,
          "log" => logs,
          "observed" => observed_summary,
          "expected" => expected_summary,
          "replay" => cached_replay_evidence,
          "scope" => simulation_scope,
          "limitations" => [
            "The simulator operates on a declared model, a recorded trace, or an explicitly labelled live Rails replay.",
            "Only the modelled variables and transitions are available; a model-only or recorded result is not implementation evidence.",
            "A counterexample is only called minimal when reverified minimization evidence and a reproduced replay are present.",
            "Simulation gaps against the Rails implementation are listed in scope, not silently closed."
          ]
        }
      end

      def explain_counterexample
        return nil unless @counterexample

        states = Array(@counterexample["states"])
        violation = @counterexample["violation"] || @counterexample["invariant"]
        reported_minimal = Array(@counterexample["minimal_actions"])
        minimal = nil
        violating_state = nil
        if violation && states.any?
          states.each_with_index do |state, index|
            next if index.zero?

            environment = value_hash(state)
            begin
              next unless SpecExpression.truthy?(SpecExpression.evaluate(violation, environment))
            rescue SpecExpression::ParseError, SpecExpression::EvaluationError
              next
            end
            minimal = index
            violating_state = state
            break
          end
        end
        if minimal.nil?
          minimal = reported_minimal.empty? ? [states.length - 1, 0].max : reported_minimal.length
          violating_state ||= states.last
        end
        prior = states[[minimal - 1, 0].max]
        changed = changes(value_hash(prior), value_hash(violating_state))

        replay = Array(@counterexample["replays"]).last || @counterexample["replay"]
        replay_status = replay.is_a?(Hash) ? replay["status"].to_s : @counterexample["replay_status"].to_s
        replay_status = nil if replay_status.to_s.empty?
        minimization = @counterexample["minimization"]
        minimization_ok = minimization.is_a?(Hash) && minimization["reverified"] == true &&
                          minimization["actions_removed"].is_a?(Integer) &&
                          minimization["values_rewritten"].is_a?(Integer)
        minimized = minimization_ok && %w[reproduced verified].include?(replay_status) &&
                    Array(@counterexample["actions"]).any? && !states.empty?
        actions = Array(@counterexample["actions"])
        steps = actions.each_with_index.map do |action, index|
          inputs = action.is_a?(Hash) ? (action["inputs"] || action["arguments"] || {}) : {}
          name = action.is_a?(Hash) ? (action["action"] || action["type"]) : action
          {
            "index" => index,
            "action" => name,
            "inputs" => inputs,
            "state_after" => states[index + 1] || states[index]
          }
        end
        live = cached_live_result
        observed = if live
                     {
                       "source" => "live_rails", "status" => live["status"], "live" => live["live"],
                       "steps" => live["steps"], "comparison" => live["comparison"]
                     }
                   elsif replay
                     {
                       "source" => "recorded_fixture", "status" => replay_status || "recorded", "live" => false,
                       "result" => replay["rails_result"] || replay["observed"],
                       "trace_sha256" => replay["trace_sha256"]
                     }
                   else
                     { "source" => "none", "status" => "not_run", "live" => false }
                   end
        {
          "property" => @counterexample["property"],
          "violation" => violation,
          "minimal_state_count" => minimal,
          "violating_state_index" => minimal,
          "minimal_actions" => if minimized
                                 sequence = Array(@counterexample["minimal_actions"])
                                 sequence.empty? ? Array(@counterexample["actions"]) : sequence
                               end,
          "reported_minimal_actions" => reported_minimal,
          "minimality" => {
            "status" => minimized ? "verified_by_replay" : "unverified",
            "claim" => minimized ? "minimal_under_recorded_replay" : "not_established",
            "evidence" => {
              "reverified" => minimization.is_a?(Hash) ? minimization["reverified"] : nil,
              "replay_status" => replay_status,
              "actions_removed" => minimization.is_a?(Hash) ? minimization["actions_removed"] : nil,
              "values_rewritten" => minimization.is_a?(Hash) ? minimization["values_rewritten"] : nil
            },
            "note" => if minimized
                        "Minimality is relative to the recorded minimization candidate generators and replay oracle."
                      else
                        "No reverified minimization evidence is attached; this explanation does not claim the counterexample is minimal."
                      end
          },
          "initial_state" => states.first,
          "steps" => steps,
          "violating_state" => violating_state,
          "changed_business_attributes" => changed,
          "expected" => {
            "property" => @counterexample["property"], "violation" => violation,
            "source" => @model ? "declared_model" : "recorded_counterexample"
          },
          "observed" => observed,
          "replay" => replay.nil? ? nil : (replay.is_a?(Hash) ? replay.merge("evidence_kind" => "recorded_fixture", "live" => false) : replay),
          "note" => "Changed attributes are computed between the recorded pre-violation state and the first recorded violating state; inputs and replay status are shown above."
        }
      end

      def enabled_actions
        return [] unless @model

        Array(@model.fetch("transitions")).filter_map do |transition|
          next unless transition["from"] == @state_id

          environment = @world.merge(@model.fetch("constants", {}))
          next unless guard_true?(transition["guard"], environment)

          {
            "action" => transition["action"] || transition["id"],
            "transition" => transition["id"],
            "to" => transition["to"],
            "guard" => transition["guard"],
            "updates" => transition["updates"] || {},
            "fair" => transition["fair"]
          }
        end
      end

      # Minimal interactive loop for a terminal. It executes one command per
      # line and prints the same structured log entry as run_script, so a
      # recorded session can be replayed later.
      def repl(input: $stdin, output: $stdout)
        output.puts "Interactive spec simulator (#{@model ? 'declared model' : 'recorded trace'}). Type help or quit."
        loop do
          output.print "> "
          output.flush if output.respond_to?(:flush)
          line = input.gets
          break if line.nil?

          entry = run_script([line])["log"].first
          output.puts JSON.generate(entry)
          break if line.strip == "quit"
        end
      end

      private

      def step(count, command = count == 1 ? "step" : "step #{count}")
        return { "command" => command, "error" => "step replay requires a recorded trace; use 'do <action>' for a model" } if @model

        previous = @position
        @position = [@position + count, @states.length - 1].min
        invalidate_replay! if @position != previous
        { "command" => command, "state" => @states[@position] }
      end

      def back
        if @model
          previous = @history.length
          @history.pop if @history.length > 1
          restored = @history.last
          @state_id = restored.fetch("state")
          @world = restored.fetch("values")
          invalidate_replay! if @history.length != previous
          return { "command" => "back", "state" => current_values }
        end
        previous = @position
        @position = [@position - 1, 0].max
        invalidate_replay! if @position != previous
        { "command" => "back", "state" => @states[@position] }
      end

      def reset
        if @model
          @state_id = @model.fetch("initial")
          @world = @model_states.fetch(@state_id).fetch("values", {}).transform_keys(&:to_s)
          @history = [snapshot]
          invalidate_replay!
          return { "command" => "reset", "state" => current_values }
        end
        @position = 0
        invalidate_replay!
        { "command" => "reset", "state" => @states[@position] }
      end

      def diff_log
        if @model
          previous = @history.length > 1 ? @history[-2].fetch("values") : {}
          return { "command" => "diff", "position" => @history.length - 1, "changes" => changes(previous, @world) }
        end
        previous = @position.zero? ? {} : @states[@position - 1]
        { "command" => "diff", "position" => @position, "changes" => changes(previous, @states[@position]) }
      end

      def apply_action(action)
        return { "command" => "do #{action}", "error" => "no model supplied" } unless @model

        candidates = Array(@model.fetch("transitions")).select do |transition|
          transition["from"] == @state_id && [transition["id"], transition["action"]].compact.include?(action)
        end
        enabled = candidates.select do |transition|
          guard_true?(transition["guard"], @world.merge(@model.fetch("constants", {})))
        end
        if enabled.empty?
          return { "command" => "do #{action}", "error" => "action is not enabled in #{@state_id}",
                   "candidates" => candidates.map { |transition| transition["id"] } }
        end
        transition = enabled.first
        @world = apply_updates(@world, transition["updates"] || {}, @model.fetch("constants", {}))
        @state_id = transition.fetch("to")
        @history << snapshot
        invalidate_replay!
        { "command" => "do #{action}", "state" => current_values, "applied" => transition["id"],
          "alternatives" => enabled.drop(1).map { |row| row["id"] },
          "expected_behavior" => "declared_model", "observed_behavior" => "not_observed" }
      end

      def snapshot
        { "state" => @state_id, "values" => @world.dup }
      end

      def set_condition(field, value)
        return { "command" => "set #{field} #{value}", "error" => "no model supplied" } unless @model

        before = @world[field]
        @world[field] = parse_literal(value)
        @history << snapshot
        invalidate_replay!
        { "command" => "set #{field} #{value}", "state" => current_values,
          "condition_override" => { field => @world[field] },
          "condition_change" => { "field" => field, "before" => before, "after" => @world[field] },
          "replay_invalidated" => true,
          "expected_behavior" => "declared_model", "observed_behavior" => "not_observed" }
      end

      def parse_literal(value)
        JSON.parse(value)
      rescue JSON::ParserError
        value
      end

      def current_values
        return @states[@position] unless @model

        @model_states.fetch(@state_id).merge("id" => @state_id, "values" => @world.dup)
      end

      def guard_true?(guard, environment)
        return true if guard.nil? || guard.to_s.strip.empty? || guard == "true"

        SpecExpression.truthy?(SpecExpression.evaluate(guard, environment))
      rescue SpecExpression::ParseError, SpecExpression::EvaluationError
        false
      end

      def apply_updates(world, updates, constants)
        environment = world.merge(constants)
        evaluated = updates.to_h do |name, expression|
          value = expression.is_a?(String) ? SpecExpression.evaluate(expression, environment) : expression
          [name.to_s, value]
        end
        world.merge(evaluated)
      end

      def changes(previous, current)
        previous = previous || {}
        current = current || {}
        keys = (previous.keys + current.keys).uniq.sort
        keys.filter_map do |key|
          next if previous[key] == current[key]

          { "field" => key, "before" => previous[key], "after" => current[key] }
        end
      end

      def live_claim_error(claim)
        return nil unless claim.is_a?(Hash)

        if claim.key?("provenance") && claim["provenance"] != "live_rails_sqlite"
          return "live replay claim must declare provenance=live_rails_sqlite"
        end
        if claim.key?("evidence_kind") && claim["evidence_kind"] != "live_execution"
          return "live replay claim must declare evidence_kind=live_execution"
        end
        nil
      end

      def invalidate_replay!
        @epoch += 1
        @state_changed_since_claim = true if @live_claim
      end

      def replay_evidence(execute: false)
        return recorded_replay_evidence unless @live_claim

        if @live_claim_error
          return rejected_live_result(@live_claim_error)
        end
        if @state_changed_since_claim
          return stale_live_result
        end
        return cached_live_result || not_run_live_result unless execute

        result = ReplayEvidence.verify(
          @live_claim, root: @root, expected_trace_path: @trace_path,
          expected_actions: expected_replay_actions,
          expected_initial_state: expected_replay_initial_state,
          timeout_seconds: @timeout_seconds
        )
        @live_result = result
        @live_result_epoch = @epoch
        result
      end

      def cached_replay_evidence
        return recorded_replay_evidence unless @live_claim
        return rejected_live_result(@live_claim_error) if @live_claim_error
        return stale_live_result if @state_changed_since_claim

        cached_live_result || not_run_live_result
      end

      def cached_live_result
        return nil unless @live_claim
        return nil unless @live_result && @live_result_epoch == @epoch

        @live_result
      end

      def not_run_live_result
        {
          "status" => "not_run", "live" => false, "verified" => false, "executed" => false,
          "live_claimed" => true,
          "reason" => "the live replay claim has not been executed in this session"
        }
      end

      def stale_live_result
        {
          "status" => "stale", "live" => false, "verified" => false,
          "executed" => @live_result ? @live_result["executed"] : false,
          "live_claimed" => true,
          "previous_status" => @live_result ? @live_result["status"] : nil,
          "reason" => "the model state or selected operation sequence changed after the replay; the old replay is invalid until it is re-executed"
        }
      end

      def rejected_live_result(reason)
        {
          "status" => "rejected", "live" => false, "verified" => false, "executed" => false,
          "live_claimed" => true, "reason" => reason
        }
      end

      def recorded_replay_evidence
        replay = Array(@counterexample&.dig("replays")).last || @counterexample&.dig("replay")
        return nil if replay.nil?

        row = replay.is_a?(Hash) ? replay.dup : { "result" => replay }
        status = row["status"].to_s
        reproduced = %w[reproduced verified].include?(status)
        row.merge(
          "evidence_kind" => "recorded_fixture",
          "live" => false,
          "verified" => false,
          "executed" => false,
          "trust" => "recorded_fixture_not_live",
          "simulation_claim" => reproduced ? "recorded_reproduction" : "incomplete",
          "observed" => row["rails_result"] || row["observed"],
          "limitations" => ["Recorded fixture evidence is not a live Rails execution; it does not verify the current implementation."]
        )
      end

      def expected_replay_actions
        return nil if @trace_path
        return nil unless @trace.is_a?(Hash)

        actions = @trace["actions"]
        actions.is_a?(Array) ? actions : nil
      end

      def expected_replay_initial_state
        return nil unless @states && @states.first.is_a?(Hash)

        first = @states.first
        return nil unless first.key?("used") && first.key?("total")

        first
      end

      def simulation_scope
        live = cached_live_result
        live_ok = live && live["status"] == "verified"
        replay_status = if @live_claim
                          if @live_claim_error
                            "rejected"
                          elsif @state_changed_since_claim
                            "stale"
                          elsif live
                            live["status"]
                          else
                            "not_run"
                          end
                        elsif (recorded = recorded_replay_evidence)
                          recorded["status"].to_s == "reproduced" ? "recorded_fixture" : "recorded_#{recorded['status']}"
                        else
                          "not_run"
                        end
        mode = if live_ok
                 "live_rails_replay"
               elsif @model
                 "declared_transition_model"
               else
                 "recorded_trace_replay"
               end
        gaps = Array(@scope["gaps"]) + [
          "Simulation does not execute Rails callbacks, SQL isolation, jobs, or external services.",
          "A declared model or recorded trace is not implementation evidence until a trusted live replay verifies the same trace.",
          "Live replay verifies only the selected finite trace, commit, and digests; it is not a universal proof."
        ]
        gaps << "Observed implementation behavior is unavailable because the live replay is #{replay_status}." unless live_ok
        {
          "mode" => mode,
          "live_replay" => !!live_ok,
          "live_claimed" => !@live_claim.nil?,
          "replay_status" => replay_status,
          "replay_provenance" => live_ok ? "live_rails_sqlite" : "not_live",
          "expected_behavior" => if @model
                                   "declared_model"
                                 elsif live_ok
                                   "quint_itf"
                                 else
                                   "recorded_trace"
                                 end,
          "observed_behavior" => if live_ok
                                   "live_rails"
                                 elsif recorded_replay_evidence
                                   "recorded_fixture"
                                 else
                                   "not_observed"
                                 end,
          "implementation_link" => @scope["implementation_link"] || (live_ok ? "live_rails_execution" : "not_established"),
          "implementation_comparison" => live ? live["comparison"] : nil,
          "differences" => live ? Array(live.dig("comparison", "mismatches")) : [],
          "states_available" => @model ? @model_states.length : @states&.length.to_i,
          "transitions_available" => @model ? Array(@model.fetch("transitions")).length : 0,
          "gaps" => gaps,
          "unmodeled" => Array(@scope["gaps"]) + ["Unmodelled Rails callbacks, SQL isolation, jobs, and external services."]
        }
      end

      def simulation_status
        if @live_claim
          result = cached_replay_evidence
          return "ok" if result["status"] == "verified"
          return result["status"] if %w[stale rejected failed mismatch].include?(result["status"])

          return "incomplete"
        end
        recorded = recorded_replay_evidence
        if recorded && !%w[reproduced verified].include?(recorded["status"].to_s)
          return "incomplete"
        end

        "ok"
      end

      def evidence_level
        if @live_claim
          cached = cached_replay_evidence
          return cached["status"] == "verified" ? "live_rails" : "unverified_live_claim"
        end
        return "recorded_fixture" if recorded_replay_evidence
        return "model_only" if @model

        "recorded_trace"
      end

      def observed_summary
        live = cached_live_result
        if live && live["status"] == "verified"
          return {
            "source" => "live_rails", "status" => live["status"],
            "steps" => live["steps"], "comparison" => live["comparison"],
            "execution" => live["execution"]
          }
        end
        recorded = recorded_replay_evidence
        if recorded
          return {
            "source" => "recorded_fixture", "status" => recorded["status"],
            "live" => false, "result" => recorded["observed"]
          }
        end
        { "source" => "none", "status" => "not_run", "live" => false }
      end

      def expected_summary
        live = cached_live_result
        if live && live["status"] == "verified"
          return {
            "source" => live.dig("expected", "source") || "quint_itf",
            "initial_state" => live.dig("expected", "initial_state"),
            "actions" => live.dig("expected", "actions"),
            "state" => @model ? current_values : @states[@position],
            "enabled_actions" => enabled_actions
          }
        end
        {
          "source" => @model ? "declared_model" : "recorded_trace",
          "state" => @model ? current_values : @states[@position],
          "enabled_actions" => enabled_actions
        }
      end

      def value_hash(value)
        return value["values"] if value.is_a?(Hash) && value["values"].is_a?(Hash)

        value || {}
      end
    end

    # #43 Comprehension gate for the human study protocol. It refuses to treat
    # proof counts as a comprehension result and refuses an incomplete study.
    class ComprehensionGate
      MIN_PARTICIPANTS = 5
      ORDER_CONTROLS = %w[counterbalanced latin_square randomized_blocks].freeze
      REVIEW_KINDS = %w[task_based_walkthrough behavioral_walkthrough requirements_interview].freeze
      METRIC_DEFINITIONS = {
        "comprehension_accuracy" => "Correct answers to business-behaviour questions divided by questions answered.",
        "change_impact_prediction_accuracy" => "Correct predictions of which operations/invariants a change affects divided by predictions.",
        "median_comprehension_seconds" => "Median time to complete comprehension tasks.",
        "incident_diagnosis_accuracy" => "Correct root-cause identifications divided by incident-diagnosis tasks.",
        "median_incident_diagnosis_seconds" => "Median time to identify the root cause in an incident scenario."
      }.freeze

      def initialize(study, rule_evidence: nil)
        @study = study
        @rule_evidence = rule_evidence
      end

      def evaluate
        protocol = @study.fetch("protocol", {})
        groups = @study.fetch("groups", {})
        tasks = @study.fetch("tasks", [])
        problems = []
        problems << "protocol must randomize task order" unless protocol["randomized_order"] == true
        problems << "protocol must control order effects" unless ORDER_CONTROLS.include?(protocol["order_control"].to_s) || protocol["counterbalanced_order"] == true
        problems << "prior experience must be recorded" unless protocol["prior_experience_recorded"] == true
        problems << "prior experience must be balanced or adjusted" unless protocol["prior_experience_control"].to_s.strip != "" || protocol["prior_experience_balanced"] == true
        problems << "review procedure must be approved" unless protocol.dig("review_procedure", "approved") == true
        problems << "review procedure must be task-based, not a checklist" if protocol.dig("review_procedure", "checkbox_only") == true
        problems << "review procedure must name a nonempty review artifact" if protocol.dig("review_procedure", "artifact").to_s.strip.empty?
        problems << "review procedure must name a reviewer" if protocol.dig("review_procedure", "reviewer").to_s.strip.empty?
        problems << "review procedure kind is not accepted" unless REVIEW_KINDS.include?(protocol.dig("review_procedure", "kind").to_s)
        problems << "negative effects must be reported" unless protocol["negative_effects_reported"] == true
        problems << "protocol must forbid proof/line-count proxies" unless protocol["proxies_forbidden"] == true
        problems << "at least two groups are required" unless groups.length >= 2
        groups.each do |name, group|
          count = group.fetch("participants", 0)
          problems << "group #{name} needs at least #{MIN_PARTICIPANTS} participants" if count < MIN_PARTICIPANTS
        end
        participant_ids = groups.flat_map { |name, group| Array(group["participant_ids"]).map { |id| [id, name] } }
        participant_ids.group_by(&:first).each do |id, rows|
          problems << "participant #{id} appears in multiple groups" if rows.map(&:last).uniq.length > 1
        end
        problems << "tasks must be a nonempty array" unless tasks.is_a?(Array) && !tasks.empty?
        problems << "negative_effects must be an explicit array" unless @study["negative_effects"].is_a?(Array)
        problems << "limitations must be an explicit nonempty array" unless Array(@study["limitations"]).any?
        tasks.each do |task|
          groups.each_key do |group|
            answers = task.dig("answers", group)
            problems << "task #{task['id']} has no answers for #{group}" unless answers.is_a?(Array) && !answers.empty?
            durations = task.dig("durations_seconds", group)
            problems << "task #{task['id']} has no durations for #{group}" unless durations.is_a?(Array) && !durations.empty?
          end
          problems << "task #{task['id']} uses a forbidden proof/line-count proxy" if forbidden_proxy?(task)
        end
        problems << "incident-diagnosis metric is missing" if tasks.none? { |task| task["incident_diagnosis_seconds"].is_a?(Hash) || task["incident_answers"].is_a?(Hash) }
        metrics = groups.to_h do |name, _group|
          answers = tasks.flat_map { |task| Array(task.dig("answers", name)) }
          durations = tasks.flat_map { |task| Array(task.dig("durations_seconds", name)) }
          predictions = tasks.flat_map { |task| Array(task.dig("impact_predictions", name)) }
          incident_answers = tasks.flat_map { |task| Array(task.dig("incident_answers", name)) }
          incident_durations = tasks.flat_map { |task| Array(task.dig("incident_diagnosis_seconds", name)) }
          correct = answers.count { |answer| answer == true }
          [name, {
            "participants" => groups.fetch(name).fetch("participants", 0),
            "answers" => answers.length,
            "comprehension_accuracy" => answers.empty? ? nil : (correct.to_f / answers.length).round(4),
            "median_comprehension_seconds" => median(durations),
            "change_impact_prediction_accuracy" => predictions.empty? ? nil : (predictions.count { |value| value == true }.to_f / predictions.length).round(4),
            "incident_diagnosis_accuracy" => incident_answers.empty? ? nil : (incident_answers.count { |value| value == true }.to_f / incident_answers.length).round(4),
            "median_incident_diagnosis_seconds" => median(incident_durations)
          }]
        end
        comparable = metrics.values.all? do |metric|
          metric.fetch("comprehension_accuracy") && metric.fetch("change_impact_prediction_accuracy") &&
            metric.fetch("incident_diagnosis_accuracy") && metric.fetch("median_comprehension_seconds") &&
            metric.fetch("median_incident_diagnosis_seconds")
        end
        rule_report = evaluate_rule_evidence(tasks)
        problems.concat(rule_report.fetch("problems"))
        {
          "schema_version" => 1,
          "kind" => "rails_formal_comprehension_gate",
          "status" => if problems.empty? && comparable
            "ready_for_analysis"
          else
            "insufficient_evidence"
          end,
          "problems" => problems,
          "metric_definitions" => METRIC_DEFINITIONS,
          "metrics" => metrics,
          "comparison" => comparable ? compare(metrics) : nil,
          "negative_effects" => Array(@study["negative_effects"]),
          "limitations" => Array(@study["limitations"]),
          "claims_allowed" => comparable && problems.empty? ? ["descriptive comparison only", "no statistical significance claim"] : ["no comprehension claim"],
          "rules" => [
            "Proof count or specification length is never used as a comprehension metric.",
            "A result is reported as descriptive unless the protocol provides a controlled comparison.",
            "Negative or null effects are retained, not filtered.",
            "A checklist-only review is rejected; the review must be task-based and produce an inspectable artifact."
          ],
          "limitations_report" => [
            "This gate validates a study design; it cannot manufacture human participants or external approval.",
            "Small samples are reported as insufficient rather than significant.",
            "The study remains external evidence for the comprehension claim.",
            "The gate cannot detect all demand characteristics or researcher bias."
          ],
          "rule_evidence" => rule_report.fetch("report")
        }
      end

      private

      def evaluate_rule_evidence(tasks)
        problems = []
        if @rule_evidence.nil? || ( @rule_evidence.is_a?(Array) && @rule_evidence.empty? )
          return {
            "problems" => problems,
            "report" => {
              "status" => "not_supplied",
              "views" => [],
              "task_bindings" => [],
              "issue_links" => %w[#43 #198 #41],
              "note" => "Rule evidence views are optional for #43; when supplied, only valid rule_evidence_query results are accepted."
            }
          }
        end
        queries = @rule_evidence.is_a?(Array) ? @rule_evidence : [@rule_evidence]
        views = queries.map do |query|
          unless query.is_a?(Hash) && query["kind"] == "rails_formal_rule_evidence_query" && query["schema_version"] == 1
            problems << "rule evidence query has an unexpected kind or schema_version"
            next nil
          end
          rule_id = query.dig("rule", "id") || query.dig("rule_resolution", "input").to_s
          status = query["status"].to_s
          problems << "rule evidence #{rule_id} status is #{status.inspect}, not valid" unless status == "valid"
          {
            "rule_id" => rule_id,
            "query_status" => status,
            "graph_status" => query["graph_status"],
            "graph_digest" => query["graph_digest"],
            "rule_resolution" => query["rule_resolution"],
            "approved_information" => Array(query.dig("rationale", "approved_information")),
            "inferred_hypotheses" => Array(query.dig("rationale", "inferred_hypotheses")),
            "supporting_node_ids" => Array(query.dig("rationale", "supporting_node_ids")),
            "unproven_link_count" => query.dig("summary", "unproven_link_count").to_i,
            "change_impact" => query["change_impact"],
            "related_issues" => Array(query["related_issues"]),
            "view" => query
          }
        end.compact
        task_bindings = tasks.map do |task|
          ids = Array(task["rule_ids"] || task["rule_id"]).map(&:to_s)
          matched = views.select do |view|
            view_id = view.fetch("rule_id").to_s
            local = view_id.split(":", 2).last
            !ids.empty? && (ids.include?(view_id) || ids.include?(local))
          end
          {
            "task_id" => task["id"],
            "rule_ids" => ids,
            "matched_rule_ids" => matched.map { |view| view.fetch("rule_id") },
            "has_rule_evidence" => !matched.empty?
          }
        end
        {
          "problems" => problems,
          "report" => {
            "status" => problems.empty? ? "valid" : "invalid",
            "views" => views,
            "task_bindings" => task_bindings,
            "issue_links" => %w[#43 #198 #41],
            "note" => "Rule evidence views expose approved information separately from hypotheses and declared-only links; they do not turn a study into human evidence or prove business semantics."
          }
        }
      end

      def forbidden_proxy?(task)
        forbidden = %w[proof_count line_count loc theorem_count]
        task.keys.any? { |key| forbidden.any? { |name| key.to_s.include?(name) } } ||
          task.fetch("metrics", {}).keys.any? { |key| forbidden.any? { |name| key.to_s.include?(name) } }
      end

      def median(values)
        return nil if values.empty?

        sorted = values.sort
        middle = sorted.length / 2
        sorted.length.odd? ? sorted[middle] : ((sorted[middle - 1] + sorted[middle]) / 2.0).round(3)
      end

      def compare(metrics)
        names = metrics.keys
        return nil unless names.length == 2

        left, right = names
        {
          "groups" => [left, right],
          "deltas" => {
            "comprehension_accuracy" => (metrics[right]["comprehension_accuracy"] - metrics[left]["comprehension_accuracy"]).round(4),
            "change_impact_prediction_accuracy" => (metrics[right]["change_impact_prediction_accuracy"] - metrics[left]["change_impact_prediction_accuracy"]).round(4),
            "incident_diagnosis_accuracy" => (metrics[right]["incident_diagnosis_accuracy"] - metrics[left]["incident_diagnosis_accuracy"]).round(4),
            "median_comprehension_seconds" => (metrics[right]["median_comprehension_seconds"].to_f - metrics[left]["median_comprehension_seconds"].to_f).round(3),
            "median_incident_diagnosis_seconds" => (metrics[right]["median_incident_diagnosis_seconds"].to_f - metrics[left]["median_incident_diagnosis_seconds"].to_f).round(3)
          },
          "negative_effects" => Array(@study["negative_effects"]),
          "order_control" => @study.dig("protocol", "order_control") || "counterbalanced_order",
          "interpretation" => "descriptive delta only; no significance claim is made"
        }
      end
    end
  end
end

require_relative "spec_views_render"
