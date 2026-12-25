# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module SpecViews
    # Issue #39 RF39.W3: treat the emitted Specification Map JSON as the single
    # canonical source and render Markdown, Mermaid diagrams, and a source-linked
    # human Q&A sheet exclusively from that JSON. No source model or Quint file
    # is re-read here, so a rendered artifact cannot silently diverge from the
    # JSON that was reviewed and digested.
    class SpecificationMapRenderer
      MAP_KIND = "rails_formal_specification_map"
      RENDER_KIND = "rails_formal_specification_render"
      QA_KIND = "rails_formal_specification_qa"
      RELATED_ISSUES = %w[#198 #43 #39].freeze
      REQUIRED_KEYS = %w[
        schema_version kind workflow source concepts operations states initial_states
        transitions permission_matrix rule_links validation verification assurance boundaries
      ].freeze

      attr_reader :data, :issues

      def initialize(document, input_sha256: nil)
        raise InvalidModel, "canonical specification map JSON must be an object" unless document.is_a?(Hash)

        @data = document
        @input_sha256 = input_sha256
        @issues = []
        validate!
      end

      def valid?
        @issues.empty?
      end

      def canonical_json
        JSON.generate(@data)
      end

      def canonical_sha256
        @canonical_sha256 ||= Digest::SHA256.hexdigest(canonical_json)
      end

      def source_document_sha256
        @input_sha256 || canonical_sha256
      end

      def to_markdown
        data = @data
        projected = data["quint_state_model"]
        init_labels = Array(data["initial_states"])
        init_labels = ["unknown"] if init_labels.empty?
        lines = [
          "# Specification Map: #{data.fetch('workflow')}",
          "",
          "Source: `#{data.fetch('source')}`",
          "",
          "Canonical JSON: `#{data.fetch('kind')}` schema v#{data.fetch('schema_version')} sha256 `#{source_document_sha256}`",
          "",
          "Related issues: #{RELATED_ISSUES.join(', ')} (human questions with sources)",
          "",
          "## Basis and assurance scope",
          "",
          "- Model source: `#{data['source_kind']}`",
          "- Model source digest: #{data['source_sha256'] ? "`#{data['source_sha256']}`" : 'not declared'}",
          "- Quint/IR source: #{data.dig('quint', 'path') ? "`#{data.dig('quint', 'path')}` (sha256 `#{data.dig('quint', 'sha256')[0, 12]}...`)" : 'none supplied'}",
          "- Permission IR source: #{data.dig('permission_matrix', 'basis', 'path') ? "`#{data.dig('permission_matrix', 'basis', 'path')}` (declared sha256 `#{data.dig('permission_matrix', 'basis', 'sha256')}`)" : 'not supplied'}",
          "- Exploration completeness: `#{projected ? projected.fetch('completeness') : 'curated_only'}`",
          "- Unverified requirements: #{data.dig('verification', 'unverified_requirements').length}",
          "- Validation status: `#{data.dig('validation', 'status')}`",
          "- Unmodelled areas: #{data.fetch('boundaries').join(' ')}",
          ""
        ]
        if @issues.any?
          lines << "Renderer issues (cannot be treated as a complete map):"
          lines << ""
          @issues.each { |issue| lines << "- #{issue}" }
          lines << ""
        end
        lines.concat([
          "## Concepts",
          "",
          "| Concept | Kind | Basis | Verification | Description |",
          "|---|---|---|---|---|"
        ])
        data.fetch("concepts").each do |concept|
          lines << "| #{concept.fetch('id')} | #{concept.fetch('kind')} | #{concept['basis']} | #{concept['verification_status']} | #{concept.fetch('description')} |"
        end
        lines.concat(["", "## State transitions", "", "```mermaid", "stateDiagram-v2"])
        init_labels.each do |initial_label|
          lines << "  [*] --> #{initial_label}"
        end
        data.fetch("transitions").each do |transition|
          modality = transition["modality"] ? " (#{transition['modality']})" : ""
          label = "#{transition.fetch('operation')}#{modality} [#{transition.fetch('guard')}]"
          lines << "  #{transition.fetch('from')} --> #{transition.fetch('to')}: #{label}"
        end
        anchor_state = init_labels.first
        if data.dig("quint", "actions")
          data.dig("quint", "actions").each do |action|
            action.fetch("branches").each_with_index do |branch, index|
              next if branch.fetch("guard") == "true" && branch.fetch("updates").empty?

              lines << "  note right of #{anchor_state}: quint #{action.fetch('id')}[#{index}] guard #{branch.fetch('guard')}"
            end
          end
        end
        lines.concat(["```", "", "## Permission matrix", "",
                      "Outcomes are separated into allowed/denied/conditional/unknown over the sampled input domain.", ""])
        matrix = data.fetch("permission_matrix")
        lines << "- Source: `#{matrix.dig('basis', 'path') || matrix['source']}`"
        if matrix.dig("basis", "sha256")
          lines << "- Declared source sha256: `#{matrix.dig('basis', 'sha256')}`"
        end
        lines << "- Consistency: `#{matrix['consistency_status']}` (scope: `#{matrix['domain_scope']}`, general guarantee: `#{matrix['general_guarantee']}`)"
        lines << "- Conditions are rendered from the typed authorization IR; outcomes are observations on the supplied finite domain, not proofs."
        lines << ""
        matrix_actions = Array(matrix["actions"])
        if matrix_actions.empty?
          lines.concat(["| Actor | Conditions |", "|---|---|"])
          Array(matrix["rows"]).each do |row|
            lines << "| #{row.fetch('actor')} | #{row['conditions'].inspect} |"
          end
        else
          header = ["Actor", *matrix_actions.map(&:to_s), "Conditions"]
          lines << "| #{header.join(' | ')} |"
          lines << "| #{header.map { '---' }.join(' | ')} |"
          Array(matrix["rows"]).each do |row|
            action_cells = matrix_actions.map { |action| cell(row, action) }
            conditions = matrix_actions.map do |action|
              "#{action}: #{row.dig('conditions', action)}"
            end.join("<br>")
            lines << "| #{row.fetch('actor')} | #{action_cells.join(' | ')} | #{conditions} |"
          end
        end
        lines.concat(["", "## Route coverage", "",
                      "- Status: `#{data.dig('route_coverage', 'status')}`",
                      "- Unmodeled routes: #{Array(data.dig('route_coverage', 'unmodeled_routes')).empty? ? 'none on supplied inventory' : Array(data.dig('route_coverage', 'unmodeled_routes')).map { |route| "`#{route['endpoint']}`" }.join(', ')}",
                      ""])
        lines.concat(["## Governance", "",
                      "- Registry status: `#{data.dig('governance', 'status')}`",
                      "- Unapproved normative requirements: #{Array(data.dig('governance', 'unapproved_normative')).empty? ? 'none' : Array(data.dig('governance', 'unapproved_normative')).join(', ')}",
                      ""])
        lines.concat(["## Validation findings", ""])
        findings = Array(data.dig("validation", "findings"))
        if findings.empty?
          lines << "- No declared negative finding was detected on the supplied inputs."
        else
          findings.each do |finding|
            lines << "- `#{finding.fetch('kind')}` #{finding.fetch('id')}: #{finding['detail']}"
          end
        end
        lines.concat(["", "## Invariants and properties", "", "| Invariant | Quint expression | Property | Status | Basis |", "|---|---|---|---|---|"])
        data.fetch("invariants").each do |invariant|
          property = data.fetch("properties").find { |item| item.fetch("id") == invariant.fetch("id") }
          lines << "| #{invariant.fetch('id')} | `#{invariant['quint_expression']}` | #{property ? property.fetch('id') : 'unmapped'} | #{property ? property.fetch('verification_status') : 'not_in_plan'} | #{invariant['basis']} |"
        end
        lines.concat([
          "", "## Rule links: source, tests, and proofs", "",
          "Linked files and declared command results are review pointers, not verification. A rule is marked `verified_with_evidence` only when bound verified evidence is supplied; missing files, name-only matches, and self-declared plan statuses remain unverified.", "",
          "| Rule | Kind | Status | Source | Tests | Proofs | Scope / unverified boundary |",
          "|---|---|---|---|---|---|---|"
        ])
        data.fetch("rule_links").each do |rule|
          scope = rule.fetch("scope")
          scope_text = if rule["verified"]
                         "verified_with_evidence"
                       elsif rule["target_property"]
                         "unverified_plan_property; required methods: #{Array(scope['required_methods']).join(', ')}"
                       else
                         "no verification-plan property bound; not verified"
                       end
          lines << "| #{rule.fetch('id')} | #{rule.fetch('kind')} | #{rule.fetch('verification_status')} | " \
                   "#{format_rule_links(rule.fetch('source_links'))} | #{format_rule_links(rule.fetch('test_links'))} | " \
                   "#{format_rule_links(rule.fetch('proof_links'))} | #{scope_text} #{rule.fetch('unmodeled_areas').join(' ')} |"
        end
        qa = qa_document
        lines.concat([
          "", "## Human Q&A (permissions and transitions)", "",
          "Every answer below is derived from this canonical JSON and carries a source path/digest and the scope of the observation. Use `tools/spec_views.rb render --qa ...` or `tools/spec_views.rb query` to read the generated Q&A JSON/Markdown.",
          "",
          "- Permission questions: #{qa.fetch('permission_questions').length}",
          "- Transition questions: #{qa.fetch('transition_questions').length}",
          "- Related issues: #{RELATED_ISSUES.join(', ')}",
          ""
        ])
        lines.concat(["## Evidence and revision binding", "",
                      "| Item | Path | Digest / revision | Status |",
                      "|---|---|---|---|"])
        lines << "| canonical_json | #{data['workflow']} | `#{canonical_sha256}` | canonical_source_of_rendered_views |"
        if data.dig("quint", "path")
          lines << "| quint_ir | #{data.dig('quint', 'path')} | `#{data.dig('quint', 'sha256')}` | parse=#{data.dig('quint', 'parse_status')} |"
        end
        if matrix.dig("basis", "path")
          lines << "| authorization_ir | #{matrix.dig('basis', 'path')} | `#{matrix.dig('basis', 'sha256')}` | consistency=#{matrix['consistency_status']} |"
        end
        data.fetch("rule_links").each do |rule|
          Array(rule["source_links"]).each do |link|
            lines << "| rule:#{rule['id']} | #{link['path']} | `#{link['sha256'] || 'missing'}` | #{link['integrity_status']} |"
          end
        end
        lines.concat(["", "## Boundaries", ""])
        data.fetch("boundaries").each { |boundary| lines << "- #{boundary}" }
        lines << ""
        lines.join("\n")
      end

      def state_diagram
        data = @data
        projected = data["quint_state_model"]
        init_labels = Array(data["initial_states"])
        init_labels = ["unknown"] if init_labels.empty?
        lines = ["stateDiagram-v2", "  %% Generated from canonical specification map JSON sha256 #{canonical_sha256}"]
        init_labels.uniq.each { |label| lines << "  [*] --> #{label}" }
        Array(data["transitions"]).each do |transition|
          modality = transition["modality"] ? " (#{transition['modality']})" : ""
          label = "#{transition.fetch('operation')}#{modality} [#{transition.fetch('guard')}]"
          lines << "  #{transition.fetch('from')} --> #{transition.fetch('to')}: #{label}"
        end
        if Array(data["transitions"]).empty?
          lines << "  note right of #{init_labels.first}: no transitions declared"
        end
        if projected
          lines << "  note right of #{init_labels.first}: completeness=#{projected['completeness']} concrete_states=#{projected['concrete_state_count']}"
          if projected["truncated"]
            lines << "  note right of #{init_labels.first}: TRUNCATED #{projected['truncation_reason']}"
          end
          %w[out_of_domain_transitions unsupported_actions unsupported_guards overlapping_labels unclassified_states].each do |key|
            count = Array(projected[key]).length
            lines << "  note right of #{init_labels.first}: #{key}=#{count} (exploration incomplete)" if count.positive?
          end
          Array(data["transitions"]).each do |transition|
            if transition["witness_count"].to_i <= 0 || !transition["from_concrete"].is_a?(Hash)
              lines << "  note right of #{transition['from']}: edge #{transition['operation']} lacks concrete witness"
            end
          end
        else
          lines << "  note right of #{init_labels.first}: curated_only; transitions are model declarations, not Quint projections"
        end
        lines.join("\n")
      end

      def permission_diagram
        matrix = @data.fetch("permission_matrix")
        rows = Array(matrix["rows"])
        actions = Array(matrix["actions"])
        lines = ["flowchart LR", "  %% permission_matrix generated from canonical specification map JSON sha256 #{canonical_sha256}"]
        lines << "  subgraph Actors"
        rows.each_with_index do |row, index|
          lines << "    actor#{index}[\"#{escape_mermaid_label(row.fetch('actor'))}\"]"
        end
        lines << "  end"
        lines << "  subgraph Actions"
        actions.each_with_index do |action, index|
          lines << "    action#{index}[\"#{escape_mermaid_label(action)}\"]"
        end
        lines << "  end"
        rows.each_with_index do |row, actor_index|
          actions.each_with_index do |action, action_index|
            outcome = row["outcomes"].is_a?(Hash) ? row["outcomes"][action] : nil
            outcome ||= row.fetch("actions")[action] ? "allowed" : "denied"
            lines << "  actor#{actor_index} -->|#{outcome}| action#{action_index}"
          end
        end
        source_path = matrix.dig("basis", "path") || matrix["source"]
        source_hash = matrix.dig("basis", "sha256")
        lines << "  info[\"Source: #{escape_mermaid_label(source_path)} | declared sha256: #{escape_mermaid_label(source_hash)} | consistency: #{escape_mermaid_label(matrix['consistency_status'])} | scope: #{escape_mermaid_label(matrix['domain_scope'])} | general_guarantee: #{matrix['general_guarantee']}\"]"
        lines << "  classDef allowed fill:#d9f2d9,stroke:#2d6a2d"
        lines << "  classDef denied fill:#f8d7da,stroke:#842029"
        lines << "  classDef conditional fill:#fff3cd,stroke:#997404"
        lines << "  classDef unknown fill:#e2e3e5,stroke:#41464b"
        lines.join("\n")
      end

      def qa_document
        @qa_document ||= build_qa_document
      end

      def qa_markdown
        qa = qa_document
        lines = [
          "# Specification Q&A: #{qa.dig('source_document', 'workflow')}",
          "",
          "Canonical JSON source: `#{qa.dig('source_document', 'workflow')}` (#{qa.dig('source_document', 'kind')} schema v#{qa.dig('source_document', 'schema_version')}) sha256 `#{qa.dig('source_document', 'sha256')}`",
          "",
          "Related issues: #{qa.fetch('related_issues').join(', ')}",
          "",
          "Answers are observations from the canonical JSON and the declared finite domains/witnesses; they are not whole-system proofs. Every row includes its source path and digest.",
          "",
          "## Permission questions",
          "",
          "| ID | Question | Answer | Condition | Source | Scope |",
          "|---|---|---|---|---|---|",
        ]
        qa.fetch("permission_questions").each do |entry|
          source = entry.fetch("source")
          scope = entry.fetch("scope")
          lines << "| #{entry.fetch('id')} | #{entry.fetch('question')} | #{entry.fetch('answer')} | #{entry['condition']} | `#{source['path']}` sha256 `#{source['declared_sha256']}` (#{source['digest_status']}) | #{scope['domain_scope']}; general_guarantee=#{scope['general_guarantee']}; #{scope['verification_status']} |"
        end
        lines.concat([
          "",
          "## Transition questions",
          "",
          "| ID | Question | Answer | Modality | Witness (before -> after) | Guard | Source | Scope |",
          "|---|---|---|---|---|---|---|---|"
        ])
        qa.fetch("transition_questions").each do |entry|
          source = entry.fetch("source")
          witness = entry["witness"]
          witness_text = witness ? "#{witness['from_concrete'].inspect} -> #{witness['to_concrete'].inspect} via #{witness['action']}[#{witness['branch']}]" : "none"
          lines << "| #{entry.fetch('id')} | #{entry.fetch('question')} | #{entry.fetch('answer')} | #{entry['modality'] || 'n/a'} | #{witness_text} | #{entry['guard']} | `#{source['path']}` sha256 `#{source['sha256'] || 'missing'}` | #{entry.dig('scope', 'exploration_completeness') || entry.dig('scope', 'note')} |"
        end
        lines.concat(["", "## Limits and unverified areas", ""])
        qa.fetch("limitations").each { |limit| lines << "- #{limit}" }
        lines << ""
        lines.join("\n")
      end

      def answer_question(id)
        qa = qa_document
        entry = (qa.fetch("permission_questions") + qa.fetch("transition_questions")).find { |row| row["id"] == id.to_s }
        if entry
          {
            "schema_version" => 1,
            "kind" => "rails_formal_specification_answer",
            "status" => answer_is_unknown?(entry) ? "unknown" : "found",
            "source_document_sha256" => qa.dig("source_document", "sha256"),
            "question" => entry,
            "related_issues" => qa.fetch("related_issues")
          }
        else
          {
            "schema_version" => 1,
            "kind" => "rails_formal_specification_answer",
            "status" => "not_found",
            "source_document_sha256" => qa.dig("source_document", "sha256"),
            "question_id" => id.to_s,
            "related_issues" => qa.fetch("related_issues"),
            "available_ids" => (qa.fetch("permission_questions") + qa.fetch("transition_questions")).map { |row| row.fetch("id") }
          }
        end
      end

      def render_report(markdown: nil, state_diagram: nil, permission_diagram: nil, qa_json: nil, qa_markdown: nil)
        outputs = {}
        outputs["markdown"] = digest_entry(markdown, markdown) if markdown
        outputs["state_diagram"] = digest_entry(state_diagram, state_diagram) if state_diagram
        outputs["permission_diagram"] = digest_entry(permission_diagram, permission_diagram) if permission_diagram
        outputs["qa_json"] = digest_entry(qa_json, JSON.pretty_generate(qa_document) + "\n") if qa_json
        outputs["qa_markdown"] = digest_entry(qa_markdown, qa_markdown) if qa_markdown
        qa = qa_document
        {
          "schema_version" => 1,
          "kind" => RENDER_KIND,
          "status" => valid? ? "rendered" : "invalid",
          "issues" => @issues,
          "input" => {
            "kind" => @data.fetch("kind"),
            "schema_version" => @data.fetch("schema_version"),
            "canonical_sha256" => canonical_sha256,
            "input_sha256" => source_document_sha256
          },
          "outputs" => outputs,
          "domains" => {
            "permission_actions" => Array(@data.dig("permission_matrix", "actions")).length,
            "permission_rows" => Array(@data.dig("permission_matrix", "rows")).length,
            "permission_questions" => qa.fetch("permission_questions").length,
            "transition_questions" => qa.fetch("transition_questions").length,
            "permission_outcome_counts" => qa.fetch("summary").fetch("permission_outcome_counts"),
            "transition_answer_counts" => qa.fetch("summary").fetch("transition_answer_counts")
          },
          "related_issues" => RELATED_ISSUES,
          "limitations" => [
            "Rendering is a deterministic projection of the canonical JSON; it does not re-read model sources or prove semantic equivalence with them.",
            "Permission answers are finite-domain observations and transition answers are witness-backed projections; neither is a whole-system proof.",
            "Unknown or unverified answers remain labelled and are never promoted by rendering."
          ]
        }
      end

      private

      def validate!
        REQUIRED_KEYS.each do |key|
          raise InvalidModel, "canonical specification map is missing #{key}" unless @data.key?(key)
        end
        raise InvalidModel, "unsupported specification map schema_version" unless @data["schema_version"] == 1
        raise InvalidModel, "unexpected specification map kind #{@data['kind'].inspect}" unless @data["kind"] == MAP_KIND

        %w[concepts operations states initial_states transitions rule_links boundaries].each do |key|
          raise InvalidModel, "canonical specification map #{key} must be an Array" unless @data[key].is_a?(Array)
        end
        %w[permission_matrix validation verification assurance].each do |key|
          raise InvalidModel, "canonical specification map #{key} must be an Object" unless @data[key].is_a?(Hash)
        end
        matrix = @data["permission_matrix"]
        raise InvalidModel, "permission_matrix.rows must be an Array" unless matrix["rows"].is_a?(Array)
        raise InvalidModel, "permission_matrix.actions must be an Array" unless matrix["actions"].is_a?(Array)
        if matrix["rows"].empty? || matrix["actions"].empty?
          @issues << "permission_matrix domain is empty (rows=#{matrix['rows'].length}, actions=#{matrix['actions'].length}); permission answers cannot be claimed"
        end
        if matrix["general_guarantee"] == true
          @issues << "permission_matrix claims general_guarantee=true; only finite sampled-domain observations are permitted"
        end
        Array(matrix["rows"]).each_with_index do |row, index|
          @issues << "permission_matrix row #{index} is missing actor" unless row.is_a?(Hash) && row["actor"].is_a?(String) && !row["actor"].empty?
          @issues << "permission_matrix row #{index} is missing outcomes" unless row.is_a?(Hash) && (row["outcomes"].is_a?(Hash) || row["actions"].is_a?(Hash))
        end
        Array(@data["validation"]["findings"]).each do |finding|
          next unless finding.is_a?(Hash) && finding["kind"] && %w[missing_transition invalid_source_link unmodeled_route unapproved_normative permission_mismatch].include?(finding["kind"])
          # Negative findings are carried through as limitations, not render failures.
        end
      end

      def build_qa_document
        matrix = @data.fetch("permission_matrix")
        actions = Array(matrix["actions"])
        rows = Array(matrix["rows"])
        source_path = matrix.dig("basis", "path") || matrix["source"] || @data["source"]
        declared_sha = matrix.dig("basis", "sha256")
        permission_questions = rows.flat_map do |row|
          actor = row.fetch("actor")
          actions.map do |action|
            outcome = row["outcomes"].is_a?(Hash) ? row["outcomes"][action] : nil
            if outcome.nil? && row["actions"].is_a?(Hash) && row["actions"].key?(action)
              outcome = row["actions"][action] ? "allowed" : "denied"
            end
            outcome = "unknown" if outcome.nil? || outcome.to_s.strip.empty?
            {
              "id" => "permission:#{actor}:#{action}",
              "kind" => "permission",
              "question" => "Can actor #{actor} perform #{action}?",
              "actor" => actor,
              "action" => action,
              "answer" => outcome.to_s,
              "condition" => row.dig("conditions", action),
              "source" => {
                "role" => "typed_authorization_ir",
                "path" => source_path,
                "declared_sha256" => declared_sha,
                "digest_status" => declared_sha ? "declared_by_typed_ir_not_rehashed_by_renderer" : "missing_declared_digest",
                "consistency_status" => matrix["consistency_status"]
              },
              "scope" => {
                "domain_scope" => matrix["domain_scope"] || "unknown_domain",
                "general_guarantee" => matrix["general_guarantee"] == true,
                "tested_not_proved" => matrix.dig("basis", "tested_not_proved") == true,
                "verification_status" => outcome.to_s == "unknown" ? "unknown_not_verified" : "finite_domain_observation_not_proof",
                "note" => matrix["scope"]
              },
              "issue_links" => RELATED_ISSUES
            }
          end
        end

        projected = @data["quint_state_model"]
        transitions = Array(@data["transitions"])
        curated = Array(@data["curated_transitions"])
        transition_questions = transitions.map do |transition|
          transition_question(transition, projected)
        end
        # Include curated transitions that were not matched by the projected
        # exploration as explicit unverified questions so missing edges are not
        # silently hidden from a human answer sheet.
        if projected
          curated.each do |row|
            matched = transition_questions.any? do |question|
              question["from"] == row["from"] && question["to"] == row["to"] && question["operation"] == row["operation"]
            end
            next if matched
            next unless row["verification_status"].to_s != "quint_transition_matched"

            transition_questions << curated_transition_question(row)
          end
        end

        permission_counts = Hash.new(0)
        permission_questions.each { |entry| permission_counts[entry["answer"]] += 1 }
        transition_counts = Hash.new(0)
        transition_questions.each { |entry| transition_counts[entry["answer"]] += 1 }
        {
          "schema_version" => 1,
          "kind" => QA_KIND,
          "source_document" => {
            "kind" => @data.fetch("kind"),
            "schema_version" => @data.fetch("schema_version"),
            "workflow" => @data.fetch("workflow"),
            "path_source" => @data.fetch("source"),
            "sha256" => canonical_sha256
          },
          "related_issues" => RELATED_ISSUES,
          "generated_from" => "canonical specification map JSON only; source model/Quint files are not re-read",
          "permission_questions" => permission_questions,
          "transition_questions" => transition_questions,
          "summary" => {
            "permission_question_count" => permission_questions.length,
            "permission_outcome_counts" => permission_counts,
            "transition_question_count" => transition_questions.length,
            "transition_answer_counts" => transition_counts,
            "unknown_permission_answers" => permission_questions.count { |entry| entry["answer"] == "unknown" },
            "unverified_transition_answers" => transition_questions.count { |entry| entry["answer"] != "may_reach" && entry["answer"] != "must_reach" }
          },
          "limitations" => [
            "Answers are derived from the canonical JSON only and inherit its finite-domain, witness, and validation scope.",
            "Permission answers are observations on the finite typed-IR domain; they do not prove controller wiring or general domain behavior.",
            "Transition answers carry concrete witnesses and source digests from the JSON; curated-only or incomplete edges are explicitly labelled unverified.",
            "Issue links (#198/#43) point to the consuming workflow; they do not by themselves verify any answer."
          ]
        }
      end

      def transition_question(transition, projected)
        from = transition.fetch("from")
        to = transition.fetch("to")
        operation = transition.fetch("operation")
        id = "transition:#{from}->#{to}:#{operation}"
        if projected
          witness = if transition["witnesses"].is_a?(Array) && !transition["witnesses"].empty?
                      transition["witnesses"].first
                    elsif transition["from_concrete"].is_a?(Hash) && transition["to_concrete"].is_a?(Hash)
                      {
                        "from_concrete" => transition["from_concrete"],
                        "to_concrete" => transition["to_concrete"],
                        "action" => transition["action"] || operation,
                        "branch" => transition["branch"],
                        "guard" => transition["guard"],
                        "guard_bindings" => transition["guard_bindings"],
                        "updates" => transition["updates"],
                        "source_sha256" => transition["source_sha256"]
                      }
                    end
          answer = if witness && transition["modality"] == "must"
                     "must_reach"
                   elsif witness
                     "may_reach"
                   else
                     "unknown_missing_witness"
                   end
          source_path = @data.dig("quint", "path") || transition["source_path"] || @data["source"]
          source_sha = transition["source_sha256"] || transition["quint_source_sha256"] || @data.dig("quint", "sha256")
          {
            "id" => id,
            "kind" => "transition",
            "question" => "From state #{from}, can operation #{operation} reach state #{to}?",
            "from" => from,
            "to" => to,
            "operation" => operation,
            "answer" => answer,
            "modality" => transition["modality"],
            "conditional" => transition["conditional"],
            "self_loop" => transition["self_loop"],
            "stutter_only" => transition["stutter_only"],
            "guard" => transition["guard"],
            "updates" => transition["updates"],
            "witness_count" => transition["witness_count"] || Array(transition["witnesses"]).length,
            "witness" => witness,
            "source" => {
              "role" => "quint_projection",
              "path" => source_path,
              "sha256" => source_sha,
              "digest_status" => source_sha ? "declared_by_canonical_map" : "missing_source_digest"
            },
            "scope" => {
              "exploration_completeness" => projected["completeness"],
              "truncated" => projected["truncated"] == true,
              "concrete_state_count" => projected["concrete_state_count"],
              "verification_status" => "finite_concrete_exploration_not_proof",
              "note" => projected["note"]
            },
            "issue_links" => RELATED_ISSUES
          }
        else
          curated_transition_question(transition)
        end
      end

      def curated_transition_question(row)
        from = row.fetch("from")
        to = row.fetch("to")
        operation = row.fetch("operation")
        source_path = row["source_path"] || @data["source"]
        source_sha = row["source_sha256"] || @data["source_sha256"]
        answer = case row["verification_status"].to_s
                 when "quint_transition_matched" then "may_reach"
                 when "unverified_name_only_mismatch" then "unverified_name_only_mismatch"
                 when "unverified_model_only" then "unverified_model_only"
                 else "unverified_curated_transition"
                 end
        {
          "id" => "transition:#{from}->#{to}:#{operation}",
          "kind" => "transition",
          "question" => "Is the curated transition #{from} -> #{to} via #{operation} confirmed by an explored source?",
          "from" => from,
          "to" => to,
          "operation" => operation,
          "answer" => answer,
          "modality" => row["modality"],
          "guard" => row["guard"],
          "witness" => nil,
          "source" => {
            "role" => row["verification_status"].to_s == "unverified_name_only_mismatch" ? "curated_model_with_quint_name_mismatch" : "curated_model",
            "path" => source_path,
            "sha256" => source_sha,
            "quint_source_sha256" => row["quint_source_sha256"],
            "digest_status" => source_sha ? "declared_by_canonical_map" : "missing_source_digest"
          },
          "scope" => {
            "verification_status" => row["verification_status"],
            "note" => "Curated declarations are not projected Quint edges and are not verified transitions."
          },
          "issue_links" => RELATED_ISSUES
        }
      end

      def answer_is_unknown?(entry)
        if entry["kind"] == "permission"
          entry["answer"] == "unknown"
        else
          !%w[may_reach must_reach].include?(entry["answer"])
        end
      end

      def digest_entry(path, content)
        {
          "name" => File.basename(path.to_s),
          "sha256" => Digest::SHA256.hexdigest(content.to_s),
          "bytes" => content.to_s.bytesize
        }
      end

      def escape_mermaid_label(text)
        text.to_s.gsub('"', "'").gsub(/\s+/, " ")
      end

      def cell(row, action)
        outcome = row["outcomes"].is_a?(Hash) ? row["outcomes"][action] : nil
        return outcome.to_s if outcome

        value = row.fetch("actions")[action]
        value ? "yes" : "no"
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
    end
  end
end
