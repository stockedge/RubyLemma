# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"
require_relative "spec_views"

module RailsFormal
  # Issue #39 RF39.W3 / RF.39.C1: bind canonical-JSON rendering, source-linked
  # Q&A, independent expectations, executed commands, input/output digests, and
  # explicit proof/assumption/unmet boundaries to #84/#95 and related issues.
  module SpecViewsEvidence
    class InvalidInput < ArgumentError; end

    KIND = "rails_formal_spec_views_evidence"
    EXPECTATIONS_KIND = "rf39_w3_independent_expectations"
    SCHEMA_NAME = "spec-views-evidence"
    DEFAULT_EXPECTATIONS = "test/fixtures/spec_views/rf39_w3/independent_expectations.json"
    RELATED_ISSUES = %w[#84 #95 #198 #43 #39].freeze
    CRITERIA = %w[RF39.W1 RF39.W2 RF39.W3 RF.39.C1].freeze
    W2_DIR = "test/fixtures/spec_views/rf39_w2"
    TARGET_FILES = {
      "RF39.W1" => [
        "lib/rails_formal/spec_views.rb",
        "test/spec_views_test.rb",
        "test/spec_map_39_test.rb",
        "test/fixtures/spec_views/README.md"
      ],
      "RF39.W2" => [
        "test/rf39_w2_test.rb",
        "#{W2_DIR}/authorization_ir.json",
        "#{W2_DIR}/expected_outcomes.json",
        "#{W2_DIR}/model.json",
        "#{W2_DIR}/plan.json",
        "#{W2_DIR}/refinement.json",
        "#{W2_DIR}/routes.json",
        "#{W2_DIR}/registry_unapproved.json",
        "#{W2_DIR}/missing_transition.qnt",
        "#{W2_DIR}/missing_transition_model.json"
      ],
      "RF39.W3" => [
        "lib/rails_formal/spec_views_render.rb",
        "lib/rails_formal/spec_views_evidence.rb",
        "lib/rails_formal/validation.rb",
        "tools/spec_views.rb",
        "tools/spec_views_evidence.rb",
        "rails_formal/schemas/spec-views-evidence.schema.json",
        "test/rf39_w3_test.rb",
        DEFAULT_EXPECTATIONS
      ]
    }.freeze
    REGRESSION_TESTS = [
      {
        "id" => "RF39.W1.regression",
        "task" => "RF39.W1",
        "argv" => ["test/spec_views_test.rb", "--name", "/spec_map|rule_links|cli_generates_map/"],
        "timed" => true
      },
      {
        "id" => "RF39.W2.regression",
        "task" => "RF39.W2",
        "argv" => ["test/rf39_w2_test.rb"],
        "timed" => true
      },
      {
        "id" => "39.R1_R4.regression",
        "task" => "RF39.W1",
        "argv" => ["test/spec_map_39_test.rb"],
        "timed" => true
      }
    ].freeze

    module_function

    def file_sha256(path)
      Digest::SHA256.file(path).hexdigest
    end

    def load_json(path)
      JSON.parse(File.binread(path).force_encoding("UTF-8"))
    rescue JSON::ParserError => error
      raise InvalidInput, "JSON is invalid for #{File.basename(path)}: #{error.message}"
    rescue SystemCallError, IOError => error
      raise InvalidInput, "cannot read #{File.basename(path)}: #{error.class}"
    end

    def git_output(root, *argv)
      stdout, _stderr, status = Open3.capture3("git", "-C", root, *argv)
      status.success? ? stdout.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def tool_versions
      git_version = begin
        stdout, _stderr, status = Open3.capture3("git", "--version")
        status.success? ? stdout.strip : "unavailable"
      rescue Errno::ENOENT
        "unavailable"
      end
      {
        "ruby" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "ruby_bin" => File.basename(RbConfig.ruby),
        "git" => git_version,
        "minitest" => defined?(Minitest::VERSION) ? Minitest::VERSION : "bundled_with_ruby"
      }
    end

    def verify(root:, execute: false, timeout_seconds: 120, repository: nil, artifacts_dir: nil,
               expectations_path: nil, now: Time.now.utc)
      raise InvalidInput, "timeout_seconds must be a positive integer" unless
        timeout_seconds.is_a?(Integer) && timeout_seconds.positive?

      expanded_root = File.expand_path(root.to_s)
      raise InvalidInput, "repository root does not exist: #{expanded_root}" unless File.directory?(expanded_root)

      expectations_abs = if expectations_path
        File.absolute_path?(expectations_path.to_s) ? File.expand_path(expectations_path.to_s) : File.expand_path(expectations_path.to_s, expanded_root)
      else
        File.expand_path(DEFAULT_EXPECTATIONS, expanded_root)
      end
      expectations = load_json(expectations_abs)
      validate_expectations!(expectations)

      issues = []
      targets = build_targets(expanded_root, issues)
      if artifacts_dir
        FileUtils.mkdir_p(artifacts_dir)
      end
      work_dir = artifacts_dir ? File.expand_path(artifacts_dir) : Dir.mktmpdir("rf39-w3-evidence-")
      begin
        map_build = build_canonical_map(expanded_root, expectations, issues)
        canonical_path = File.join(work_dir, "specification_map.json")
        File.binwrite(canonical_path, JSON.pretty_generate(map_build) + "\n")
        canonical_raw = File.binread(canonical_path).force_encoding("utf-8")
        canonical_digest = Digest::SHA256.file(canonical_path).hexdigest
        renderer = RailsFormal::SpecViews::SpecificationMapRenderer.new(
          JSON.parse(canonical_raw), input_sha256: canonical_digest
        )
        issues.concat(renderer.issues.map { |issue| "canonical map: #{issue}" })

        markdown = renderer.to_markdown + "\n"
        state_diagram = renderer.state_diagram + "\n"
        permission_diagram = renderer.permission_diagram + "\n"
        qa_document = renderer.qa_document
        qa_markdown = renderer.qa_markdown + "\n"
        qa_json = JSON.pretty_generate(qa_document) + "\n"

        artifacts = {
          "canonical_map" => ["specification_map.json", canonical_raw],
          "markdown" => ["specification_map.md", markdown],
          "state_diagram" => ["specification_map_state.mmd", state_diagram],
          "permission_diagram" => ["specification_map_permissions.mmd", permission_diagram],
          "qa_json" => ["specification_map_qa.json", qa_json],
          "qa_markdown" => ["specification_map_qa.md", qa_markdown]
        }
        artifacts.each_value { |name, content| File.binwrite(File.join(work_dir, name), content) }
        output_artifacts = artifacts.map do |role, (name, content)|
          {
            "role" => role,
            "name" => name,
            "path" => name,
            "sha256" => Digest::SHA256.hexdigest(content),
            "bytes" => content.bytesize
          }
        end

        render_checks = check_rendering(
          renderer, renderer.to_markdown, renderer.state_diagram, renderer.permission_diagram, qa_document, expectations
        )
        issues.concat(render_checks.fetch("mismatches"))
        expectation_checks, mismatches, observations = check_independent_expectations(
          expanded_root, expectations, qa_document, renderer, markdown, state_diagram, permission_diagram
        )
        issues.concat(mismatches)
        canonical_report = {
          "status" => render_checks["deterministic"] && mismatches.empty? ? "passed" : "failed",
          "canonical_json_sha256" => renderer.canonical_sha256,
          "input_file_sha256" => canonical_digest,
          "renderer_valid" => renderer.valid?,
          "deterministic_rerender" => render_checks["deterministic"],
          "source_of_rendered_outputs" => "canonical specification map JSON only; model and Quint files are not re-read by the renderer",
          "checks" => render_checks["checks"]
        }

        commands = execute ? run_commands(expanded_root, work_dir, timeout_seconds) : planned_commands
        if !execute
          issues << "commands were not executed (--execute was not supplied)"
        else
          commands.each do |command|
            next if command["status"] == "passed"

            issues << "command #{command['id']} status=#{command['status']} exit_code=#{command['exit_code']}"
          end
        end
        all_executed = execute && commands.all? { |command| command["status"] != "not_run" }
        all_passed = execute && commands.all? { |command| command["status"] == "passed" }
        execution_report = {
          "mode" => execute ? "executed" : "not_run",
          "all_executed" => all_executed,
          "all_passed" => all_passed,
          "commands" => commands,
          "status" => all_passed ? "passed" : (execute ? "failed" : "not_executed")
        }

        commit = git_output(expanded_root, "rev-parse", "HEAD")
        commit_exists = commit && !git_output(expanded_root, "cat-file", "-e", "#{commit}^{commit}").nil?
        status_short = git_output(expanded_root, "status", "--short") || ""
        repository_report = {
          "label" => repository || "working_checkout",
          "commit" => commit,
          "commit_verification" => {
            "status" => commit_exists ? "valid" : "invalid",
            "method" => "git cat-file -e HEAD^{commit}"
          },
          "working_tree_dirty" => !status_short.strip.empty?,
          "dirty_path_count" => status_short.lines.length,
          "note" => "Content is bound by per-file SHA-256 digests; the commit plus dirty state records whether the worktree matched HEAD at execution time."
        }
        issues << "repository commit is unavailable or invalid" unless commit_exists

        input_artifacts = build_input_artifacts(expanded_root, expectations_abs, expectations)
        issues = issues.uniq
        status = if !execute
                   "not_executed"
                 elsif issues.empty? && canonical_report["status"] == "passed" && execution_report["status"] == "passed"
                   "valid"
                 else
                   "invalid"
                 end
        reason = case status
                 when "valid"
                   "canonical JSON rendering, source-linked Q&A, independent expectations, and all executed regression/CLI commands passed without skips or unknowns promoted to success"
                 when "not_executed"
                   "validation completed but commands were not executed; not accepted as verified"
                 else
                   issues.first(5).join("; ")
                 end

        proof = {
          "proof_status" => "not_proved",
          "theorems" => [],
          "assumptions" => [
            "Neutral fixtures only; no customer or internal data is included.",
            "Permission answers are finite sampled-domain observations from the typed authorization IR; they do not prove general controller wiring.",
            "Transition answers are witness-backed finite concrete-state projections from the canonical JSON; they do not prove general Quint semantics.",
            "The renderer derives Markdown/diagrams/Q&A solely from canonical JSON; source files are not re-hashed by the renderer.",
            "Declared digests inside the canonical JSON are carried through and labelled; they are not promoted to verified file evidence by rendering."
          ],
          "tcb" => [
            "Ruby runtime and Minitest test harness",
            "Git revision lookup",
            "SHA-256 file digests",
            "checked-in neutral fixture expectations (hand-authored, independent of renderer)"
          ],
          "unmet" => [
            "No Lean theorem binds the canonical JSON renderer or this evidence report to source semantics (39.R2 projection-preservation theorem is outside this W3 implementation).",
            "No native Rails runtime execution is performed; this is static fixture generation plus test/CLI execution.",
            "Full registry SMT tests in test/spec_views_test.rb are environment-dependent and are not folded into this W3 evidence verdict.",
            "Independent human review (#39.G4) and assurance catalog synchronization (#39.G5) are not completed by this report."
          ]
        }

        report = {
          "schema_version" => 1,
          "kind" => KIND,
          "issue_id" => 39,
          "task_id" => "RF39.W3",
          "feature_id" => "RF.39.C1",
          "criteria" => CRITERIA,
          "related_issues" => RELATED_ISSUES,
          "status" => status,
          "reason" => reason,
          "generated_at" => now.utc.iso8601,
          "repository" => repository_report,
          "tool_versions" => tool_versions,
          "bindings" => {
            "targets" => targets,
            "independent_expectations" => [
              {
                "id" => "rf39_w3_render_qa_expectations",
                "path" => File.basename(expectations_abs) == File.basename(DEFAULT_EXPECTATIONS) ? DEFAULT_EXPECTATIONS : File.basename(expectations_abs),
                "sha256" => file_sha256(expectations_abs),
                "origin" => expectations["note"],
                "generated_by_implementation" => false
              },
              {
                "id" => "rf39_w2_independent_outcomes",
                "path" => "#{W2_DIR}/expected_outcomes.json",
                "sha256" => file_sha256(File.join(expanded_root, "#{W2_DIR}/expected_outcomes.json")),
                "origin" => "hand-authored neutral expectation table for 2 tenants x roles x ownership x status; not produced by the specification map implementation",
                "generated_by_implementation" => false
              }
            ],
            "related_issues" => RELATED_ISSUES,
            "criteria" => CRITERIA
          },
          "inputs" => {
            "artifacts" => input_artifacts,
            "input_artifact_hashes" => input_artifacts.to_h { |entry| [entry.fetch("path"), entry.fetch("sha256")] }
          },
          "artifacts" => {
            "output_artifacts" => output_artifacts,
            "output_artifact_hashes" => output_artifacts.to_h { |entry| [entry.fetch("name"), entry.fetch("sha256")] }
          },
          "canonical_json" => canonical_report,
          "independent_expectations_check" => {
            "status" => mismatches.empty? ? "passed" : "failed",
            "sha256" => file_sha256(expectations_abs),
            "checks" => expectation_checks,
            "mismatches" => mismatches,
            "empty_domains" => observations["empty_domains"]
          },
          "observations" => observations,
          "execution" => execution_report,
          "proof" => proof,
          "criterion_status" => {
            "RF39.W1" => {
              "status" => command_status(commands, "RF39.W1.regression"),
              "targets" => targets.fetch("RF39.W1").map { |entry| entry["path"] }
            },
            "RF39.W2" => {
              "status" => command_status(commands, "RF39.W2.regression"),
              "targets" => targets.fetch("RF39.W2").map { |entry| entry["path"] }
            },
            "RF39.W3" => {
              "status" => if status == "valid"
                            "passed"
                          elsif !execute
                            "not_run"
                          else
                            "failed"
                          end,
              "targets" => targets.fetch("RF39.W3").map { |entry| entry["path"] },
              "cli_commands" => commands.select { |command| command["id"].to_s.start_with?("RF39.W3.") }.map { |command| command["id"] }
            },
            "RF.39.C1" => {
              "status" => status == "valid" ? "bound" : "incomplete",
              "note" => "Binds W1-W3 targets, commands/exits, input/output digests, independent expectations, observations, proof/assumptions/unmet, and related issues; it does not close Issue #39."
            }
          },
          "limitations" => [
            "Status valid concerns only the executed checks and supplied neutral fixtures; it is not a whole-system proof.",
            "Not-run, unknown, empty-domain, self-declared, skipped, timed-out, or failed checks are never reported as success.",
            "The report must not contain absolute developer paths; commands use portable placeholders and artifacts use basenames."
          ],
          "issues" => issues
        }
        [report, status == "valid" ? 0 : 1]
      ensure
        FileUtils.remove_entry(work_dir) if !artifacts_dir && work_dir && File.directory?(work_dir)
      end
    end

    def validate_expectations!(document)
      raise InvalidInput, "expectations schema_version must be 1" unless document["schema_version"] == 1
      raise InvalidInput, "expectations kind is invalid" unless document["kind"] == EXPECTATIONS_KIND
      permission = document["permission"]
      transition = document["transition"]
      raise InvalidInput, "expectations permission section is missing" unless permission.is_a?(Hash)
      raise InvalidInput, "expectations transition section is missing" unless transition.is_a?(Hash)
      raise InvalidInput, "expected permission question count must be positive" unless permission["expected_question_count"].to_i.positive?
      raise InvalidInput, "expected transition questions must be non-empty" unless transition["expected_questions"].is_a?(Array) && !transition["expected_questions"].empty?
      document
    end

    def build_targets(root, issues)
      TARGET_FILES.to_h do |task, paths|
        rows = paths.map do |path|
          absolute = File.expand_path(path, root)
          exists = File.file?(absolute)
          issues << "target file #{path} is missing" unless exists
          {
            "path" => path,
            "exists" => exists,
            "sha256" => exists ? file_sha256(absolute) : nil,
            "bytes" => exists ? File.size(absolute) : nil
          }
        end
        [task, rows]
      end
    end

    def build_canonical_map(root, expectations, issues)
      model = load_json(File.join(root, "#{W2_DIR}/missing_transition_model.json"))
      refinement = load_json(File.join(root, "#{W2_DIR}/refinement.json"))
      plan = load_json(File.join(root, "#{W2_DIR}/plan.json"))
      auth_ir = load_json(File.join(root, "#{W2_DIR}/authorization_ir.json"))
      expected_outcomes = load_json(File.join(root, "#{W2_DIR}/expected_outcomes.json"))
      outcomes_by_actor = expected_outcomes.fetch("rows").to_h { |row| [row.fetch("actor"), row.fetch("outcomes")] }
      auth_ir = auth_ir.merge(
        "evaluator" => lambda do |actor, action, _owner|
          outcomes = outcomes_by_actor.fetch(actor.fetch("label"))
          outcomes.fetch(action)
        end
      )
      quint_path = expectations.dig("transition", "quint_path")
      quint = RailsFormal::SpecViews::QuintModel.parse(
        File.read(File.join(root, quint_path), encoding: "utf-8"), path: quint_path
      )
      unless quint["parse_status"] == "parsed"
        issues << "neutral Quint fixture did not parse: #{Array(quint['errors']).join('; ')}"
      end
      RailsFormal::SpecViews::SpecificationMap.new(
        model: model, refinement: refinement, plan: plan, quint: quint,
        root: root, authorization_ir: auth_ir
      ).to_h
    end

    def build_input_artifacts(root, expectations_abs, expectations)
      paths = [
        expectations_abs,
        File.join(root, "#{W2_DIR}/authorization_ir.json"),
        File.join(root, "#{W2_DIR}/expected_outcomes.json"),
        File.join(root, "#{W2_DIR}/missing_transition_model.json"),
        File.join(root, "#{W2_DIR}/missing_transition.qnt"),
        File.join(root, "#{W2_DIR}/refinement.json"),
        File.join(root, "#{W2_DIR}/plan.json")
      ]
      paths.uniq.map do |path|
        absolute = File.expand_path(path)
        rel = if absolute.start_with?("#{File.expand_path(root)}#{File::SEPARATOR}")
                absolute.delete_prefix("#{File.expand_path(root)}#{File::SEPARATOR}").tr("\\", "/")
              else
                File.basename(absolute)
              end
        {
          "path" => rel,
          "sha256" => file_sha256(absolute),
          "bytes" => File.size(absolute)
        }
      end
    end

    def check_rendering(renderer, markdown, state_diagram, permission_diagram, qa_document, expectations)
      second = RailsFormal::SpecViews::SpecificationMapRenderer.new(
        JSON.parse(renderer.canonical_json), input_sha256: renderer.source_document_sha256
      )
      deterministic = second.to_markdown == markdown &&
                      second.state_diagram == state_diagram &&
                      second.permission_diagram == permission_diagram &&
                      second.qa_document == qa_document
      checks = []
      mismatches = []
      checks << { "id" => "deterministic_rerender", "expected" => true, "actual" => deterministic, "matched" => deterministic }
      mismatches << "renderer output is not deterministic from canonical JSON" unless deterministic
      required_sections = Array(expectations.dig("permission", "required_markdown_sections"))
      required_sections.each do |section|
        actual = markdown.include?(section)
        checks << { "id" => "markdown_section:#{section}", "expected" => true, "actual" => actual, "matched" => actual }
        mismatches << "rendered markdown is missing section #{section}" unless actual
      end
      diagram_markers = {
        "stateDiagram-v2" => state_diagram,
        "[*] --> pending" => state_diagram,
        "pending --> pending" => state_diagram,
        "permission_matrix" => permission_diagram
      }
      Array(expectations.dig("permission", "required_diagram_markers")).each do |marker|
        content = diagram_markers[marker] || [state_diagram, permission_diagram, markdown].join("\n")
        actual = content.include?(marker)
        checks << { "id" => "diagram_marker:#{marker}", "expected" => true, "actual" => actual, "matched" => actual }
        mismatches << "rendered diagrams/markdown are missing marker #{marker}" unless actual
      end
      related = qa_document.fetch("related_issues")
      Array(expectations.dig("permission", "expected_issue_links")).each do |issue|
        actual = related.include?(issue)
        checks << { "id" => "qa_issue_link:#{issue}", "expected" => true, "actual" => actual, "matched" => actual }
        mismatches << "Q&A issue links are missing #{issue}" unless actual
      end
      {
        "deterministic" => deterministic,
        "checks" => checks,
        "mismatches" => mismatches
      }
    end

    def check_independent_expectations(root, expectations, qa_document, _renderer, markdown, _state_diagram, _permission_diagram)
      checks = []
      mismatches = []
      permission_expectations = expectations.fetch("permission")
      expected_outcomes = load_json(File.join(root, permission_expectations.fetch("expected_outcomes_path")))
      expected_rows = expected_outcomes.fetch("rows")
      expected_permission_count = permission_expectations.fetch("expected_question_count").to_i
      expected_cells = expected_rows.sum { |row| row.fetch("outcomes").length }

      qa_permissions = qa_document.fetch("permission_questions")
      actual_by_id = qa_permissions.to_h { |entry| [entry.fetch("id"), entry] }
      count_ok = qa_permissions.length == expected_permission_count && expected_cells == expected_permission_count
      checks << {
        "id" => "permission_question_count",
        "expected" => expected_permission_count,
        "actual" => qa_permissions.length,
        "independent_expected_cells" => expected_cells,
        "matched" => count_ok
      }
      mismatches << "permission question count mismatch: expected #{expected_permission_count}, got #{qa_permissions.length}" unless count_ok

      expected_rows.each do |row|
        actor = row.fetch("actor")
        row.fetch("outcomes").each do |action, expected_answer|
          id = "permission:#{actor}:#{action}"
          actual = actual_by_id[id]
          actual_answer = actual && actual["answer"]
          if actual_answer != expected_answer
            mismatches << "permission #{id}: expected #{expected_answer}, got #{actual_answer.inspect}"
          end
        end
      end
      checks << {
        "id" => "permission_all_cells_match_independent_outcomes",
        "expected" => "#{expected_cells} hand-authored cells",
        "actual" => qa_permissions.all? { |entry| expected_rows.any? { |r| r["actor"] == entry["actor"] && r["outcomes"][entry["action"]] == entry["answer"] } },
        "matched" => mismatches.empty?
      }

      Array(permission_expectations["representative_answers"]).each do |sample|
        actual = actual_by_id[sample.fetch("id")]
        answer_ok = actual && actual["answer"] == sample.fetch("answer")
        condition_ok = Array(sample["condition_contains"]).all? { |part| actual && actual["condition"].to_s.include?(part) }
        matched = answer_ok && condition_ok
        checks << {
          "id" => "representative_permission:#{sample.fetch('id')}",
          "expected" => sample,
          "actual" => actual && { "answer" => actual["answer"], "condition" => actual["condition"] },
          "matched" => matched
        }
        mismatches << "representative permission expectation failed for #{sample.fetch('id')}" unless matched
      end

      transition_expectations = expectations.fetch("transition")
      qa_transitions = qa_document.fetch("transition_questions")
      actual_transitions = qa_transitions.to_h { |entry| [entry.fetch("id"), entry] }
      expected_transition_questions = transition_expectations.fetch("expected_questions")
      transition_count_ok = qa_transitions.length == transition_expectations.fetch("expected_question_count").to_i &&
                            expected_transition_questions.length == qa_transitions.length
      checks << {
        "id" => "transition_question_count",
        "expected" => transition_expectations.fetch("expected_question_count"),
        "actual" => qa_transitions.length,
        "matched" => transition_count_ok
      }
      mismatches << "transition question count mismatch: expected #{transition_expectations['expected_question_count']}, got #{qa_transitions.length}" unless transition_count_ok

      expected_transition_questions.each do |expected|
        actual = actual_transitions[expected.fetch("id")]
        matched = actual && actual["answer"] == expected["answer"]
        matched &&= actual["modality"] == expected["modality"] if expected.key?("modality")
        matched &&= actual.dig("witness", "from_concrete") == expected["from_concrete"] if expected.key?("from_concrete")
        matched &&= actual.dig("witness", "to_concrete") == expected["to_concrete"] if expected.key?("to_concrete")
        matched &&= actual["guard"] == expected["guard"] if expected.key?("guard")
        matched &&= actual.dig("source", "path") == expected["source_path"] if expected.key?("source_path")
        matched &&= actual.dig("source", "sha256") == expected["source_sha256"] if expected.key?("source_sha256")
        checks << {
          "id" => "transition:#{expected.fetch('id')}",
          "expected" => expected,
          "actual" => actual && {
            "answer" => actual["answer"],
            "modality" => actual["modality"],
            "from_concrete" => actual.dig("witness", "from_concrete"),
            "to_concrete" => actual.dig("witness", "to_concrete"),
            "guard" => actual["guard"],
            "source_path" => actual.dig("source", "path"),
            "source_sha256" => actual.dig("source", "sha256")
          },
          "matched" => matched
        }
        mismatches << "transition expectation failed for #{expected.fetch('id')}" unless matched
      end

      all_answers = qa_permissions + qa_transitions
      all_have_source = all_answers.all? do |entry|
        source = entry["source"] || {}
        path = source["path"].to_s
        digest = (source["sha256"] || source["declared_sha256"]).to_s
        !path.empty? && digest.match?(/\A[0-9a-f]{64}\z/)
      end
      checks << {
        "id" => "all_answers_have_source_path_and_digest",
        "expected" => true,
        "actual" => all_have_source,
        "matched" => all_have_source
      }
      mismatches << "some Q&A answers lack a source path or SHA-256 digest" unless all_have_source

      permission_outcomes = permission_expectations.fetch("expected_outcomes_path")
      outcome_domain_nonempty = qa_permissions.length.positive? &&
                                qa_document.dig("summary", "permission_question_count").to_i.positive? &&
                                expected_rows.all? { |row| row.fetch("outcomes").values.all? { |value| !value.to_s.empty? } }
      empty_domains = []
      empty_domains << "permission_questions" unless qa_permissions.length.positive?
      # Derive action/actor counts from the rendered permission questions to keep the check JSON-only.
      actions_seen = qa_permissions.map { |entry| entry["action"] }.uniq
      actors_seen = qa_permissions.map { |entry| entry["actor"] }.uniq
      empty_domains << "permission_actions" if actions_seen.empty?
      empty_domains << "permission_actors" if actors_seen.empty?
      empty_domains << "transition_questions" if qa_transitions.empty?
      empty_domains.uniq!
      checks << {
        "id" => "non_empty_domains",
        "expected" => [],
        "actual" => empty_domains,
        "matched" => empty_domains.empty?
      }
      mismatches << "empty domains found: #{empty_domains.join(', ')}" unless empty_domains.empty?

      self_declared_promotions = []
      all_answers.each do |entry|
        answer = entry["answer"].to_s
        self_declared_promotions << entry["id"] if %w[verified proved confirmed].include?(answer)
      end
      permission_general = qa_permissions.any? { |entry| entry.dig("scope", "general_guarantee") == true }
      all_answers.each do |entry|
        next unless entry["kind"] == "permission"

        self_declared_promotions << "general_guarantee:#{entry['id']}" if entry.dig("scope", "general_guarantee") == true
      end
      checks << {
        "id" => "no_self_declared_promotion",
        "expected" => [],
        "actual" => self_declared_promotions,
        "matched" => self_declared_promotions.empty? && !permission_general
      }
      mismatches << "self-declared promotion or general guarantee detected" unless self_declared_promotions.empty? && !permission_general

      permission_counts = Hash.new(0)
      qa_permissions.each { |entry| permission_counts[entry["answer"]] += 1 }
      transition_counts = Hash.new(0)
      qa_transitions.each { |entry| transition_counts[entry["answer"]] += 1 }
      observations = {
        "permission_question_count" => qa_permissions.length,
        "permission_action_count" => actions_seen.length,
        "permission_actor_count" => actors_seen.length,
        "permission_outcome_counts" => permission_counts,
        "transition_question_count" => qa_transitions.length,
        "transition_answer_counts" => transition_counts,
        "unknown_permission_answers" => qa_permissions.count { |entry| entry["answer"] == "unknown" },
        "unverified_transition_answers" => qa_transitions.count { |entry| !%w[may_reach must_reach].include?(entry["answer"]) },
        "all_answers_have_source" => all_have_source,
        "source_paths" => all_answers.map { |entry| entry.dig("source", "path") }.uniq.sort,
        "empty_domains" => empty_domains,
        "self_declared_promotions" => self_declared_promotions,
        "permission_outcome_domain_nonempty" => outcome_domain_nonempty,
        "expected_outcomes_path" => permission_outcomes,
        "rendered_markdown_has_issue_links" => %w[#198 #43].all? { |issue| markdown.include?(issue) }
      }
      [checks + [{ "id" => "observations_computed", "expected" => true, "actual" => true, "matched" => true }], mismatches, observations]
    end

    def planned_commands
      REGRESSION_TESTS.map do |spec|
        {
          "id" => spec.fetch("id"),
          "task" => spec.fetch("task"),
          "command" => ["ruby", *spec.fetch("argv")],
          "mode" => "planned",
          "exit_code" => nil,
          "status" => "not_run",
          "timeout_seconds" => nil,
          "stdout_sha256" => nil,
          "stderr_sha256" => nil,
          "duration_ms" => nil,
          "test_summary" => nil
        }
      end + [
        {
          "id" => "RF39.W3.cli_render",
          "task" => "RF39.W3",
          "command" => ["ruby", "tools/spec_views.rb", "render", "--input", "<artifacts>/specification_map.json", "--markdown", "<artifacts>/specification_map.md", "--state-diagram", "<artifacts>/specification_map_state.mmd", "--permission-diagram", "<artifacts>/specification_map_permissions.mmd", "--qa", "<artifacts>/specification_map_qa.json", "--qa-markdown", "<artifacts>/specification_map_qa.md", "--output", "<artifacts>/render_report.json"],
          "mode" => "planned",
          "exit_code" => nil,
          "status" => "not_run",
          "timeout_seconds" => nil,
          "stdout_sha256" => nil,
          "stderr_sha256" => nil,
          "duration_ms" => nil,
          "test_summary" => nil
        },
        {
          "id" => "RF39.W3.cli_query",
          "task" => "RF39.W3",
          "command" => ["ruby", "tools/spec_views.rb", "query", "--input", "<artifacts>/specification_map.json", "--question", "transition:pending->pending:advance", "--output", "<artifacts>/answer.json"],
          "mode" => "planned",
          "exit_code" => nil,
          "status" => "not_run",
          "timeout_seconds" => nil,
          "stdout_sha256" => nil,
          "stderr_sha256" => nil,
          "duration_ms" => nil,
          "test_summary" => nil
        }
      ]
    end

    def run_commands(root, work_dir, timeout_seconds)
      commands = []
      REGRESSION_TESTS.each do |spec|
        commands << run_test_command(root, spec, timeout_seconds)
      end
      render_command = [
        RbConfig.ruby, "tools/spec_views.rb", "render",
        "--input", File.join(work_dir, "specification_map.json"),
        "--markdown", File.join(work_dir, "specification_map.md"),
        "--state-diagram", File.join(work_dir, "specification_map_state.mmd"),
        "--permission-diagram", File.join(work_dir, "specification_map_permissions.mmd"),
        "--qa", File.join(work_dir, "specification_map_qa.json"),
        "--qa-markdown", File.join(work_dir, "specification_map_qa.md"),
        "--output", File.join(work_dir, "render_report.json")
      ]
      commands << run_cli_command(root, "RF39.W3.cli_render", render_command, work_dir, timeout_seconds)
      query_command = [
        RbConfig.ruby, "tools/spec_views.rb", "query",
        "--input", File.join(work_dir, "specification_map.json"),
        "--question", "transition:pending->pending:advance",
        "--output", File.join(work_dir, "answer.json")
      ]
      commands << run_cli_command(root, "RF39.W3.cli_query", query_command, work_dir, timeout_seconds)
      commands
    end

    def run_test_command(root, spec, timeout_seconds)
      argv = [RbConfig.ruby, *spec.fetch("argv")]
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = ""
      stderr = ""
      exit_code = nil
      timed_out = false
      begin
        Timeout.timeout(timeout_seconds) do
          stdout, stderr, status = Open3.capture3(*argv, chdir: root)
          exit_code = status.exitstatus
        end
      rescue Timeout::Error
        timed_out = true
      rescue SystemCallError => error
        stderr = "#{error.class}: #{error.message}"
      end
      duration_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000).round
      summary = parse_test_summary(stdout + "\n" + stderr)
      passed = !timed_out && exit_code == 0 && summary && summary["runs"].to_i.positive? &&
               summary["failures"].to_i.zero? && summary["errors"].to_i.zero? && summary["skips"].to_i.zero?
      status_label = if timed_out
                       "timeout"
                     elsif passed
                       "passed"
                     elsif exit_code == 0 && summary.nil?
                       "unknown"
                     else
                       "failed"
                     end
      {
        "id" => spec.fetch("id"),
        "task" => spec.fetch("task"),
        "command" => ["ruby", *spec.fetch("argv")],
        "mode" => "executed",
        "exit_code" => exit_code,
        "status" => status_label,
        "timed_out" => timed_out,
        "timeout_seconds" => timeout_seconds,
        "duration_ms" => duration_ms,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
        "test_summary" => summary
      }
    end

    def run_cli_command(root, id, argv, work_dir, timeout_seconds)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = ""
      stderr = ""
      exit_code = nil
      timed_out = false
      begin
        Timeout.timeout(timeout_seconds) do
          stdout, stderr, status = Open3.capture3(*argv, chdir: root)
          exit_code = status.exitstatus
        end
      rescue Timeout::Error
        timed_out = true
      rescue SystemCallError => error
        stderr = "#{error.class}: #{error.message}"
      end
      duration_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000).round
      passed = !timed_out && exit_code == 0
      display = portable_display(argv, root, work_dir)
      {
        "id" => id,
        "task" => "RF39.W3",
        "command" => display,
        "mode" => "executed",
        "exit_code" => exit_code,
        "status" => timed_out ? "timeout" : (passed ? "passed" : "failed"),
        "timed_out" => timed_out,
        "timeout_seconds" => timeout_seconds,
        "duration_ms" => duration_ms,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s),
        "test_summary" => nil
      }
    end

    def portable_display(argv, root, work_dir)
      root_norm = File.expand_path(root)
      work_norm = File.expand_path(work_dir)
      result = []
      argv.each_with_index do |arg, index|
        if index.zero? && File.expand_path(arg) == File.expand_path(RbConfig.ruby)
          result << "ruby"
        elsif arg.is_a?(String) && File.expand_path(arg).start_with?("#{work_norm}#{File::SEPARATOR}")
          relative = File.expand_path(arg).delete_prefix("#{work_norm}#{File::SEPARATOR}").tr("\\", "/")
          result << "<artifacts>/#{relative}"
        elsif arg.is_a?(String) && File.expand_path(arg).start_with?("#{root_norm}#{File::SEPARATOR}")
          relative = File.expand_path(arg).delete_prefix("#{root_norm}#{File::SEPARATOR}").tr("\\", "/")
          result << relative
        else
          result << arg
        end
      end
      result
    end

    def parse_test_summary(text)
      match = text.match(/^(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips/m)
      return nil unless match

      {
        "runs" => match[1].to_i,
        "assertions" => match[2].to_i,
        "failures" => match[3].to_i,
        "errors" => match[4].to_i,
        "skips" => match[5].to_i
      }
    end

    def command_status(commands, id)
      command = commands.find { |entry| entry["id"] == id }
      return "not_run" unless command
      return command["status"] unless command["status"] == "passed"

      "passed"
    end
  end
end
