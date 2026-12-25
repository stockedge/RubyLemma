# frozen_string_literal: true

require "digest"
require "json"
require "prism"
require_relative "evidence"
require_relative "evidence_independent_verifier"
require_relative "validation"

module RailsFormal
  # Evidence audits that sit between the extractor and the proof/model layer.
  # They are intentionally conservative: unsupported matcher or observation
  # structure is a first-class status, not an empty successful result.
  module EvidenceAudit
    class InvalidEvidence < ArgumentError; end

    MATCHERS = {
      "eq" => "supported",
      "be" => "partial",
      "be_truthy" => "supported",
      "be_falsey" => "supported",
      "be_falsy" => "supported",
      "include" => "supported",
      "a_collection_including" => "supported",
      "match" => "unsupported",
      "contain_exactly" => "unsupported"
    }.freeze
    BLOCK_MATCHERS = {
      "change" => "supported_with_from_to_by",
      "raise_error" => "supported",
      "output" => "unsupported",
      "yield_control" => "unsupported"
    }.freeze
    SCOPE_CONSTRUCTS = %w[let let! before after around subject shared_examples shared_context
                          it_behaves_like include_examples include_context prepend_before
                          append_before prepend_after append_after].freeze
    MOCK_CONSTRUCTS = %w[double instance_double spy allow receive receive_messages
                         expect_any_instance_of allow_any_instance_of have_received].freeze
    COVERAGE_STATUSES = %w[supported partial unsupported failed_closed not_scanned].freeze
    MATCHER_PHASES = {
      "eq" => "post_state",
      "be" => "post_state",
      "be_truthy" => "post_state",
      "be_falsey" => "post_state",
      "be_falsy" => "post_state",
      "include" => "post_state",
      "change" => "pre_state_and_post_state",
      "raise_error" => "in_flight",
      "match" => "post_state",
      "contain_exactly" => "post_state",
      "output" => "in_flight",
      "yield_control" => "in_flight"
    }.freeze

    module_function

    # ------------------------------------------------------------------
    # #12 RSpec matcher extraction and classification
    # ------------------------------------------------------------------

    # Source-level matcher audit.  Extracts the actual expression and the
    # expected matcher/values independently, so a failing runtime observation
    # cannot replace the expectation preserved in the source.
    def matcher_audit(path)
      source = File.read(path, encoding: "utf-8")
      parsed = Prism.parse(source, filepath: path)
      raise InvalidEvidence, "RSpec source has Prism syntax errors" unless parsed.success?

      findings = []
      expectations = []
      order = 0
      visit = lambda do |node|
        if node.is_a?(Prism::CallNode)
          scope_construct = SCOPE_CONSTRUCTS.find { |name| node.name.to_s == name }
          if scope_construct
            findings << finding(node.location.start_line, "scope_construct", scope_construct, "unsupported",
                                classification: "unsupported",
                                reason: "hooks, lets, and shared contexts are outside the extracted eval order")
          end
          mock_construct = MOCK_CONSTRUCTS.find { |name| node.name.to_s == name }
          if mock_construct
            findings << finding(node.location.start_line, "mock_construct", mock_construct, "unsupported",
                                classification: "unsupported",
                                reason: "mocks/spies change the observed action and are not modelled")
          end
          if custom_matcher_definition?(node)
            findings << finding(node.location.start_line, "custom_matcher_definition", "RSpec::Matchers.define",
                                "unsupported", classification: "unsupported",
                                reason: "custom matcher bodies are opaque Ruby")
          end
          expectation = expectation_record(node, order)
          if expectation
            expectations << expectation
            findings << finding(node.location.start_line, "value_or_block_matcher",
                                expectation.fetch("matcher"), expectation.fetch("status"),
                                classification: expectation.fetch("classification"),
                                reason: expectation.fetch("reason"))
            order += 1
          end
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(parsed.value)

      unsupported = findings.select { |item| item.fetch("status") == "unsupported" }
      {
        "schema_version" => 1,
        "kind" => "rails_formal_matcher_audit",
        "source" => path,
        "source_sha256" => Digest::SHA256.file(path).hexdigest,
        "findings" => findings,
        "expectations" => expectations,
        "counts" => findings.group_by { |item| item.fetch("status") }.transform_values(&:length),
        "denominators" => {
          "findings" => findings.length,
          "expectations" => expectations.length,
          "supported_expectations" => expectations.count { |item| item.fetch("classification") == "supported" },
          "partial_expectations" => expectations.count { |item| item.fetch("classification") == "partial" },
          "unsupported_expectations" => expectations.count { |item| item.fetch("classification") == "unsupported" }
        },
        "status" => unsupported.empty? ? "fully_supported" : "has_unsupported_constructs",
        "lean_semantics" => "Rails.RSpecMatcherSemantics compile_sound (supported matchers only)",
        "limitations" => [
          "The classifier proves extraction coverage, not that the RSpec example ran.",
          "Custom matchers, mocks, let/before hooks, and shared examples fail closed unless separately modelled.",
          "A supported source matcher still needs the Lean matcher semantics and an independent replay.",
          "Expected values are extracted from the source AST and are never overwritten by observed results."
        ]
      }
    end

    def finding(line, category, name, status, classification: status, reason: nil)
      result = { "line" => line, "category" => category, "name" => name, "status" => status,
                 "classification" => classification }
      result["reason"] = reason if reason
      result
    end

    def custom_matcher_definition?(node)
      return false unless node.name == :define
      return false unless node.receiver.is_a?(Prism::ConstantPathNode) || node.receiver.is_a?(Prism::ConstantReadNode)

      begin
        full_name = node.receiver.full_name
      rescue Prism::ConstantPathNode::DynamicPartsInConstantPathError
        return false
      end
      full_name == "RSpec::Matchers"
    end

    def expectation_record(node, order)
      return nil unless %i[to not_to to_not].include?(node.name)

      expect_call = node.receiver
      return nil unless expect_call.is_a?(Prism::CallNode) && expect_call.name == :expect &&
                        expect_call.receiver.nil?
      matcher = node.arguments&.arguments&.first
      chain = matcher_chain(matcher)
      if chain.empty?
        chain << { "name" => "dynamic_matcher", "arguments" => [matcher&.slice].compact,
                   "block" => nil, "source_span" => span(matcher || node) }
      end

      base = chain.first.fetch("name")
      actual =
        if expect_call.block
          { "kind" => "block", "source" => expect_call.block.slice,
            "source_span" => span(expect_call.block) }
        else
          argument = expect_call.arguments&.arguments&.first
          { "kind" => "expression", "source" => argument&.slice,
            "source_span" => argument ? span(argument) : nil }
        end
      expected = expected_record(chain)
      status, classification, reason = matcher_classification(chain)
      target_args = expect_call.arguments&.arguments || []
      if node.block || node.arguments&.arguments&.size != 1 ||
         (expect_call.block ? !target_args.empty? || !expect_call.block.is_a?(Prism::BlockNode) :
                              target_args.size != 1 || target_args.first.is_a?(Prism::SplatNode))
        status = classification = "unsupported"
        reason = "expectation requires one explicit target and one matcher without extra constraints"
      elsif %w[change raise_error].include?(base) != (actual["kind"] == "block")
        status = classification = "unsupported"
        reason = "matcher and expectation target have incompatible forms"
      elsif node.name != :to && ((base == "change" && chain.length > 1) ||
                                 (base == "raise_error" && !chain.first["arguments"].empty?))
        status = classification = "unsupported"
        reason = "negated block matcher with constraints is outside the Lean compiler domain"
      end
      {
        "index" => order,
        "matcher" => base,
        "source" => node.slice,
        "positive" => node.name == :to,
        "chain" => chain,
        "actual" => actual,
        "expected" => expected,
        "phase" => MATCHER_PHASES.fetch(base, "post_state"),
        "evaluation" => {
          "order" => order,
          "pre_state" => base == "change",
          "in_flight" => %w[change raise_error output yield_control].include?(base),
          "post_state" => base != "raise_error",
          "raises" => base == "raise_error"
        },
        "preserved_on_failure" => true,
        "expected_provenance" => "source_ast",
        "actual_provenance" => "source_ast",
        "source_span" => span(node),
        "status" => status,
        "classification" => classification,
        "reason" => reason
      }
    end

    def matcher_chain(node)
      chain = []
      current = node
      while current.is_a?(Prism::CallNode)
        chain.unshift(
          "name" => current.name.to_s,
          "arguments" => (current.arguments&.arguments || []).map(&:slice),
          "literals" => (current.arguments&.arguments || []).map { |arg| literal_record(arg) },
          "explicit_receiver" => !current.receiver.nil?,
          "observation_block" => current.block.is_a?(Prism::BlockNode),
          "block" => current.block&.slice,
          "source_span" => span(current)
        )
        current = current.receiver
      end
      chain
    end

    def expected_record(chain)
      base = chain.first
      if base.fetch("name") == "eq" && base.fetch("arguments").length == 1
        source = base.fetch("arguments").first
        literal = base.fetch("literals").first
        { "kind" => literal ? "literal" : "expression", "source" => source,
          "source_span" => base.fetch("source_span") }.merge(literal || {})
      elsif base.fetch("name") == "raise_error"
        { "kind" => "exception_class", "source" => base.fetch("arguments").first,
          "value" => base.fetch("arguments").first,
          "source_span" => base.fetch("source_span") }
      elsif base.fetch("name") == "change"
        derived = chain.drop(1).map do |item|
          { "name" => item.fetch("name"), "source" => item.fetch("arguments").first,
            "value" => item.fetch("literals").first&.fetch("value") }
        end
        { "kind" => "change_chain", "chain" => derived,
          "from" => derived.find { |item| item.fetch("name") == "from" }&.fetch("value"),
          "to" => derived.find { |item| item.fetch("name") == "to" }&.fetch("value"),
          "by" => derived.find { |item| item.fetch("name") == "by" }&.fetch("value"),
          "source_span" => base.fetch("source_span") }
      else
        { "kind" => "matcher_arguments",
          "arguments" => chain.flat_map { |item| item.fetch("arguments") },
          "source_span" => base.fetch("source_span") }
      end
    end

    def literal_record(node)
      value = case node
              when Prism::IntegerNode then node.value
              when Prism::StringNode, Prism::SymbolNode then node.unescaped
              when Prism::TrueNode then true
              when Prism::FalseNode then false
              when Prism::NilNode then nil
              else return nil
              end
      return nil if value.is_a?(String) && !value.dup.force_encoding("UTF-8").valid_encoding?

      { "literal_type" => node.type.to_s.delete_suffix("_node"), "value" => value,
        "source_span" => span(node) }
    end

    def matcher_classification(chain)
      base = chain.first.fetch("name")
      base = "include" if base == "a_collection_including"
      head = chain.first
      if head["explicit_receiver"] || (head["block"] && base != "change")
        return ["unsupported", "unsupported", "explicit matcher receiver or extra block"]
      end
      args = head.fetch("arguments")
      if (%w[eq be].include?(base) && !(base == "be" && args.empty?) &&
          (args.size != 1 || !head.fetch("literals").first)) ||
         (%w[be_truthy be_falsey be_falsy].include?(base) && !args.empty?) ||
         (base == "include" && (args.empty? || head.fetch("literals").any? { |literal| !literal || literal["literal_type"] != "integer" }))
        return ["unsupported", "unsupported", "matcher arguments are outside the literal subset"]
      end
      if base != "change" && chain.length > 1
        return ["unsupported", "unsupported", "compound matcher constraints are not lowered"]
      end
      case base
      when "eq", "be_truthy", "be_falsey", "be_falsy", "include"
        ["supported", "supported", nil]
      when "be"
        if chain.first.fetch("arguments").empty?
          ["partial", "partial", "bare `be` depends on Ruby truthiness and needs the supported predicate form"]
        else
          ["supported", "supported", nil]
        end
      when "change"
        names = chain.map { |item| item.fetch("name") }
        invalid_chain = names.reject { |name| %w[change from to by].include?(name) }
        if !invalid_chain.empty?
          ["unsupported", "unsupported", "unknown change matcher chain #{invalid_chain.join(', ')}"]
        elsif !chain.first["observation_block"] || !chain.first["arguments"].empty? ||
              ![[], %w[from to], %w[by]].include?(names.drop(1)) ||
              chain.drop(1).any? { |item| item["arguments"].length != 1 || item["block"] ||
                                          item.dig("literals", 0, "literal_type") != "integer" }
          ["unsupported", "unsupported", "change requires an observation block and optionally from/to or by"]
        else
          [MATCHERS.fetch("change", BLOCK_MATCHERS.fetch("change")), "supported", nil]
        end
      when "raise_error"
        args = chain.first.fetch("arguments")
        single_class = args.length == 1 && args.first.match?(/\A(?:::)?[A-Z]\w*(?:::[A-Z]\w*)*\z/)
        if chain.first["block"] || !(args.empty? || single_class)
          return ["unsupported", "unsupported", "only an optional exception class is modelled"]
        end
        ["supported", "supported", nil]
      when "match", "contain_exactly", "satisfy", "output", "yield_control", "have_received"
        ["unsupported", "unsupported", "matcher semantics are not lowered"]
      else
        ["unsupported", "unsupported", "custom or unknown matcher"]
      end
    end

    def span(node)
      { "line" => node.location.start_line, "column" => node.location.start_column }
    end

    # ------------------------------------------------------------------
    # #13 evidence IR coverage, provenance, and schema validation
    # ------------------------------------------------------------------

    def audit_evidence(document, root: Dir.pwd, required_source_classes: [],
                       scope: nil, independent_inventory: nil, verify_git: :auto,
                       verify_git_blobs: false)
      issues = []
      begin
        Validation.artifact_schema!("evidence", document)
      rescue ArgumentError, StandardError => error
        issues << "schema validation failed: #{error.message}"
      end
      raise InvalidEvidence, "evidence document must be an object" unless document.is_a?(Hash)

      sources = document.fetch("sources")
      coverage = document.fetch("coverage")
      evidence = document.fetch("evidence")
      raise InvalidEvidence, "sources/coverage/evidence must be arrays" unless
        [sources, coverage, evidence].all? { |value| value.is_a?(Array) }

      repository_commit = document.dig("repository", "commit").to_s
      issues << "repository commit is missing" if repository_commit.strip.empty?
      extractor_version = document["extractor_version"].to_s
      issues << "extractor version is missing" if extractor_version.strip.empty?

      source_by_path = {}
      sources.each do |source|
        path = source.fetch("path")
        issues << "duplicate source #{path}" if source_by_path.key?(path)
        source_by_path[path] = source
        issues << "source #{path} is not repository-relative" if path.start_with?("/") || path.split("/").include?("..")
        source_class = source.fetch("source_class", "other")
        issues << "source #{path} has unknown source_class #{source_class.inspect}" unless SOURCE_CLASSES.include?(source_class)
        digest = source.fetch("sha256")
        issues << "source #{path} digest is malformed" unless digest.nil? || digest.match?(/\A[0-9a-f]{64}\z/)
        actual_path = File.expand_path(path, root)
        if File.file?(actual_path)
          actual_digest = Digest::SHA256.file(actual_path).hexdigest
          if digest.nil?
            issues << "source #{path} is marked missing but exists on disk"
          elsif digest != actual_digest
            issues << "source #{path} hash differs from the manifest (stale or altered source)"
          end
          actual_lines = File.foreach(actual_path).count
          if source.key?("line_count") && source["line_count"] != actual_lines
            issues << "source #{path} line count differs from the manifest"
          end
        elsif !digest.nil?
          issues << "source #{path} is in the manifest but missing from disk"
        end
      end

      coverage_by_path = {}
      coverage.each do |row|
        path = row.fetch("source")
        issues << "duplicate coverage row for #{path}" if coverage_by_path.key?(path)
        coverage_by_path[path] = row
        status = row.fetch("status")
        issues << "coverage #{path} has unknown status #{status.inspect}" unless COVERAGE_STATUSES.include?(status)
        if row.key?("disposition") && !EVIDENCE_DISPOSITIONS.include?(row.fetch("disposition"))
          issues << "coverage #{path} has unknown disposition #{row['disposition'].inspect}"
        end
        issues << "coverage #{path} has no source entry" unless source_by_path.key?(path)
        diagnostics = Array(row["unsupported_constructs"])
        if status == "supported"
          if row["disposition"] != "extracted"
            issues << "coverage #{path} claims supported with disposition #{row['disposition'].inspect}"
          end
          unless diagnostics.empty?
            issues << "coverage #{path} claims supported despite #{diagnostics.length} diagnostic(s)"
          end
          unsupported_evidence = evidence.select do |item|
            item.dig("source", "path") == path && item.dig("data", "semantic_status") == "unsupported"
          end
          unless unsupported_evidence.empty?
            issues << "coverage #{path} claims supported despite #{unsupported_evidence.length} unsupported evidence item(s)"
          end
        end
        if row.key?("diagnostic_count") && row.fetch("diagnostic_count") != diagnostics.length
          issues << "coverage #{path} diagnostic count drift"
        elsif row.key?("uninterpreted_construct_count") &&
              row.fetch("uninterpreted_construct_count") != diagnostics.length
          issues << "coverage #{path} construct count drift"
        end
        if row.key?("construct_inventory") && row.fetch("construct_inventory").values.sum != diagnostics.length
          issues << "coverage #{path} construct inventory drift"
        end
        if row.key?("unsupported_construct_count")
          unsupported = diagnostics.count { |item| item.fetch("disposition", "unsupported") == "unsupported" }
          issues << "coverage #{path} unsupported count drift" unless row.fetch("unsupported_construct_count") == unsupported
        end
        if row.key?("assertion_count")
          actual_assertions = evidence.count do |item|
            item.dig("source", "path") == path && item.fetch("class") == "test_expectation"
          end
          issues << "coverage #{path} assertion count drift" unless row.fetch("assertion_count") == actual_assertions
        end
        if row.key?("source_class") && source_by_path.key?(path) &&
           row.fetch("source_class") != source_by_path.fetch(path).fetch("source_class", "other")
          issues << "coverage #{path} source class differs from the source manifest"
        end
      end

      evidence_ids = []
      evidence.each do |item|
        id = item.fetch("id")
        evidence_ids << id
        source = item.fetch("source")
        path = source.fetch("path")
        source_row = source_by_path[path]
        issues << "evidence #{id} references an unknown source #{path}" unless source_row
        issues << "evidence #{id} has no extractor version" unless item.dig("extractor", "version")
        unless item.dig("extractor", "version") == extractor_version
          issues << "evidence #{id} extractor version does not match the bundle"
        end
        issues << "evidence #{id} extractor name is not rails_formal" unless
          item.dig("extractor", "name") == "rails_formal"
        issues << "evidence #{id} extractor method does not match its kind" unless
          item.dig("extractor", "method") == item.fetch("kind")
        issues << "evidence #{id} has no source span" unless source["line"].is_a?(Integer) && source["line"].positive?
        issues << "evidence #{id} source column is invalid" if source.key?("column") &&
          (!source["column"].is_a?(Integer) || source["column"].negative?)
        issues << "evidence #{id} class is unknown" unless EVIDENCE_CLASSES.include?(item["class"])
        issues << "evidence #{id} id is malformed" unless id.match?(/\A[0-9a-f]{24}\z/)
        issues << "evidence #{id} statement is missing" unless item["statement"].is_a?(String)
        issues << "evidence #{id} data is missing" unless item["data"].is_a?(Hash)
        next unless source_row

        issues << "evidence #{id} source digest is missing" unless source["sha256"].is_a?(String)
        issues << "evidence #{id} source digest is stale" unless source["sha256"] == source_row["sha256"]
        issues << "evidence #{id} source commit is missing" unless source["commit"].to_s.strip != ""
        unless source["commit"] == repository_commit
          issues << "evidence #{id} commit does not match the repository commit"
        end
        actual_path = File.expand_path(path, root)
        if File.file?(actual_path)
          lines = File.readlines(actual_path)
          if source["line"] > lines.length
            issues << "evidence #{id} source line is outside the file"
          elsif source.key?("column") && source["column"] > lines[source["line"] - 1].to_s.bytesize
            issues << "evidence #{id} source column is outside the line"
          end
        end
        without_id = item.reject { |key, _value| key == "id" }
        recomputed = Digest::SHA256.hexdigest(JSON.generate(without_id))[0, 24]
        issues << "evidence #{id} id does not match its content (altered evidence)" unless recomputed == id
        unless source_row["sha256"]
          issues << "evidence #{id} references a missing source"
        end
      end
      issues << "evidence IDs must be unique" unless evidence_ids.uniq == evidence_ids

      source_by_path.each_key do |path|
        issues << "source #{path} has no coverage row" unless coverage_by_path.key?(path)
      end

      summary = document["extraction_summary"]
      if summary.is_a?(Hash)
        expected_assertions = evidence.count { |item| item.fetch("class") == "test_expectation" }
        recorded_assertions = summary.fetch("assertions", nil)
        if recorded_assertions && recorded_assertions != expected_assertions
          issues << "extraction summary assertion denominator drift"
        end
        if summary["dispositions"].is_a?(Hash)
          EVIDENCE_DISPOSITIONS.each do |disposition|
            expected = coverage.count { |row| row.fetch("disposition") == disposition }
            recorded = summary["dispositions"][disposition]
            if recorded && recorded != expected
              issues << "extraction summary disposition #{disposition} drift"
            end
          end
        end
        if summary["source_classes"].is_a?(Hash)
          summary["source_classes"].each do |source_class, recorded|
            rows = coverage.select { |row| row.fetch("source_class", "other") == source_class }
            checks = {
              "sources" => rows.length,
              "extracted" => rows.count { |row| row.fetch("disposition") == "extracted" },
              "uninterpreted" => rows.count { |row| row.fetch("disposition") == "uninterpreted" },
              "unsupported" => rows.count { |row| row.fetch("disposition") == "unsupported" },
              "not_scanned" => rows.count { |row| row.fetch("disposition") == "not_scanned" },
              "evidence" => rows.sum { |row| row.fetch("evidence_count", 0) },
              "assertions" => rows.sum { |row| row.fetch("assertion_count", 0) }
            }
            checks.each do |key, expected|
              recorded_value = recorded.is_a?(Hash) ? recorded[key] : nil
              if recorded_value && recorded_value != expected
                issues << "extraction summary #{source_class} #{key} drift"
              end
            end
          end
        end
      end

      required_source_classes.each do |source_class|
        unless SOURCE_CLASSES.include?(source_class)
          issues << "unknown required source class #{source_class.inspect}"
          next
        end
        rows = coverage.select do |row|
          row.fetch("source_class", "other") == source_class && row.fetch("disposition") != "not_scanned"
        end
        if rows.empty?
          issues << "required source class #{source_class} is missing or unscanned"
          next
        end
        paths = rows.map { |row| row.fetch("source") }
        unless evidence.any? { |item| paths.include?(item.dig("source", "path")) }
          issues << "required source class #{source_class} has no extracted evidence"
        end
      end

      independent = EvidenceIndependentVerifier.verify_bundle(
        document,
        root: root,
        scope: scope,
        independent_inventory: independent_inventory,
        verify_git: verify_git,
        verify_git_blobs: verify_git_blobs
      )
      issues.concat(independent.fetch("issues"))

      denominators = evidence_denominators(sources, coverage, evidence)
      independent_denoms = independent.fetch("denominators")
      {
        "schema_version" => 1,
        "kind" => "rails_formal_evidence_audit",
        "status" => issues.empty? ? "valid" : "invalid",
        "completeness_status" => issues.empty? ? independent.fetch("completeness_status") : "invalid",
        "issues" => issues.uniq,
        "independent_verification" => independent,
        "denominators" => denominators.merge(
          "sources" => sources.length,
          "coverage_supported" => coverage.count { |row| row.fetch("status") == "supported" },
          "coverage_partial" => coverage.count { |row| row.fetch("status") == "partial" },
          "coverage_unsupported" => coverage.count { |row| row.fetch("status") == "unsupported" },
          "coverage_failed_closed" => coverage.count { |row| row.fetch("status") == "failed_closed" },
          "coverage_not_scanned" => coverage.count { |row| row.fetch("status") == "not_scanned" },
          "evidence" => evidence.length,
          "uninterpreted_constructs" => coverage.sum { |row| row["uninterpreted_construct_count"].to_i },
          "unsupported_constructs" => coverage.sum { |row| Array(row["unsupported_constructs"]).length }
        ).merge(independent_denoms),
        "source_classes" => SOURCE_CLASSES.to_h do |source_class|
          rows = coverage.select { |row| row.fetch("source_class", "other") == source_class }
          [source_class, {
            "sources" => rows.length,
            "extracted" => rows.count { |row| row.fetch("disposition") == "extracted" },
            "uninterpreted" => rows.count { |row| row.fetch("disposition") == "uninterpreted" },
            "unsupported" => rows.count { |row| row.fetch("disposition") == "unsupported" },
            "not_scanned" => rows.count { |row| row.fetch("disposition") == "not_scanned" }
          }]
        end,
        "coverage" => coverage.map do |row|
          { "source" => row["source"], "source_class" => row.fetch("source_class", "other"),
            "status" => row["status"], "disposition" => row["disposition"],
            "assertion_count" => row["assertion_count"],
            "uninterpreted_construct_count" => row["uninterpreted_construct_count"] }
        end,
        "limitations" => [
          "The audit checks structure, provenance, source spans, and declared coverage; it does not prove that the extractor understood every node.",
          "Unknown syntax remains in coverage/unsupported_constructs and is never counted as interpreted evidence.",
          "Source hashes, line counts, and commits must be regenerated when the source changes.",
          "Schema validity is necessary but not sufficient for semantic preservation."
        ]
      }
    end

    def evidence_denominators(sources, coverage, evidence)
      target_classes = %w[implementation database rbs]
      target_sources = sources.select { |source| target_classes.include?(source.fetch("source_class", "other")) }
      assertions = evidence.select { |item| item.fetch("class") == "test_expectation" }
      {
        "target_code_sources" => target_sources.length,
        "target_code_lines" => target_sources.sum { |source| source["line_count"].to_i },
        "target_code_scanned_lines" => coverage.select do |row|
          target_classes.include?(row.fetch("source_class", "other")) && row.fetch("disposition") != "not_scanned"
        end.sum do |row|
          sources.find { |source| source.fetch("path") == row.fetch("source") }&.fetch("line_count", 0).to_i
        end,
        "target_code_unscanned_lines" => coverage.select do |row|
          target_classes.include?(row.fetch("source_class", "other")) && row.fetch("disposition") == "not_scanned"
        end.sum do |row|
          sources.find { |source| source.fetch("path") == row.fetch("source") }&.fetch("line_count", 0).to_i
        end,
        "assertions" => assertions.length,
        "rspec_assertions" => assertions.count { |item| item.fetch("kind").start_with?("rspec_") },
        "minitest_assertions" => assertions.count { |item| item.fetch("kind").start_with?("minitest_") },
        "assertions_with_expected" => assertions.count { |item| item.fetch("data", {}).key?("expected") },
        "assertions_with_actual" => assertions.count { |item| item.fetch("data", {}).key?("actual") },
        "assertions_preserved_on_failure" => assertions.count { |item| item.fetch("data", {})["preserved_on_failure"] == true },
        "assertions_marked_unsupported" => assertions.count do |item|
          item.fetch("data", {})["semantic_status"] == "unsupported"
        end
      }
    end

    # ------------------------------------------------------------------
    # #14 runtime observation soundness and non-interference
    # ------------------------------------------------------------------

    # Expected values must survive a failing observation.  This accepts both
    # matcher-audit records and RuntimeObservationExtractor documents.
    def expectation_independence_audit(document)
      expectations = document.fetch("expectations")
      raise InvalidEvidence, "expectations must be an array" unless expectations.is_a?(Array)

      issues = []
      records = expectations.map do |expectation|
        record_issues = []
        if expectation.key?("expected_result") || expectation.key?("observed_result")
          expected = expectation["expected_result"]
          observed = expectation["observed_result"]
          record_issues << "expected result is missing" if !expectation.key?("expected_result")
          record_issues << "observed result is missing" if !expectation.key?("observed_result")
          if expectation["test_passed"] == false && expected == observed
            record_issues << "failed observation overwrote the expected result"
          end
          record_issues << "observation mismatch is not reflected in test_passed" if
            expectation["observation_mismatch"] == true && expectation["test_passed"] != false
        else
          record_issues << "expected extraction is missing" unless expectation.key?("expected")
          record_issues << "actual extraction is missing" unless expectation.key?("actual")
          record_issues << "failure preservation flag is missing" unless expectation["preserved_on_failure"] == true
          record_issues << "expected provenance is missing" unless expectation["expected_provenance"]
          record_issues << "actual provenance is missing" unless expectation["actual_provenance"]
          if expectation["expected"] == expectation["actual"]
            record_issues << "expected and actual extraction are identical"
          end
        end
        issues.concat(record_issues)
        { "index" => expectation["index"], "matcher" => expectation["matcher"],
          "status" => record_issues.empty? ? "preserved" : "invalid",
          "issues" => record_issues }
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_expectation_independence",
        "status" => issues.empty? ? "preserved" : "invalid",
        "issues" => issues.uniq,
        "records" => records,
        "denominators" => {
          "expectations" => expectations.length,
          "preserved" => records.count { |record| record.fetch("status") == "preserved" },
          "invalid" => records.count { |record| record.fetch("status") == "invalid" }
        },
        "limitations" => [
          "The audit checks separation of the extracted fields; it cannot recover an expectation that the source extractor never emitted.",
          "A preserved expectation is still only as trustworthy as the source parser."
        ]
      }
    end

    def event_difference(left, right)
      counts = right.tally
      left.reject do |event|
        next false unless counts.fetch(event, 0).positive?

        counts[event] -= 1
        true
      end
    end

    def named_event?(event, phases)
      return false unless event.is_a?(Hash) && phases.include?(event["phase"])

      name = event["event"] || event["name"]
      name.is_a?(String) && !name.strip.empty?
    end

    def observation_isolation(document)
      required = %w[pre_state observed_events post_state]
      missing = required.reject { |key| document.key?(key) }
      raise InvalidEvidence, "observation record is missing: #{missing.join(', ')}" unless missing.empty?

      issues = []
      status = nil
      if document["observation_status"] == "failed" || document["observation_available"] == false
        status = document["observation_status"] == "failed" ? "failed_observation" : "observation_unavailable"
      end

      if document.key?("observation_status") && !%w[ok observed success].include?(document["observation_status"])
        status ||= "unknown"
      end
      status ||= "unknown" if document.key?("observation_available") && document["observation_available"] != true
      %w[pre_state pre_state_baseline post_state post_state_baseline].each do |key|
        issues << "missing state: #{key}" if document[key].nil?
      end
      %w[observed_events unobserved_events expected in_flight_events expectations].each do |key|
        next if %w[in_flight_events expectations].include?(key) && !document.key?(key)

        issues << "missing or malformed trace: #{key}" unless document[key].is_a?(Array)
      end
      status ||= "incomplete_observation" unless issues.empty?
      pre_same = !document["pre_state"].nil? && document["pre_state"].eql?(document["pre_state_baseline"])
      post_same = !document["post_state"].nil? && document["post_state"].eql?(document["post_state_baseline"])
      check_results = document.key?("results") || document.key?("results_baseline") || document["schema_version"] == 2
      results_same = !document["results"].nil? && document["results"].eql?(document["results_baseline"])
      if check_results && (document["results"].nil? || document["results_baseline"].nil?)
        issues << "missing paired results"
        status ||= "incomplete_observation"
      end
      observed, unobserved, expected, in_flight, expectations =
        %w[observed_events unobserved_events expected in_flight_events expectations].map do |key|
          document[key].is_a?(Array) ? document[key] : []
        end

      incomplete = (observed + unobserved + expected).reject do |event|
        next !event.strip.empty? if event.is_a?(String)

        named_event?(event, %w[in_flight expectation])
      end
      incomplete += in_flight.reject do |event|
        named_event?(event, ["in_flight"])
      end
      incomplete += expectations.reject do |expectation|
        expectation.is_a?(Hash) && expectation["phase"] == "expectation" &&
          expectation["matcher"].is_a?(String) && !expectation["matcher"].strip.empty? && expectation.key?("expected")
      end
      issues << "incomplete_event: event records lack phase or name" unless incomplete.empty?

      expectations_are_events = observed.any? do |event|
        next true if event.is_a?(Hash) && event["phase"] == "expectation"

        name = event.is_a?(Hash) ? (event["event"] || event["name"]) : event
        next false if name.nil?

        expectations.any? do |item|
          item.is_a?(Hash) && (item["event"] == name || item["name"] == name || item["matcher"] == name)
        end
      end
      issues << "expectations are mixed into observed_events" if expectations_are_events

      missing_events = event_difference(expected, observed)
      extra_events = event_difference(observed, expected)
      status ||= if !pre_same || !post_same || (check_results && !results_same)
                   "observer_interference"
                 elsif document["reproducible"] != true
                   "unknown"
                 elsif !incomplete.empty?
                   "incomplete_event"
                 elsif expectations_are_events
                   "expectation_event_mixture"
                 elsif !missing_events.empty?
                   "observed_trace_incomplete"
                 elsif !extra_events.empty?
                   "unexpected_events"
                 elsif !observed.eql?(expected)
                   "event_order_mismatch"
                 elsif !observed.eql?(unobserved)
                   "unobserved_side_effects"
                 else
                   "isolated"
                 end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_observation_isolation",
        "status" => status,
        "issues" => issues,
        "phases" => {
          "pre_state" => document.fetch("pre_state"),
          "in_flight_events" => in_flight,
          "post_state" => document.fetch("post_state"),
          "expectations" => expectations
        },
        "pre_state_equal" => pre_same,
        "post_state_equal" => post_same,
        "results_equal" => check_results ? results_same : nil,
        "observed_equals_unobserved" => document["observed_events"].is_a?(Array) && observed.eql?(document["unobserved_events"]),
        "missing_events" => missing_events,
        "extra_events" => extra_events,
        "incomplete_events" => incomplete,
        "reproducible" => document["reproducible"] == true,
        "limitations" => [
          "The comparison covers the supplied snapshots, paired results when present, and ordered events only.",
          "A non-reproducible record remains unknown even if one run looks isolated.",
          "Events without a phase or name are incomplete, never treated as an empty successful trace.",
          "Anonymized IDs may preserve equality/set relations but not semantic identity."
        ]
      }
    end

    # Cache/memoization/database isolation across repeated evaluations.
    def evaluation_isolation(document)
      evaluations = document.fetch("evaluations")
      raise InvalidEvidence, "evaluations must be a nonempty array" unless evaluations.is_a?(Array) && !evaluations.empty?

      issues = []
      event_sets = []
      evaluations.each_with_index do |evaluation, index|
        label = "evaluation #{index}"
        %w[cache memoization database].each do |key|
          issues << "#{label}: missing #{key} isolation record" unless evaluation[key].is_a?(Hash)
        end
        %w[cache memoization].each do |key|
          record = evaluation[key]
          next unless record.is_a?(Hash)

          counts = record.values_at("entries_before", "entries_after")
          unless counts.all? { |count| count.is_a?(Integer) && count >= 0 }
            issues << "#{label}: missing valid #{key} counts"
          end
          issues << "#{label}: #{key} leak" unless record["cleared"] == true && counts.first == counts.last
        end
        db = evaluation["database"].is_a?(Hash) ? evaluation["database"] : {}
        unless db.values_at("rows_before", "rows_after").all? { |count| count.is_a?(Integer) && count >= 0 } &&
               db.values_at("snapshot_before", "snapshot_after").none?(&:nil?)
          issues << "#{label}: missing database measurements"
        end
        if db["reset"] != true || db["snapshot_before"] != db["snapshot_after"] ||
           db["rows_before"] != db["rows_after"]
          issues << "#{label}: database state leak"
        end
        issues << "#{label}: missing observed events" unless evaluation["observed_events"].is_a?(Array)
        event_sets << Array(evaluation["observed_events"])
      end
      issues << "missing repeat evaluation for reproducibility" if evaluations.length < 2
      if document["schema_version"] == 2 || evaluations.any? { |item| item.key?("result_sha256") }
        digests = evaluations.map { |item| item["result_sha256"] }
        issues << "missing result digest" unless digests.all? { |digest| digest.is_a?(String) && digest.match?(/\A[0-9a-f]{64}\z/) }
        issues << "results are not reproducible" unless digests.uniq.length == 1
      end
      baselines = evaluations.map do |item|
        db = item["database"]
        db.values_at("snapshot_before", "rows_before") if db.is_a?(Hash)
      end
      issues << "database state leak between evaluations" unless baselines.uniq.length == 1
      issues << "repeated evaluations observed different event sets" unless event_sets.uniq.length == 1
      if document.key?("expected_events") && event_sets.first != Array(document["expected_events"])
        issues << "observed events differ from the expected event denominator"
      end
      issues << "evaluation record is not reproducible" unless document["reproducible"] == true

      status = if issues.any? { |issue| issue.include?("missing") }
                 "missing_isolation_record"
               elsif issues.any? { |issue| issue.include?("cache leak") }
                 "cache_leak"
               elsif issues.any? { |issue| issue.include?("memoization leak") }
                 "memoization_leak"
               elsif issues.any? { |issue| issue.include?("database state leak") }
                 "database_leak"
               elsif issues.any? { |issue| issue.include?("different event sets") || issue.include?("not reproducible") }
                 "non_reproducible"
               elsif issues.empty?
                 "isolated"
               else
                 "unknown"
               end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_evaluation_isolation",
        "status" => status,
        "issues" => issues.uniq,
        "evaluations" => evaluations.length,
        "event_sets" => event_sets,
        "limitations" => [
          "The audit checks that each evaluation declares a clean cache, memoization table, and database snapshot; it cannot inspect hidden process-global state.",
          "Equal event sets do not prove equal results unless the expected denominator is independent of the observer."
        ]
      }
    end

    # ID anonymization must preserve equality and set relations, and must not
    # feed into expected/actual values.  If anonymized IDs are used in
    # assertions the audit reports that result independence is not guaranteed.
    def execution_issues(execution, mapping)
      return ["missing execution record"] unless execution.is_a?(Hash)

      issues = []
      steps = execution["sequence"]
      results = execution["observed_results"]
      unless steps.is_a?(Array) && !steps.empty? && results.is_a?(Array) &&
             results.eql?(execution["unobserved_results"]) && results.length == steps.length &&
             results.each_with_index.all? { |row, i| row.is_a?(Hash) && row.fetch("action", nil) == steps[i] }
        issues << "paired execution results differ or do not cover the action sequence"
      end
      original = execution["original_projection"]
      renamed = execution["anonymized_projection"]
      valid = original.is_a?(Array) && !original.empty? && renamed.is_a?(Array) &&
              original.length == renamed.length && original.zip(renamed).all? do |source, target|
        next false unless source.is_a?(Hash) && !source.empty? && target.is_a?(Hash)
        next false unless source.values.any? && source.values.compact.all? { |id| mapping.key?(id) }

        source.transform_values { |id| id.nil? ? nil : mapping.fetch(id) }.eql?(target)
      end
      issues << "execution projection differs from the declared identity mapping" unless valid
      issues
    end

    def anonymization_audit(document)
      mapping = document.fetch("mapping")
      raise InvalidEvidence, "anonymization mapping must be an object" unless mapping.is_a?(Hash)

      issues = []
      anonymized = mapping.values
      issues << "anonymization mapping is not injective" unless anonymized.uniq.length == anonymized.length
      issues << "anonymization values must be nonempty strings" unless anonymized.all? { |value| value.is_a?(String) && !value.empty? }
      original_ids = Array(document["original_ids"])
      issues << "missing original IDs" if original_ids.empty?
      issues << "anonymized IDs overlap the original namespace" unless (mapping.keys & anonymized).empty?
      missing = original_ids.reject { |id| mapping.key?(id) }
      issues << "unmapped original IDs: #{missing.join(', ')}" unless missing.empty?

      equalities = Array(document["equalities"])
      equalities.each do |pair|
        unless pair.is_a?(Array) && pair.length == 2 && pair.all? { |id| mapping.key?(id) }
          issues << "equality requires two mapped IDs"
          next
        end
        left, right = Array(pair)
        mapped_left = mapping[left]
        mapped_right = mapping[right]
        preserved = left == right ? mapped_left == mapped_right : mapped_left != mapped_right
        issues << "equality relation is not preserved for #{left.inspect}/#{right.inspect}" unless preserved
      end

      sets = Array(document["sets"])
      set_results = sets.map do |set|
        name = set["name"] || "unnamed"
        members = Array(set["members"])
        mapped_members = members.map { |member| mapping[member] }
        missing_members = members.reject { |member| mapping.key?(member) }
        issues << "set #{name} has unmapped members: #{missing_members.join(', ')}" unless missing_members.empty?
        issued = mapped_members.compact.uniq.length != members.uniq.length
        issues << "set #{name} collapses distinct members after anonymization" if issued
        { "name" => name, "members" => members.length, "mapped_members" => mapped_members,
          "preserved" => !issued }
      end

      subset_relations = Array(document["subsets"])
      subset_relations.each do |relation|
        unless relation.is_a?(Hash) && %w[subset superset].all? { |key| relation[key].is_a?(Array) }
          issues << "subset relation needs both member lists"
          next
        end
        subset = Array(relation["subset"])
        superset = Array(relation["superset"])
        unless (subset | superset).all? { |member| mapping.key?(member) }
          issues << "subset relation contains unmapped IDs"
          next
        end
        mapped_subset = subset.map { |member| mapping[member] }
        mapped_superset = superset.map { |member| mapping[member] }
        preserved = (subset - superset).empty? == (mapped_subset - mapped_superset).empty?
        issues << "subset relation is not preserved for #{subset.inspect}/#{superset.inspect}" unless preserved
      end

      assertions = document["expectations"]
      unless assertions.is_a?(Array) && !assertions.empty? && assertions.all? { |entry|
        entry.is_a?(Hash) && (entry.key?("expected") || entry.key?("expected_result")) &&
          (entry.key?("actual") || entry.key?("observed_result"))
      }
        issues << "missing paired expected and actual values"
      end
      expectation_values = Array(assertions).flat_map do |expectation|
        expectation.is_a?(Hash) ? expectation.values_at("expected", "actual", "observed_result", "expected_result") : []
      end.compact
      protected_literals = Array(document["protected_literals"]).map(&:to_s)
      leaked_ids = (anonymized | mapping.keys).select do |value|
        expectation_values.any? { |expected| expected.to_s.include?(value.to_s) }
      end
      issues << "anonymized IDs appear in expected/actual values: #{leaked_ids.join(', ')}" unless leaked_ids.empty?
      collisions = anonymized.select { |value| protected_literals.include?(value) }
      issues << "anonymized IDs collide with protected literals: #{collisions.join(', ')}" unless collisions.empty?
      if document.key?("execution") || document["schema_version"] == 2
        issues.concat(execution_issues(document["execution"], mapping))
      end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_anonymization_audit",
        "status" => issues.empty? ? "preserved" : "not_preserved",
        "issues" => issues.uniq,
        "mapping_size" => mapping.length,
        "equalities_checked" => equalities.length,
        "sets" => set_results,
        "assertion_independence" => issues.empty? ? "ids_absent_from_expected_and_actual" : "not_guaranteed",
        "scope_of_independence" => [
          "Equality and set relations are preserved by an injective renaming.",
          "Renaming cannot affect results when expected/actual values do not reference anonymized IDs.",
          "If assertions reference anonymized IDs, results may depend on the renaming and are reported as not guaranteed."
        ],
        "limitations" => [
          "An injective map preserves equality and set membership but not ordering or semantic identity.",
          "The audit only sees the declared expectations, not dynamically generated Ruby values."
        ]
      }
    end
  end
end
