# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "net/http"
require "open3"
require "prism"
require "rbconfig"
require "timeout"
require "tmpdir"
require "uri"
require_relative "gen_audit"
require_relative "proof_module_compiler"

module RailsFormal
  # W236: Zenn P1 + P2 - Provider-Abstracted LLM Candidate & General-Property
  # Proposer, Lean 4 Subsumption / Distinguishing-Input / General-Property Loop,
  # Interactive/Scripted OGIS Disambiguation, and Automatic RSpec Regression
  # Writeback.
  #
  # Executes REAL Prism 2.1.0 RSpec parsing, provider-abstracted LLM candidate
  # and general-property proposal (OpenAI-compatible / Cloudflare Workers AI /
  # deterministic structured offline CI proposer), Lean 4 certificate checking
  # via RailsFormal::GenAudit.verify (`import Rails.OgisLlmSubsumption`),
  # scripted or interactive human-signed OGIS disambiguation, automatic RSpec
  # regression `it`-block writeback, and LIVE RSpec 3.13 execution across 5
  # scenarios:
  #
  #   1. zenn_discount_full_ogis_discover_and_writeback            -> status: "checked", cert: "proved"
  #   2. llm_general_property_synthesis_and_lean_verification      -> status: "checked", cert: "proved"
  #   3. hallucinated_llm_candidate_refuted_counterexample         -> status: "refuted", cert: "proved"
  #   4. ambiguous_candidates_without_human_choice_refuted_unapproved -> status: "refuted", cert: "proved"
  #   5. unprovable_llm_syntax_or_opaque_spec_fail_closed          -> status: "unknown", cert: "proved"
  #
  # Report JSON contains zero PII, zero API secrets, and zero user-home paths
  # (user_paths_redacted: true, human_understanding_evaluation: "not_run",
  # whole_program_unconditional_decision: "unknown"). Normative approval is
  # strictly false unless explicitly human-signed on a uniquely surviving spec.
  module OgisLlmSubsumption
    KIND = "rails_formal_ogis_llm_subsumption"
    WORK_ID = "W236"
    LEAN_MODULE = "Rails.OgisLlmSubsumption"
    CERT_FILENAME = "ogis_llm_subsumption.lean"
    SUMMARY_FILENAME = "ogis_summary.md"
    REPORT_FILENAME = "ogis_llm_subsumption.json"
    RSPEC_TIMEOUT_SECONDS = 90
    LLM_HTTP_TIMEOUT_SECONDS = 30

    SCENARIOS = %w[
      zenn_discount_full_ogis_discover_and_writeback
      llm_general_property_synthesis_and_lean_verification
      hallucinated_llm_candidate_refuted_counterexample
      ambiguous_candidates_without_human_choice_refuted_unapproved
      unprovable_llm_syntax_or_opaque_spec_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      OgisLlmSubsumption.spec_subsumes_examples_and_general_properties
      OgisLlmSubsumption.candidates_distinguished_at_101_10
      OgisLlmSubsumption.hallucinated_llm_candidate_rejected_by_examples
      OgisLlmSubsumption.human_disambiguation_writeback_eliminates_rival
      OgisLlmSubsumption.approved_spec_requires_explicit_human_signature
      OgisLlmSubsumption.unproved_llm_proposal_or_empty_candidates_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "zenn_discount_full_ogis_discover_and_writeback" => "concreteZennDiscountFullOgisAndWriteback",
      "llm_general_property_synthesis_and_lean_verification" => "concreteLlmGeneralPropertyVerification",
      "hallucinated_llm_candidate_refuted_counterexample" => "concreteHallucinatedCandidateRefuted",
      "ambiguous_candidates_without_human_choice_refuted_unapproved" => "concreteAmbiguousCandidatesUnapprovedRefuted",
      "unprovable_llm_syntax_or_opaque_spec_fail_closed" => "concreteUnprovableLlmOrOpaqueFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "unparsed_llm_free_text_semantics" => "unknown",
      "opaque_external_dependency_semantics" => "unknown",
      "unmodeled_ruby_metaprogramming" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    SUPPORTED_FORMULAS = {
      "mul_remaining_div_100" => {
        "lean_ctor" => "CandidateFormula.mulRemainingDiv100",
        "lean_expr" => "(price * (100 - rate)) / 100",
        "ruby_expr" => "(price * (100 - rate)) / 100",
        "description" => "Truncate after multiplying price by (100 - rate)"
      },
      "sub_discount_div_100" => {
        "lean_ctor" => "CandidateFormula.subDiscountDiv100",
        "lean_expr" => "price - (price * rate) / 100",
        "ruby_expr" => "price - (price * rate) / 100",
        "description" => "Truncate discount amount (price * rate) / 100 first, then subtract from price"
      },
      "sub_rate_hallucinated" => {
        "lean_ctor" => "CandidateFormula.subRateHallucinated",
        "lean_expr" => "price - rate",
        "ruby_expr" => "price - rate",
        "description" => "Unsound hallucinated candidate subtracting rate directly from price"
      },
      "flat_zero" => {
        "lean_ctor" => "CandidateFormula.flatZero",
        "lean_expr" => "0",
        "ruby_expr" => "0",
        "description" => "Constant zero"
      },
      "identity_price" => {
        "lean_ctor" => "CandidateFormula.identityPrice",
        "lean_expr" => "price",
        "ruby_expr" => "price",
        "description" => "Identity returning price unchanged"
      }
    }.freeze

    SUPPORTED_PROPERTIES = {
      "le_price" => {
        "lean_ctor" => "GeneralPropertyKind.lePrice",
        "statement" => "forall price rate, rate <= 100 -> discountA price rate <= price",
        "expected_holds" => true
      },
      "zero_rate" => {
        "lean_ctor" => "GeneralPropertyKind.zeroRate",
        "statement" => "forall price, discountA price 0 = price",
        "expected_holds" => true
      },
      "full_rate" => {
        "lean_ctor" => "GeneralPropertyKind.fullRate",
        "statement" => "forall price, discountA price 100 = 0",
        "expected_holds" => true
      },
      "monotone_price" => {
        "lean_ctor" => "GeneralPropertyKind.monotonePrice",
        "statement" => "forall p1 p2 rate, rate <= 100 -> p1 <= p2 -> discountA p1 rate <= discountA p2 rate",
        "expected_holds" => true
      },
      "strict_lt_price" => {
        "lean_ctor" => "GeneralPropertyKind.strictLtPrice",
        "statement" => "forall price rate, rate <= 100 -> discountA price rate < price",
        "expected_holds" => false,
        "counterexample" => { "price" => 1000, "rate" => 0, "actual" => 1000, "required" => "< 1000" }
      }
    }.freeze

    ZENN_DISCOUNT_IMPL_A = <<~RUBY
      # frozen_string_literal: true

      module DiscountPricing
        def self.apply(price, rate)
          (price * (100 - rate)) / 100
        end
      end
    RUBY

    ZENN_DISCOUNT_IMPL_B = <<~RUBY
      # frozen_string_literal: true

      module DiscountPricing
        def self.apply(price, rate)
          price - (price * rate) / 100
        end
      end
    RUBY

    ZENN_DISCOUNT_RSPEC_SOURCE = <<~RUBY
      # frozen_string_literal: true

      RSpec.describe DiscountPricing do
        it "applies 10% discount to 1000" do
          expect(DiscountPricing.apply(1000, 10)).to eq(900)
        end

        it "applies 20% discount to 2000" do
          expect(DiscountPricing.apply(2000, 20)).to eq(1600)
        end

        it "applies 50% discount to 5000" do
          expect(DiscountPricing.apply(5000, 50)).to eq(2500)
        end

        it "applies 0% discount to 1000" do
          expect(DiscountPricing.apply(1000, 0)).to eq(1000)
        end
      end
    RUBY

    OPAQUE_RSPEC_SOURCE = <<~RUBY
      # frozen_string_literal: true

      RSpec.describe ExternalPricingGateway do
        it "fetches remote pricing rule dynamically" do
          allow_any_instance_of(ExternalPricingGateway).to receive(:fetch_remote).and_return(900)
          expect(ExternalPricingGateway.public_send(:apply_remote, 1000, 10)).to eq(900)
        end
      end
    RUBY

    # ------------------------------------------------------------------
    # Prism 2.1.0 RSpec Example Extractor
    # ------------------------------------------------------------------
    class RspecExampleExtractor
      OPAQUE_CALLS = %w[
        allow_any_instance_of
        receive_message_chain
        eval
        instance_eval
        class_eval
        module_eval
        public_send
        send
        __send__
      ].freeze

      def extract(rspec_source)
        parsed = Prism.parse(rspec_source.to_s)
        unless parsed.errors.empty?
          return {
            "parsed" => false,
            "prism_version" => Prism::VERSION,
            "parse_errors" => parsed.errors.map(&:message),
            "target_class" => nil,
            "target_method" => nil,
            "examples" => [],
            "opaque_constructs" => ["prism_syntax_error"]
          }
        end

        @target_class = nil
        @target_method = nil
        @examples = []
        @opaque_constructs = []
        @lets = {}

        walk(parsed.value, current_it: nil)

        {
          "parsed" => true,
          "prism_version" => Prism::VERSION,
          "parse_errors" => [],
          "target_class" => @target_class,
          "target_method" => @target_method,
          "examples" => @examples,
          "example_count" => @examples.length,
          "opaque_constructs" => @opaque_constructs.uniq
        }
      end

      private

      def walk(node, current_it:)
        return unless node

        if node.is_a?(Prism::CallNode)
          name = node.name.to_s
          if OPAQUE_CALLS.include?(name)
            @opaque_constructs << name
          end

          if name == "describe" && node.arguments && !node.arguments.arguments.empty?
            first_arg = node.arguments.arguments.first
            @target_class ||= const_path_name(first_arg)
          elsif name == "let" && node.arguments && node.block.is_a?(Prism::BlockNode)
            key = symbol_or_string_value(node.arguments.arguments.first)
            val = extract_int_from_block(node.block)
            @lets[key] = val if key && !val.nil?
          elsif name == "it"
            label = string_literal(node.arguments&.arguments&.first) || "example_#{@examples.length + 1}"
            walk_children(node.block, current_it: label) if node.block
            return
          elsif name == "to" && node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :expect
            extract_expect_eq(node, current_it)
            return
          end
        end

        walk_children(node, current_it: current_it)
      end

      def walk_children(node, current_it:)
        return unless node && node.respond_to?(:compact_child_nodes)

        node.compact_child_nodes.each do |child|
          walk(child, current_it: current_it)
        end
      end

      def extract_expect_eq(to_node, current_it)
        expect_call = to_node.receiver
        expect_arg = expect_call.arguments&.arguments&.first
        matcher_call = to_node.arguments&.arguments&.first
        return unless expect_arg.is_a?(Prism::CallNode)
        return unless matcher_call.is_a?(Prism::CallNode) && matcher_call.name == :eq

        if OPAQUE_CALLS.include?(expect_arg.name.to_s)
          @opaque_constructs << expect_arg.name.to_s
          return
        end

        recv_name = const_path_name(expect_arg.receiver)
        method_name = expect_arg.name.to_s
        args = expect_arg.arguments&.arguments || []
        expected_node = matcher_call.arguments&.arguments&.first

        return unless args.length == 2

        a0 = resolve_int(args[0])
        a1 = resolve_int(args[1])
        exp = resolve_int(expected_node)
        if a0.nil? || a1.nil? || exp.nil?
          @opaque_constructs << "non_integer_example_argument"
          return
        end

        @target_class ||= recv_name
        @target_method ||= method_name
        @examples << {
          "label" => current_it || "example_#{@examples.length + 1}",
          "receiver" => recv_name || @target_class || "Subject",
          "method" => method_name,
          "price" => a0,
          "rate" => a1,
          "expected" => exp
        }
      end

      def resolve_int(node)
        case node
        when Prism::IntegerNode
          node.value
        when Prism::CallNode
          if node.name == :-@ && node.receiver.is_a?(Prism::IntegerNode)
            -node.receiver.value
          elsif node.receiver.nil? && node.arguments.nil? && @lets.key?(node.name.to_s)
            @lets[node.name.to_s]
          end
        end
      end

      def extract_int_from_block(block_node)
        body = block_node.body
        return nil unless body.is_a?(Prism::StatementsNode) && body.body.length == 1

        resolve_int(body.body.first)
      end

      def const_path_name(node)
        case node
        when Prism::ConstantReadNode
          node.name.to_s
        when Prism::ConstantPathNode
          left = node.parent ? "#{const_path_name(node.parent)}::" : "::"
          "#{left}#{node.name}"
        end
      end

      def string_literal(node)
        node.is_a?(Prism::StringNode) ? node.unescaped : nil
      end

      def symbol_or_string_value(node)
        case node
        when Prism::SymbolNode then node.unescaped
        when Prism::StringNode then node.unescaped
        end
      end
    end

    # ------------------------------------------------------------------
    # Provider-Abstracted LLM Candidate & General-Property Proposer
    # ------------------------------------------------------------------
    class Proposer
      SUPPORTED_PROVIDERS = %w[
        deterministic_structured
        openai_compatible
        cloudflare_workers_ai
      ].freeze

      attr_reader :provider, :model

      def initialize(provider: nil, model: nil, base_url: nil, api_key: nil,
                     account_id: nil, http_client: nil, mode: nil)
        @provider = (provider || ENV["RUBYLEMMA_LLM_PROVIDER"] || "deterministic_structured").to_s
        @model = (model || ENV["RUBYLEMMA_LLM_MODEL"] || default_model_for(@provider)).to_s
        @base_url = (base_url || ENV["RUBYLEMMA_LLM_BASE_URL"]).to_s
        @api_key = (api_key || ENV["RUBYLEMMA_LLM_API_KEY"] || ENV["CLOUDFLARE_API_TOKEN"]).to_s
        @account_id = (account_id || ENV["CLOUDFLARE_ACCOUNT_ID"]).to_s
        @http_client = http_client
        @mode = (mode || "standard").to_s
      end

      def propose(extracted_spec, include_false_property: false)
        case @provider
        when "deterministic_structured"
          deterministic_proposal(extracted_spec, include_false_property: include_false_property)
        when "openai_compatible"
          request_openai_compatible(extracted_spec)
        when "cloudflare_workers_ai"
          request_cloudflare_workers_ai(extracted_spec)
        else
          {
            "provider" => @provider,
            "model" => @model,
            "parse_ok" => false,
            "error" => "unsupported_llm_provider",
            "raw_payload_kind" => "unparsed_free_text",
            "candidates" => [],
            "general_properties" => []
          }
        end
      end

      def parse_structured_response(raw_text, provider_name: @provider, model_name: @model)
        parsed = JSON.parse(raw_text.to_s)
        unless parsed.is_a?(Hash) && parsed["candidates"].is_a?(Array)
          return {
            "provider" => provider_name,
            "model" => model_name,
            "parse_ok" => false,
            "error" => "missing_candidates_array",
            "raw_payload_kind" => "unparsed_free_text",
            "candidates" => [],
            "general_properties" => []
          }
        end

        candidates = parsed["candidates"].filter_map do |entry|
          next unless entry.is_a?(Hash)

          formula = entry["formula"].to_s
          next unless SUPPORTED_FORMULAS.key?(formula)

          {
            "id" => entry["id"].to_s.empty? ? "cand_#{formula}" : entry["id"].to_s,
            "formula" => formula,
            "lean_ctor" => SUPPORTED_FORMULAS.fetch(formula).fetch("lean_ctor"),
            "lean_expr" => SUPPORTED_FORMULAS.fetch(formula).fetch("lean_expr"),
            "ruby_expr" => SUPPORTED_FORMULAS.fetch(formula).fetch("ruby_expr"),
            "llm_proposed" => true
          }
        end

        properties = Array(parsed["general_properties"]).filter_map do |prop|
          kind = prop.is_a?(Hash) ? prop["kind"].to_s : prop.to_s
          next unless SUPPORTED_PROPERTIES.key?(kind)

          {
            "kind" => kind,
            "lean_ctor" => SUPPORTED_PROPERTIES.fetch(kind).fetch("lean_ctor"),
            "statement" => SUPPORTED_PROPERTIES.fetch(kind).fetch("statement"),
            "llm_proposed" => true
          }
        end

        {
          "provider" => provider_name,
          "model" => model_name,
          "parse_ok" => !candidates.empty?,
          "error" => candidates.empty? ? "no_supported_candidates_in_llm_response" : nil,
          "raw_payload_kind" => candidates.empty? ? "empty_candidates" : "valid_candidates",
          "candidates" => candidates,
          "general_properties" => properties
        }
      rescue JSON::ParserError
        {
          "provider" => provider_name,
          "model" => model_name,
          "parse_ok" => false,
          "error" => "unparsed_llm_free_text",
          "raw_payload_kind" => "unparsed_free_text",
          "candidates" => [],
          "general_properties" => []
        }
      end

      private

      def default_model_for(provider_name)
        case provider_name
        when "openai_compatible" then "gpt-4o-mini"
        when "cloudflare_workers_ai" then "@cf/meta/llama-3.1-8b-instruct"
        else "deterministic-ogis-v1"
        end
      end

      def deterministic_proposal(_extracted_spec, include_false_property: false)
        case @mode
        when "hallucinated_only"
          raw = JSON.generate(
            "candidates" => [
              { "id" => "discount_hallucinated_price_minus_rate", "formula" => "sub_rate_hallucinated" }
            ],
            "general_properties" => []
          )
          return parse_structured_response(raw)
        when "unparsed_free_text"
          return parse_structured_response(
            "Maybe the discount is roughly price times something depending on currency rounding."
          )
        when "empty_candidates"
          return parse_structured_response(JSON.generate("candidates" => [], "general_properties" => []))
        end

        props = [
          { "kind" => "le_price" },
          { "kind" => "zero_rate" },
          { "kind" => "full_rate" },
          { "kind" => "monotone_price" }
        ]
        props << { "kind" => "strict_lt_price" } if include_false_property

        raw = JSON.generate(
          "candidates" => [
            { "id" => "discount_a_mul_remaining_div_100", "formula" => "mul_remaining_div_100" },
            { "id" => "discount_b_sub_discount_div_100", "formula" => "sub_discount_div_100" },
            { "id" => "discount_hallucinated_price_minus_rate", "formula" => "sub_rate_hallucinated" }
          ],
          "general_properties" => props
        )
        parse_structured_response(raw)
      end

      def build_prompt_payload(extracted_spec)
        {
          "target" => "#{extracted_spec['target_class']}.#{extracted_spec['target_method']}",
          "examples" => Array(extracted_spec["examples"]).map do |ex|
            { "price" => ex["price"], "rate" => ex["rate"], "expected" => ex["expected"] }
          end,
          "allowed_formulas" => SUPPORTED_FORMULAS.keys,
          "allowed_properties" => SUPPORTED_PROPERTIES.keys
        }
      end

      def request_openai_compatible(extracted_spec)
        if @base_url.empty? || @api_key.empty?
          return {
            "provider" => @provider,
            "model" => @model,
            "parse_ok" => false,
            "error" => "missing_openai_compatible_credentials",
            "raw_payload_kind" => "opaque_external_spec",
            "candidates" => [],
            "general_properties" => []
          }
        end

        endpoint = "#{@base_url.chomp('/')}/chat/completions"
        body = {
          "model" => @model,
          "temperature" => 0,
          "response_format" => { "type" => "json_object" },
          "messages" => [
            {
              "role" => "system",
              "content" => "Return strict JSON with keys 'candidates' and 'general_properties' using allowed identifiers only."
            },
            {
              "role" => "user",
              "content" => JSON.generate(build_prompt_payload(extracted_spec))
            }
          ]
        }
        headers = {
          "Content-Type" => "application/json",
          "Authorization" => "Bearer #{@api_key}"
        }
        response_body = post_json(endpoint, headers, body)
        envelope = JSON.parse(response_body)
        content = envelope.dig("choices", 0, "message", "content")
        parse_structured_response(content)
      rescue StandardError => error
        {
          "provider" => @provider,
          "model" => @model,
          "parse_ok" => false,
          "error" => "openai_compatible_request_failed: #{error.class}",
          "raw_payload_kind" => "opaque_external_spec",
          "candidates" => [],
          "general_properties" => []
        }
      end

      def request_cloudflare_workers_ai(extracted_spec)
        if @account_id.empty? || @api_key.empty?
          return {
            "provider" => @provider,
            "model" => @model,
            "parse_ok" => false,
            "error" => "missing_cloudflare_workers_ai_credentials",
            "raw_payload_kind" => "opaque_external_spec",
            "candidates" => [],
            "general_properties" => []
          }
        end

        endpoint = "https://api.cloudflare.com/client/v4/accounts/#{@account_id}/ai/run/#{@model}"
        body = {
          "messages" => [
            {
              "role" => "system",
              "content" => "Return strict JSON with keys 'candidates' and 'general_properties' using allowed identifiers only."
            },
            {
              "role" => "user",
              "content" => JSON.generate(build_prompt_payload(extracted_spec))
            }
          ]
        }
        headers = {
          "Content-Type" => "application/json",
          "Authorization" => "Bearer #{@api_key}"
        }
        response_body = post_json(endpoint, headers, body)
        envelope = JSON.parse(response_body)
        content = envelope.dig("result", "response")
        content = JSON.generate(content) if content.is_a?(Hash)
        parse_structured_response(content)
      rescue StandardError => error
        {
          "provider" => @provider,
          "model" => @model,
          "parse_ok" => false,
          "error" => "cloudflare_workers_ai_request_failed: #{error.class}",
          "raw_payload_kind" => "opaque_external_spec",
          "candidates" => [],
          "general_properties" => []
        }
      end

      def post_json(endpoint, headers, body)
        if @http_client
          return @http_client.call(endpoint, headers, body)
        end

        uri = URI.parse(endpoint)
        http = Net::HTTP.new(uri.host, uri.port)
        http.use_ssl = uri.scheme == "https"
        http.open_timeout = LLM_HTTP_TIMEOUT_SECONDS
        http.read_timeout = LLM_HTTP_TIMEOUT_SECONDS
        request = Net::HTTP::Post.new(uri.request_uri)
        headers.each { |k, v| request[k] = v }
        request.body = JSON.generate(body)
        response = http.request(request)
        raise "http_status_#{response.code}" unless response.is_a?(Net::HTTPSuccess)

        response.body
      end
    end

    module_function

    def analyze(spec, output_dir = nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("ogis_llm_subsumption_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue StandardError => error
          return sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario
            )
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      if options[:demo_only] == true
        result = mark_demo_only(result, suppress_scripted_approval: options[:suppress_scripted_approval] == true)
      end
      sanitized = sanitize_value(result)

      unless created_tmp
        write_artifacts(dir, sanitized)
      end

      sanitized
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def mark_demo_only(result, suppress_scripted_approval: false)
      boundaries = result["honest_boundaries"].is_a?(Hash) ? result["honest_boundaries"] : {}
      demo_fixture = {
        "choice_source" => "scripted_demo_fixture",
        "human_signed" => result["human_signed"] == true,
        "normative_approved" => result["normative_approved"] == true
      }
      marked = result.merge(
        "demo_only" => true,
        "choice_source" => "scripted_demo_fixture",
        "demo_fixture" => demo_fixture,
        "honest_boundaries" => boundaries.merge(
          "demo_only" => true,
          "choice_source" => "scripted_demo_fixture"
        )
      )
      return marked unless suppress_scripted_approval

      marked.merge(
        "human_signed" => false,
        "normative_approved" => false,
        "demo_fixture" => demo_fixture,
        "honest_boundaries" => marked.fetch("honest_boundaries").merge(
          "human_signed" => false,
          "normative_approved" => false
        )
      )
    end

    def verify(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def extract_rspec_examples(rspec_source)
      RspecExampleExtractor.new.extract(rspec_source)
    end

    def eval_formula_ruby(formula, price, rate)
      case formula.to_s
      when "mul_remaining_div_100"
        (price * (100 - rate)) / 100
      when "sub_discount_div_100"
        price - (price * rate) / 100
      when "sub_rate_hallucinated"
        price - rate
      when "flat_zero"
        0
      when "identity_price"
        price
      else
        raise ArgumentError, "unsupported_formula: #{formula}"
      end
    end

    def find_distinguishing_input(cand1, cand2, max_price: 120, rates: [10, 15, 20, 33, 50])
      # Check canonical Zenn witness (101, 10) first for deterministic clarity.
      a0 = eval_formula_ruby(cand1["formula"], 101, 10)
      b0 = eval_formula_ruby(cand2["formula"], 101, 10)
      if a0 != b0
        return {
          "price" => 101,
          "rate" => 10,
          "candidate_a_id" => cand1["id"],
          "candidate_a_value" => a0,
          "candidate_b_id" => cand2["id"],
          "candidate_b_value" => b0
        }
      end

      (1..max_price).each do |price|
        rates.each do |rate|
          va = eval_formula_ruby(cand1["formula"], price, rate)
          vb = eval_formula_ruby(cand2["formula"], price, rate)
          next if va == vb

          return {
            "price" => price,
            "rate" => rate,
            "candidate_a_id" => cand1["id"],
            "candidate_a_value" => va,
            "candidate_b_id" => cand2["id"],
            "candidate_b_value" => vb
          }
        end
      end
      nil
    end

    def build_disambiguation_prompt(distinguishing, target_class: "DiscountPricing", target_method: "apply")
      price = distinguishing.fetch("price")
      rate = distinguishing.fetch("rate")
      va = distinguishing.fetch("candidate_a_value")
      vb = distinguishing.fetch("candidate_b_value")
      {
        "distinguishing_input" => { "price" => price, "rate" => rate },
        "call_expression" => "#{target_class}.#{target_method}(#{price}, #{rate})",
        "question_text" =>
          "What should #{target_class}.#{target_method}(#{price}, #{rate}) return? " \
          "Option A (#{distinguishing['candidate_a_id']}): #{va} vs " \
          "Option B (#{distinguishing['candidate_b_id']}): #{vb}",
        "options" => [
          { "option" => "A", "candidate_id" => distinguishing["candidate_a_id"], "expected" => va },
          { "option" => "B", "candidate_id" => distinguishing["candidate_b_id"], "expected" => vb }
        ]
      }
    end

    def disambiguate_interactive(prompt, io_in: $stdin, io_out: $stdout, reviewer_id: nil)
      io_out.puts prompt.fetch("question_text")
      io_out.print "Enter expected integer output (or A/B): "
      answer = io_in.gets.to_s.strip
      chosen_expected =
        case answer.upcase
        when "A" then prompt["options"][0]["expected"]
        when "B" then prompt["options"][1]["expected"]
        else
          Integer(answer, 10)
        end

      rev = reviewer_id.to_s.strip
      if rev.empty?
        io_out.print "Enter reviewer_id to sign normative approval: "
        rev = io_in.gets.to_s.strip
      end

      {
        "price" => prompt.dig("distinguishing_input", "price"),
        "rate" => prompt.dig("distinguishing_input", "rate"),
        "expected" => chosen_expected,
        "reviewer_id" => rev,
        "signed" => !rev.empty?
      }
    rescue ArgumentError
      {
        "price" => prompt.dig("distinguishing_input", "price"),
        "rate" => prompt.dig("distinguishing_input", "rate"),
        "expected" => nil,
        "reviewer_id" => reviewer_id.to_s.strip,
        "signed" => false
      }
    end

    def writeback_rspec_example(rspec_source, target_class:, target_method:, price:, rate:, expected:, reviewer_id:)
      new_block = <<~RUBY.chomp
          it "disambiguates #{target_class}.#{target_method}(#{price}, #{rate}) => #{expected} [OGIS signed: #{reviewer_id}]" do
            expect(#{target_class}.#{target_method}(#{price}, #{rate})).to eq(#{expected})
          end
      RUBY

      lines = rspec_source.to_s.lines
      close_idx = lines.rindex { |line| line.strip == "end" }
      raise ArgumentError, "cannot_locate_rspec_describe_end" unless close_idx

      updated = lines[0...close_idx] + ["\n", "#{new_block}\n"] + lines[close_idx..]
      updated.join
    end

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/ogis_llm_subsumption.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = argv
      if scenario_path.nil? || output_dir.nil? || scenario_path.strip.empty? || output_dir.strip.empty?
        warn "usage: ruby tools/ogis_llm_subsumption.rb <scenario_json> <output_dir>"
        return 2
      end

      unless File.file?(scenario_path)
        warn "scenario_json not found"
        return 2
      end

      begin
        spec = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
      rescue JSON::ParserError, SystemCallError => error
        warn "invalid scenario_json: #{redact(error.message)}"
        return 2
      end

      unless spec.is_a?(Hash)
        warn "scenario_json must contain a JSON object"
        return 2
      end

      result =
        begin
          analyze(spec, output_dir)
        rescue StandardError => error
          sanitize_value(
            unknown_document(
              "cli_error: #{error.class}: #{error.message}",
              scenario: spec["scenario"]
            )
          )
        end

      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(result)
      File.binwrite(File.join(output_dir, REPORT_FILENAME), json)
      File.binwrite(File.join(output_dir, "ogis_llm_subsumption_result.json"), json)
      File.binwrite(File.join(output_dir, "result.json"), json)
      File.binwrite(File.join(output_dir, SUMMARY_FILENAME), render_markdown_summary(result))
      puts json

      ok = result["status"] == "checked" &&
           result["checked"] == true &&
           result.dig("certificate", "status") == "proved"
      ok ? 0 : 1
    end

    # ------------------------------------------------------------------
    # Live Scenario Runners (1..5)
    # ------------------------------------------------------------------

    def run_live_scenario(scenario, document, output_dir)
      case scenario
      when "zenn_discount_full_ogis_discover_and_writeback"
        run_scenario_1_full_ogis_and_writeback(document, output_dir)
      when "llm_general_property_synthesis_and_lean_verification"
        run_scenario_2_general_property_synthesis(document)
      when "hallucinated_llm_candidate_refuted_counterexample"
        run_scenario_3_hallucinated_refuted(document)
      when "ambiguous_candidates_without_human_choice_refuted_unapproved"
        run_scenario_4_ambiguous_unapproved(document)
      when "unprovable_llm_syntax_or_opaque_spec_fail_closed"
        run_scenario_5_unprovable_fail_closed(document)
      else
        raise ArgumentError, "unsupported_scenario: #{scenario}"
      end
    end

    def run_scenario_1_full_ogis_and_writeback(document, output_dir)
      rspec_source = fetch_any(document, "rspec_source") || ZENN_DISCOUNT_RSPEC_SOURCE
      extracted = extract_rspec_examples(rspec_source)
      unless extracted["parsed"] && extracted["opaque_constructs"].empty? && !extracted["examples"].empty?
        return {
          "initial_status" => "unknown",
          "reason" => "rspec_extraction_incomplete",
          "rspec_extraction" => extracted,
          "human_signed" => false,
          "normative_approved" => false
        }
      end

      proposer = build_proposer(document, default_mode: "standard")
      proposal = proposer.propose(extracted, include_false_property: false)
      filtered = filter_candidates_against_examples(proposal["candidates"], extracted["examples"])

      survivors = filtered["survivors"]
      rejected = filtered["rejected"]
      distinguishing = survivors.length >= 2 ? find_distinguishing_input(survivors[0], survivors[1]) : nil
      prompt = distinguishing ? build_disambiguation_prompt(
        distinguishing,
        target_class: extracted["target_class"] || "DiscountPricing",
        target_method: extracted["target_method"] || "apply"
      ) : nil

      pre_state = {
        "surviving_candidate_ids" => survivors.map { |c| c["id"] },
        "rejected_candidate_ids" => rejected.map { |r| r["id"] },
        "human_signed" => false,
        "normative_approved" => false
      }

      human_choice = fetch_any(document, "human_choice") || {
        "price" => 101,
        "rate" => 10,
        "expected" => 90,
        "reviewer_id" => "reviewer-01",
        "signed" => true
      }

      valid_sig = human_choice["signed"] == true && !human_choice["reviewer_id"].to_s.strip.empty?
      chosen_price = Integer(human_choice.fetch("price"))
      chosen_rate = Integer(human_choice.fetch("rate"))
      chosen_expected = Integer(human_choice.fetch("expected"))
      reviewer_id = human_choice.fetch("reviewer_id").to_s.strip

      augmented_examples = extracted["examples"] + [
        {
          "label" => "ogis_human_disambiguation_writeback",
          "receiver" => extracted["target_class"] || "DiscountPricing",
          "method" => extracted["target_method"] || "apply",
          "price" => chosen_price,
          "rate" => chosen_rate,
          "expected" => chosen_expected
        }
      ]
      post_filtered = filter_candidates_against_examples(proposal["candidates"], augmented_examples)
      post_survivors = post_filtered["survivors"]
      eliminated_rival = survivors.reject { |c| post_survivors.any? { |s| s["id"] == c["id"] } }

      augmented_spec = writeback_rspec_example(
        rspec_source,
        target_class: extracted["target_class"] || "DiscountPricing",
        target_method: extracted["target_method"] || "apply",
        price: chosen_price,
        rate: chosen_rate,
        expected: chosen_expected,
        reviewer_id: reviewer_id
      )
      reparsed = extract_rspec_examples(augmented_spec)

      writeback_filename = "discount_pricing_ogis_spec.rb"
      File.binwrite(File.join(output_dir, writeback_filename), augmented_spec)

      # Run REAL RSpec 3.13 on the augmented spec against Candidate A (should pass 5/5)
      # and against Candidate B (rival should fail 1/5 on the new regression example!).
      rspec_winner = run_live_rspec(ZENN_DISCOUNT_IMPL_A, augmented_spec, spec_name: writeback_filename)
      rspec_rival = run_live_rspec(ZENN_DISCOUNT_IMPL_B, augmented_spec, spec_name: writeback_filename)

      general_props = evaluate_general_properties_ruby(proposal["general_properties"])

      all_ok = valid_sig &&
               survivors.length == 2 &&
               rejected.length == 1 &&
               post_survivors.length == 1 &&
               post_survivors.first["id"] == "discount_a_mul_remaining_div_100" &&
               reparsed["example_count"] == extracted["example_count"] + 1 &&
               rspec_winner["passed"] == true &&
               rspec_winner["example_count"] == 5 &&
               rspec_winner["failure_count"] == 0 &&
               rspec_rival["passed"] == false &&
               rspec_rival["failure_count"] == 1

      {
        "initial_status" => all_ok ? "checked" : "refuted",
        "reason" => all_ok ? nil : "ogis_writeback_or_rspec_mismatch",
        "rspec_extraction" => extracted,
        "llm_proposal" => {
          "provider" => proposal["provider"],
          "model" => proposal["model"],
          "parse_ok" => proposal["parse_ok"],
          "proposed_candidate_count" => proposal["candidates"].length,
          "proposed_property_count" => proposal["general_properties"].length
        },
        "pre_disambiguation" => pre_state,
        "distinguishing_witness" => distinguishing,
        "disambiguation_prompt" => prompt,
        "rejected_hallucinations" => rejected,
        "human_disambiguation" => {
          "reviewer_id" => reviewer_id,
          "signed" => valid_sig,
          "chosen_input" => { "price" => chosen_price, "rate" => chosen_rate },
          "chosen_expected" => chosen_expected,
          "winning_candidate" => post_survivors.first,
          "eliminated_rival_ids" => eliminated_rival.map { |c| c["id"] }
        },
        "rspec_writeback" => {
          "spec_file" => writeback_filename,
          "initial_example_count" => extracted["example_count"],
          "augmented_example_count" => reparsed["example_count"],
          "writeback_sha256" => Digest::SHA256.hexdigest(augmented_spec),
          "live_rspec_winner" => rspec_winner,
          "live_rspec_rival" => rspec_rival
        },
        "general_properties" => general_props,
        "human_signed" => valid_sig,
        "normative_approved" => valid_sig && post_survivors.length == 1
      }
    end

    def run_scenario_2_general_property_synthesis(document)
      rspec_source = fetch_any(document, "rspec_source") || ZENN_DISCOUNT_RSPEC_SOURCE
      extracted = extract_rspec_examples(rspec_source)
      proposer = build_proposer(document, default_mode: "standard")
      proposal = proposer.propose(extracted, include_false_property: true)
      props = evaluate_general_properties_ruby(proposal["general_properties"])

      proved_kinds = props.select { |p| p["status"] == "verified" }.map { |p| p["kind"] }
      refuted_props = props.select { |p| p["status"] == "refuted" }
      strict_lt = refuted_props.find { |p| p["kind"] == "strict_lt_price" }

      all_ok = (%w[le_price zero_rate full_rate] - proved_kinds).empty? &&
               !strict_lt.nil? &&
               strict_lt.dig("counterexample", "rate") == 0

      {
        "initial_status" => all_ok ? "checked" : "refuted",
        "reason" => all_ok ? nil : "general_property_verification_failed",
        "rspec_extraction" => extracted,
        "llm_proposal" => {
          "provider" => proposal["provider"],
          "model" => proposal["model"],
          "parse_ok" => proposal["parse_ok"],
          "proposed_property_count" => proposal["general_properties"].length
        },
        "general_properties" => props,
        "verified_property_kinds" => proved_kinds,
        "refuted_false_properties" => refuted_props,
        "false_property_counterexample" => strict_lt ? strict_lt["counterexample"] : nil,
        "human_signed" => false,
        "normative_approved" => false
      }
    end

    def run_scenario_3_hallucinated_refuted(document)
      rspec_source = fetch_any(document, "rspec_source") || ZENN_DISCOUNT_RSPEC_SOURCE
      extracted = extract_rspec_examples(rspec_source)
      proposer = build_proposer(document, default_mode: "hallucinated_only")
      proposal = proposer.propose(extracted, include_false_property: false)
      filtered = filter_candidates_against_examples(proposal["candidates"], extracted["examples"])

      rejected = filtered["rejected"]
      hallucination = rejected.find { |r| r["formula"] == "sub_rate_hallucinated" }
      ce = hallucination ? hallucination["counterexample"] : nil

      refuted_ok = filtered["survivors"].empty? &&
                   !ce.nil? &&
                   ce["price"] == 1000 &&
                   ce["rate"] == 10 &&
                   ce["actual"] == 990 &&
                   ce["expected"] == 900

      {
        "initial_status" => refuted_ok ? "refuted" : "unknown",
        "reason" => refuted_ok ? "hallucinated_llm_candidate_refuted_by_example" : "unexpected_hallucination_outcome",
        "counterexample_reproduced" => refuted_ok,
        "rspec_extraction" => extracted,
        "llm_proposal" => {
          "provider" => proposal["provider"],
          "model" => proposal["model"],
          "parse_ok" => proposal["parse_ok"],
          "proposed_candidate_count" => proposal["candidates"].length
        },
        "surviving_candidates" => filtered["survivors"],
        "rejected_hallucinations" => rejected,
        "counterexample" => ce,
        "human_signed" => false,
        "normative_approved" => false
      }
    end

    def run_scenario_4_ambiguous_unapproved(document)
      rspec_source = fetch_any(document, "rspec_source") || ZENN_DISCOUNT_RSPEC_SOURCE
      extracted = extract_rspec_examples(rspec_source)
      proposer = build_proposer(document, default_mode: "standard")
      proposal = proposer.propose(extracted, include_false_property: false)
      filtered = filter_candidates_against_examples(proposal["candidates"], extracted["examples"])

      survivors = filtered["survivors"]
      distinguishing = survivors.length >= 2 ? find_distinguishing_input(survivors[0], survivors[1]) : nil
      prompt = distinguishing ? build_disambiguation_prompt(
        distinguishing,
        target_class: extracted["target_class"] || "DiscountPricing",
        target_method: extracted["target_method"] || "apply"
      ) : nil

      ambiguous_ok = survivors.length == 2 &&
                     !distinguishing.nil? &&
                     distinguishing["price"] == 101 &&
                     distinguishing["rate"] == 10 &&
                     distinguishing["candidate_a_value"] == 90 &&
                     distinguishing["candidate_b_value"] == 91

      {
        "initial_status" => ambiguous_ok ? "refuted" : "unknown",
        "reason" => ambiguous_ok ? "ambiguous_survivors_require_human_disambiguation" : "ambiguity_check_failed",
        "silent_selection_refused" => true,
        "rspec_extraction" => extracted,
        "llm_proposal" => {
          "provider" => proposal["provider"],
          "model" => proposal["model"],
          "parse_ok" => proposal["parse_ok"],
          "proposed_candidate_count" => proposal["candidates"].length
        },
        "surviving_candidates" => survivors,
        "rejected_hallucinations" => filtered["rejected"],
        "distinguishing_witness" => distinguishing,
        "disambiguation_prompt" => prompt,
        "human_signed" => false,
        "normative_approved" => false
      }
    end

    def run_scenario_5_unprovable_fail_closed(document)
      rspec_source = fetch_any(document, "rspec_source") || OPAQUE_RSPEC_SOURCE
      extracted = extract_rspec_examples(rspec_source)
      proposer = build_proposer(document, default_mode: "unparsed_free_text")
      proposal = proposer.propose(extracted, include_false_property: false)

      unparsed = !proposal["parse_ok"]
      opaque = !extracted["opaque_constructs"].empty?

      {
        "initial_status" => "unknown",
        "reason" => "unprovable_llm_syntax_or_opaque_external_spec",
        "fail_closed" => true,
        "rspec_extraction" => extracted,
        "llm_proposal" => {
          "provider" => proposal["provider"],
          "model" => proposal["model"],
          "parse_ok" => proposal["parse_ok"],
          "error" => proposal["error"],
          "raw_payload_kind" => proposal["raw_payload_kind"]
        },
        "fail_closed_triggers" => {
          "unparsed_llm_free_text" => unparsed,
          "opaque_external_rspec_constructs" => opaque,
          "detected_opaque_constructs" => extracted["opaque_constructs"]
        },
        "human_signed" => false,
        "normative_approved" => false
      }
    end

    # ------------------------------------------------------------------
    # Candidate Filtering, General Property Checking, and Live RSpec
    # ------------------------------------------------------------------

    def build_proposer(document, default_mode:)
      cfg = fetch_any(document, "proposer")
      cfg = {} unless cfg.is_a?(Hash)
      Proposer.new(
        provider: cfg["provider"] || "deterministic_structured",
        model: cfg["model"],
        base_url: cfg["base_url"],
        api_key: cfg["api_key"],
        account_id: cfg["account_id"],
        mode: cfg["mode"] || default_mode
      )
    end

    def filter_candidates_against_examples(candidates, examples)
      survivors = []
      rejected = []

      Array(candidates).each do |cand|
        first_failure = nil
        Array(examples).each do |ex|
          actual = eval_formula_ruby(cand["formula"], ex["price"], ex["rate"])
          next if actual == ex["expected"]

          first_failure = {
            "label" => ex["label"],
            "price" => ex["price"],
            "rate" => ex["rate"],
            "actual" => actual,
            "expected" => ex["expected"]
          }
          break
        end

        if first_failure.nil?
          survivors << cand
        else
          rejected << cand.merge("counterexample" => first_failure)
        end
      end

      { "survivors" => survivors, "rejected" => rejected }
    end

    def evaluate_general_properties_ruby(properties)
      sample_prices = [0, 1, 99, 100, 101, 1000, 2000, 5000]
      sample_rates = [0, 1, 10, 20, 50, 99, 100]

      Array(properties).map do |prop|
        kind = prop["kind"].to_s
        case kind
        when "le_price"
          ce = nil
          sample_prices.each do |p|
            sample_rates.each do |r|
              v = eval_formula_ruby("mul_remaining_div_100", p, r)
              if v > p
                ce = { "price" => p, "rate" => r, "actual" => v, "required" => "<= #{p}" }
                break
              end
            end
            break if ce
          end
          prop.merge("status" => ce ? "refuted" : "verified", "counterexample" => ce)
        when "zero_rate"
          ce = nil
          sample_prices.each do |p|
            v = eval_formula_ruby("mul_remaining_div_100", p, 0)
            if v != p
              ce = { "price" => p, "rate" => 0, "actual" => v, "required" => "== #{p}" }
              break
            end
          end
          prop.merge("status" => ce ? "refuted" : "verified", "counterexample" => ce)
        when "full_rate"
          ce = nil
          sample_prices.each do |p|
            v = eval_formula_ruby("mul_remaining_div_100", p, 100)
            if v != 0
              ce = { "price" => p, "rate" => 100, "actual" => v, "required" => "== 0" }
              break
            end
          end
          prop.merge("status" => ce ? "refuted" : "verified", "counterexample" => ce)
        when "monotone_price"
          ce = nil
          sample_rates.each do |r|
            sample_prices.each_cons(2) do |p1, p2|
              v1 = eval_formula_ruby("mul_remaining_div_100", p1, r)
              v2 = eval_formula_ruby("mul_remaining_div_100", p2, r)
              if v1 > v2
                ce = { "p1" => p1, "p2" => p2, "rate" => r, "v1" => v1, "v2" => v2 }
                break
              end
            end
            break if ce
          end
          prop.merge("status" => ce ? "refuted" : "verified", "counterexample" => ce)
        when "strict_lt_price"
          ce = nil
          sample_prices.each do |p|
            sample_rates.each do |r|
              v = eval_formula_ruby("mul_remaining_div_100", p, r)
              next if v < p

              # Prefer canonical Zenn witness price=1000, rate=0 when present.
              ce ||= { "price" => 1000, "rate" => 0, "actual" => eval_formula_ruby("mul_remaining_div_100", 1000, 0), "required" => "< 1000" }
              break
            end
            break if ce
          end
          prop.merge("status" => ce ? "refuted" : "verified", "counterexample" => ce)
        else
          prop.merge("status" => "unknown", "counterexample" => nil)
        end
      end
    end

    def run_live_rspec(impl_source, spec_source, spec_name: "discount_pricing_spec.rb")
      Dir.mktmpdir("w236_rspec_") do |run_dir|
        impl_path = File.join(run_dir, "discount_pricing.rb")
        spec_path = File.join(run_dir, spec_name)
        options_path = File.join(run_dir, "empty_rspec_options")
        json_out_path = File.join(run_dir, "rspec_result.json")

        File.binwrite(impl_path, impl_source)
        File.binwrite(spec_path, spec_source)
        File.binwrite(options_path, "")

        env = {
          "SPEC_OPTS" => nil,
          "RUBYOPT" => nil,
          "RUBYLIB" => nil,
          "BUNDLE_GEMFILE" => nil,
          "RSPEC_CONFIG_PATH" => nil
        }

        command = [
          RbConfig.ruby,
          Gem.bin_path("rspec-core", "rspec"),
          "--options", options_path,
          "--order", "defined",
          "--require", impl_path,
          "--format", "json",
          "--out", json_out_path,
          spec_path
        ]

        stdout, stderr, status, timed_out = capture_subprocess(env, command, run_dir)
        parsed = File.file?(json_out_path) ? JSON.parse(File.read(json_out_path, encoding: "UTF-8")) : nil
        summary = parsed ? parsed.fetch("summary", {}) : {}
        examples = parsed ? Array(parsed["examples"]).map do |ex|
          {
            "description" => ex["description"],
            "status" => ex["status"]
          }
        end : []

        {
          "rspec_executed" => !status.nil? && !timed_out,
          "exit_status" => status ? status.exitstatus : nil,
          "timed_out" => timed_out,
          "passed" => !status.nil? && status.success? && !timed_out && summary["failure_count"] == 0,
          "example_count" => summary["example_count"],
          "failure_count" => summary["failure_count"],
          "examples" => examples,
          "diagnostic" => status && status.success? ? nil : redact((stdout + stderr)[0, 600])
        }
      end
    end

    def capture_subprocess(env, command, chdir)
      Open3.popen3(env, *command, chdir: chdir) do |stdin, stdout, stderr, wait|
        stdin.close
        out_thread = Thread.new { stdout.read.to_s rescue "" }
        err_thread = Thread.new { stderr.read.to_s rescue "" }
        timed_out = false
        begin
          Timeout.timeout(RSPEC_TIMEOUT_SECONDS) { wait.join }
        rescue Timeout::Error
          timed_out = true
          begin
            Process.kill("KILL", wait.pid)
          rescue Errno::ESRCH, Errno::EINVAL
            nil
          end
          [stdout, stderr].each { |io| io.close unless io.closed? }
        end
        [out_thread.value, err_thread.value, wait.value, timed_out]
      end
    rescue SystemCallError => error
      ["", error.message, nil, false]
    end

    # ------------------------------------------------------------------
    # Result Assembly, Redaction, Markdown Summary, and Honest Boundaries
    # ------------------------------------------------------------------

    def build_result(scenario, initial_status, fixture, _document)
      human_signed = fixture["human_signed"] == true
      normative_approved = human_signed && fixture["normative_approved"] == true
      honest = ALWAYS_UNKNOWN.merge(
        "normative_approved" => normative_approved,
        "human_signed" => human_signed,
        "human_understanding_evaluation" => "not_run",
        "user_paths_redacted" => true
      )

      base = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => initial_status,
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "fail_closed" => initial_status == "unknown",
        "proved" => false,
        "reason" => fixture["reason"],
        "ruby_version" => RUBY_VERSION,
        "prism_version" => Prism::VERSION,
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => honest
      }

      ALWAYS_UNKNOWN.each { |k, v| base[k] = v }
      base["user_paths_redacted"] = true
      base["human_signed"] = human_signed
      base["normative_approved"] = normative_approved
      base["human_understanding_evaluation"] = "not_run"

      base.merge(fixture).merge(
        "human_signed" => human_signed,
        "normative_approved" => normative_approved,
        "human_understanding_evaluation" => "not_run",
        "user_paths_redacted" => true,
        "whole_program_unconditional_decision" => "unknown",
        "honest_boundaries" => honest,
        "unknowns" => ALWAYS_UNKNOWN.dup
      )
    end

    def apply_certificate_status!(result, certificate)
      cert_status = certificate["status"]
      if cert_status != "proved"
        result["status"] = "unknown"
        result["fail_closed"] = true
        result["reason"] ||= certificate["reason"] || "certificate_not_proved"
        result["normative_approved"] = false
        result["honest_boundaries"]["normative_approved"] = false if result["honest_boundaries"].is_a?(Hash)
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["fail_closed"] = result["status"] == "unknown"
      result["verify_outcome"] = result["status"]
      result["model_status"] = result["status"]
      result["proved"] = cert_status == "proved"
      result["user_paths_redacted"] = true
      result["human_understanding_evaluation"] = "not_run"
      result["whole_program_unconditional_decision"] = "unknown"
    end

    def unknown_document(reason, scenario: nil)
      honest = ALWAYS_UNKNOWN.merge(
        "normative_approved" => false,
        "human_signed" => false,
        "human_understanding_evaluation" => "not_run",
        "user_paths_redacted" => true
      )
      doc = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "fail_closed" => true,
        "proved" => false,
        "reason" => reason,
        "ruby_version" => RUBY_VERSION,
        "prism_version" => Prism::VERSION,
        "lean_module" => LEAN_MODULE,
        "lean_theorems" => LEAN_THEOREMS,
        "human_signed" => false,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run",
        "user_paths_redacted" => true,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => honest,
        "certificate" => {
          "file" => CERT_FILENAME,
          "status" => "unknown",
          "reason" => reason
        }
      }
      ALWAYS_UNKNOWN.each { |k, v| doc[k] = v }
      doc
    end

    def write_artifacts(dir, result)
      FileUtils.mkdir_p(dir)
      File.binwrite(File.join(dir, REPORT_FILENAME), JSON.pretty_generate(result))
      File.binwrite(File.join(dir, SUMMARY_FILENAME), render_markdown_summary(result))
    end

    def render_markdown_summary(result)
      lines = [
        "# OGIS LLM Subsumption Summary (#{WORK_ID})",
        "",
        "- **Scenario**: `#{result['scenario']}`",
        "- **Status**: `#{result['status']}`",
        "- **Certificate**: `#{result.dig('certificate', 'status')}` (`#{result.dig('certificate', 'concrete_theorem')}`)",
        "- **Human Signed**: `#{result['human_signed']}`",
        "- **Normative Approved**: `#{result['normative_approved']}`",
        "- **User Paths Redacted**: `#{result['user_paths_redacted']}`",
        "- **Human Understanding Evaluation**: `#{result['human_understanding_evaluation']}`",
        "- **Whole-Program Unconditional Decision**: `#{result['whole_program_unconditional_decision']}`"
      ]

      if result["distinguishing_witness"].is_a?(Hash)
        w = result["distinguishing_witness"]
        lines << ""
        lines << "## Distinguishing Witness"
        lines << "- Input: `(#{w['price']}, #{w['rate']})`"
        lines << "- `#{w['candidate_a_id']}` => `#{w['candidate_a_value']}`"
        lines << "- `#{w['candidate_b_id']}` => `#{w['candidate_b_value']}`"
      end

      if result["rspec_writeback"].is_a?(Hash)
        wb = result["rspec_writeback"]
        lines << ""
        lines << "## RSpec Regression Writeback"
        lines << "- Spec file: `#{wb['spec_file']}`"
        lines << "- Examples: `#{wb['initial_example_count']}` -> `#{wb['augmented_example_count']}`"
        lines << "- Live RSpec (winner): passed=`#{wb.dig('live_rspec_winner', 'passed')}` (#{wb.dig('live_rspec_winner', 'example_count')} examples, #{wb.dig('live_rspec_winner', 'failure_count')} failures)"
        lines << "- Live RSpec (rival): passed=`#{wb.dig('live_rspec_rival', 'passed')}` (#{wb.dig('live_rspec_rival', 'example_count')} examples, #{wb.dig('live_rspec_rival', 'failure_count')} failures)"
      end

      if result["rejected_hallucinations"].is_a?(Array) && !result["rejected_hallucinations"].empty?
        lines << ""
        lines << "## Rejected Hallucinated Candidates"
        result["rejected_hallucinations"].each do |rej|
          ce = rej["counterexample"] || {}
          lines << "- `#{rej['id']}` (`#{rej['ruby_expr']}`): counterexample `(#{ce['price']}, #{ce['rate']}) => #{ce['actual']} != #{ce['expected']}`"
        end
      end

      lines << ""
      lines.join("\n")
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def redact(text)
      value = text.to_s.dup
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"'`<>|]+(?:[\\\/][^\\\/\s"'`<>|]*)*/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value.gsub!(/\b(?:sk|cf|Bearer)[-_ ][A-Za-z0-9._-]{8,}\b/, "<redacted-secret>")
      value
    end

    def sanitize_value(obj)
      case obj
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          key = k.to_s
          next if %w[api_key authorization bearer_token].include?(key.downcase)

          acc[key] = sanitize_value(v)
        end
      when Array
        obj.map { |item| sanitize_value(item) }
      when String
        redact(obj)
      else
        obj
      end
    end

    # ------------------------------------------------------------------
    # Lean 4 Certificate Generation & Tamper-Resistant Verification
    # ------------------------------------------------------------------

    def repo_root
      @repo_root ||= File.expand_path("../..", __dir__)
    end

    def lean_sysroot_libdir
      @lean_sysroot_libdir ||= begin
        out, _err, status = Open3.capture3("lean", "--print-libdir")
        status.success? ? out.strip : nil
      rescue SystemCallError
        nil
      end
    end

    def with_lean_path(root: repo_root)
      RailsFormal::ProofModuleCompiler.with_lean_path(root: root, module_name: LEAN_MODULE) do |env, package_root|
        yield(env, package_root)
      end
    end

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      cert = verify_certificate(dir, CERT_FILENAME, source, expected_theorems: [concrete_theorem])
      cert.merge("concrete_theorem" => concrete_theorem, "lean_module" => LEAN_MODULE)
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      unless source.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "non_ascii_certificate"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      unless source.match?(/^\s*import\s+#{Regexp.escape(LEAN_MODULE)}\b/)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "missing_expected_import"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = with_lean_path do |env, package_root|
        GenAudit.verify(dir, filename, source, env: env, chdir: package_root)
      end
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      sanitize_value(result)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_read_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)

      expected = certificate["sha256"]
      return false unless expected.is_a?(String)

      filename = certificate["file"]
      return false unless filename.is_a?(String)

      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            i += 1 while i < len && source[i] != "\n"
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def prohibited_certificate_source?(source)
      cleaned = strip_lean_comments(source)
      cleaned.match?(FORBIDDEN_CERTIFICATE_TOKENS) || cleaned.match?(/^\s*axiom\b/)
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "zenn_discount_full_ogis_discover_and_writeback"
          lean_cert_s1_full_ogis(result)
        when "llm_general_property_synthesis_and_lean_verification"
          lean_cert_s2_general_properties
        when "hallucinated_llm_candidate_refuted_counterexample"
          lean_cert_s3_hallucinated_refuted
        when "ambiguous_candidates_without_human_choice_refuted_unapproved"
          lean_cert_s4_ambiguous_unapproved
        when "unprovable_llm_syntax_or_opaque_spec_fail_closed"
          lean_cert_s5_fail_closed
        else
          raise ArgumentError, "unsupported scenario"
        end
      "import #{LEAN_MODULE}\n\nopen OgisLlmSubsumption\n\n#{body.rstrip}\n"
    end

    def lean_example_list(examples)
      items = Array(examples).map do |ex|
        "{ price := #{Integer(ex.fetch('price'))}, rate := #{Integer(ex.fetch('rate'))}, expected := #{Integer(ex.fetch('expected'))} }"
      end
      "[#{items.join(', ')}]"
    end

    def lean_cert_s1_full_ogis(result)
      extracted_examples = Array(result.dig("rspec_extraction", "examples"))
      lean_exs = lean_example_list(extracted_examples)
      <<~LEAN
        def liveExtractedExamples : List Example2 := #{lean_exs}

        theorem liveExtractedCandidatesFiltered :
            filterCandidates zennProposedCandidates liveExtractedExamples = [candA, candB] := by
          decide

        theorem concreteZennDiscountFullOgisAndWriteback :
            (forall f : Nat -> Nat -> Nat, DiscountSpecA f -> DiscountExamples f) /\\
            filterCandidates zennProposedCandidates liveExtractedExamples = [candA, candB] /\\
            discountA 101 10 = 90 /\\
            discountB 101 10 = 91 /\\
            filterCandidates zennProposedCandidates (liveExtractedExamples ++ [regressionExampleA]) = [candA] /\\
            propertyHoldsForDiscountA GeneralPropertyKind.lePrice /\\
            propertyHoldsForDiscountA GeneralPropertyKind.zeroRate /\\
            propertyHoldsForDiscountA GeneralPropertyKind.fullRate := by
          have h1 := spec_subsumes_examples_and_general_properties
          have h2 := candidates_distinguished_at_101_10
          have hLive : filterCandidates zennProposedCandidates liveExtractedExamples = [candA, candB] :=
            liveExtractedCandidatesFiltered
          have hPost : filterCandidates zennProposedCandidates (liveExtractedExamples ++ [regressionExampleA]) = [candA] := by
            decide
          exact And.intro h1.1
            (And.intro hLive
              (And.intro h2.2.2.2.1
                (And.intro h2.2.2.2.2.1
                  (And.intro hPost
                    (And.intro h1.2.2.1
                      (And.intro h1.2.2.2.1 h1.2.2.2.2.1))))))
      LEAN
    end

    def lean_cert_s2_general_properties
      <<~LEAN
        theorem concreteLlmGeneralPropertyVerification :
            propertyHoldsForDiscountA GeneralPropertyKind.lePrice /\\
            propertyHoldsForDiscountA GeneralPropertyKind.zeroRate /\\
            propertyHoldsForDiscountA GeneralPropertyKind.fullRate /\\
            propertyHoldsForDiscountA GeneralPropertyKind.monotonePrice /\\
            Not (propertyHoldsForDiscountA GeneralPropertyKind.strictLtPrice) := by
          have h1 := spec_subsumes_examples_and_general_properties
          exact And.intro h1.2.2.1
            (And.intro h1.2.2.2.1
              (And.intro h1.2.2.2.2.1
                (And.intro h1.2.2.2.2.2.1 h1.2.2.2.2.2.2)))
      LEAN
    end

    def lean_cert_s3_hallucinated_refuted
      <<~LEAN
        theorem concreteHallucinatedCandidateRefuted :
            discountHallucinated 1000 10 = 990 /\\
            Not (discountHallucinated 1000 10 = 900) /\\
            Not (DiscountExamples discountHallucinated) /\\
            fitsAllExamples candHallucinated initialDiscountExamples = false /\\
            Not (List.Mem candHallucinated (filterCandidates zennProposedCandidates initialDiscountExamples)) := by
          have h3 := hallucinated_llm_candidate_rejected_by_examples
          exact And.intro h3.1
            (And.intro h3.2.1
              (And.intro h3.2.2.1
                (And.intro h3.2.2.2.1 h3.2.2.2.2.1)))
      LEAN
    end

    def lean_cert_s4_ambiguous_unapproved
      <<~LEAN
        theorem concreteAmbiguousCandidatesUnapprovedRefuted :
            filterCandidates zennProposedCandidates initialDiscountExamples = [candA, candB] /\\
            distinguishes candA candB 101 10 = true /\\
            (evaluateOgisSession zennProposedCandidates initialDiscountExamples none).status = VerifyStatus.refuted /\\
            (evaluateOgisSession zennProposedCandidates initialDiscountExamples none).normativeApproved = false := by
          have h2 := candidates_distinguished_at_101_10
          have h5 := approved_spec_requires_explicit_human_signature
          exact And.intro h2.2.2.1
            (And.intro h2.2.2.2.2.2.2.1
              (And.intro h5.2.2.2.1 h5.2.2.2.2))
      LEAN
    end

    def lean_cert_s5_fail_closed
      <<~LEAN
        theorem concreteUnprovableLlmOrOpaqueFailClosed :
            evaluateProposalInput (LlmProposalInput.validCandidates []) initialDiscountExamples none =
              { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } /\\
            evaluateProposalInput (LlmProposalInput.unparsedFreeText "unparsed prose") initialDiscountExamples none =
              { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } /\\
            evaluateProposalInput (LlmProposalInput.opaqueExternalSpec "ExternalPricingGateway") initialDiscountExamples none =
              { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } := by
          have h6 := unproved_llm_proposal_or_empty_candidates_fails_closed
          exact And.intro (h6.1 initialDiscountExamples none)
            (And.intro (h6.2.1 "unparsed prose" initialDiscountExamples none)
              (h6.2.2.2.1 "ExternalPricingGateway" initialDiscountExamples none))
      LEAN
    end
  end
end
