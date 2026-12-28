# frozen_string_literal: true

require "json"
require "digest"

module RailsFormal
  module GenTransactionProposal
    module_function

    def request(model, trees)
      {
        "id" => Digest::SHA256.hexdigest(JSON.generate([model, trees])),
        "inputs" => model.fetch("db").values,
        "outputs" => model.fetch("final").fetch("db").map do |key, value|
          [model.fetch("db").keys.index(key), value]
        end,
        "expressions" => trees.values
      }
    end

    def prompt(request)
      <<~PROMPT
        Propose integer-weighted conservation laws for the supplied transaction.

        AST nodes use these array forms:
        - ["var", i] refers to input field i.
        - ["lit", n] is the integer literal n.
        - ["+", lhs, rhs], ["-", lhs, rhs], and ["*", lhs, rhs] are arithmetic expressions.

        Each expression is a final result. The outputs list contains [field index, expected value] pairs.

        Return only raw JSON in this shape:
        {"candidates":[{"weights":[...],"change":0}]}

        Include at most six distinct, nonzero integer weight vectors. Every weight must have absolute value at most 10000. Each change must be an integer with absolute value at most 1000000000000. For every candidate, weights_i * (result_i - input_i), summed over all fields, must equal change for all initial integer inputs. Prefer laws that conserve a combination of multiple fields. Use only laws supported by the expressions and outputs; if none can be established, return {"candidates":[]}.

        Request:
        #{JSON.generate(request)}
      PROMPT
    end

    def analyze(dir, model, trees, base, options)
      req = request(model, trees)
      task = prompt(req)
      File.binwrite(File.join(dir, "proposal_prompt.txt"), task)

      unless options[:transaction_candidates] || options[:transaction_provider]
        return { "id" => req["id"], "status" => "not_requested" }
      end

      reply =
        if options[:transaction_candidates]
          candidates = options[:transaction_candidates]
          unless candidates.key?(req.fetch("id"))
            return { "id" => req["id"], "status" => "unknown", "reason" => "missing_proposal" }
          end
          candidates.fetch(req.fetch("id"))
        else
          require_relative "gen_opencode"
          events = GenOpencode.new.invoke(task)
          parts = events.lines.filter_map do |line|
            event = JSON.parse(line)
            raise ArgumentError, "provider event rejected" if %w[error tool_use].include?(event["type"])
            event.dig("part", "text") if event["type"] == "text"
          end
          JSON.parse(parts.join.strip)
        end

      fresh = GenTransactionProof.generate(model, trees)
      return { "id" => req["id"], "status" => "unknown", "reason" => "model_mismatch" } unless fresh && fresh.first == base
      prove(dir, fresh.first, req, reply).merge("source" => options[:transaction_provider] || "file")
    rescue JSON::ParserError, ArgumentError, TypeError, KeyError, SystemCallError, NoMethodError
      { "id" => req && req["id"], "status" => "unknown", "reason" => "provider_error" }
    end

    def prove(dir, base, request, reply)
      unless reply.is_a?(Hash) && reply.keys == ["candidates"] &&
          reply["candidates"].is_a?(Array) && reply["candidates"].length <= 6
        return { "id" => request.fetch("id"), "results" => [{ "status" => "unknown" }] }
      end

      rows = reply["candidates"].each_with_index.map do |candidate, index|
        unless candidate.is_a?(Hash) && candidate.keys.sort == %w[change weights] &&
            candidate["weights"].is_a?(Array) &&
            candidate["weights"].length == request.fetch("inputs").length &&
            candidate["weights"].all? { |weight| weight.is_a?(Integer) && weight.abs <= 10_000 } &&
            candidate["weights"].any?(&:nonzero?) &&
            candidate["change"].is_a?(Integer) && candidate["change"].abs <= 10**12
          next({ "status" => "unknown" })
        end

        declarations = []
        weights = candidate.fetch("weights")
        indices = weights.each_index.reject { |i| weights[i].zero? }
        variable_list = request.fetch("inputs").each_index.map { |i| "x#{i}" }.join(" ")
        binder_list = request.fetch("inputs").each_index.map { |i| "(x#{i} : Int)" }.join(" ")
        left = indices.map { |i| "(#{weights[i]}) * result#{i} #{variable_list}" }
        right = indices.map { |i| "(#{weights[i]}) * x#{i}" }
        declarations << "theorem proposed#{index} #{binder_list} : #{left.join(' + ')} = #{right.join(' + ')} + (#{candidate.fetch("change")}) := by"
        formulas = indices.map { |i| "formula#{i}" }
        declarations << "  rw [#{formulas.join(', ')}] <;> grind"
        code = "#{base}\n\n#{declarations.join("\n")}\n"

        GenAudit.verify(dir, "proposal_#{index}.lean", code).merge("candidate" => candidate)
      end

      { "id" => request.fetch("id"), "results" => rows }
    end
  end
end
