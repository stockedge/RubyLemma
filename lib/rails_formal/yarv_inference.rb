# frozen_string_literal: true
require_relative "gen_opencode"
require_relative "yarv_spec_bridge"

module RailsFormal
  class YarvInference
    class Unavailable < StandardError; end

    def initialize(provider: GenOpencode.new)
      @provider = provider
    end

    def analyze(source:,dir:,constructor_outcomes:false)
      definitions,rows, = YarvSpecBridge.prepare(source,constructor_outcomes:constructor_outcomes)
      raise ArgumentError if definitions.empty?
      candidates = parallel(definitions.keys) do |name|
        examples = rows.select { |r| r["predicate_key"] == name }
        propose(definitions.fetch(name),examples)
      end
      File.binwrite(File.join(dir,"candidates.json"),JSON.pretty_generate(candidates))
      # Rebuild the proof from the original bytes and the exact returned predicates.
      YarvSpecBridge.analyze(source:source,dir:dir,candidates:candidates,constructor_outcomes:constructor_outcomes).merge("model"=>GenOpencode::MODEL)
    rescue Unavailable
      {"status"=>"blocked","reason"=>"OpenCode unavailable or timed out"}
    rescue ArgumentError, KeyError, IndexError, SyntaxError, TypeError, JSON::ParserError, CrubyYarvImporter::UnsupportedInstructionError
      {"status"=>"unknown","reason"=>"unsupported specification or invalid candidate"}
    end

    private

    def parallel(names)
      jobs = Queue.new
      names.each { |name| jobs << name }
      jobs.close
      workers = [2,names.size].min.times.map do
        Thread.new do
          results = {}
          while (name = jobs.pop)
            begin
              results[name] = yield name
            rescue Unavailable, ArgumentError, JSON::ParserError, KeyError, TypeError => e
              results[name] = e
            end
          end
          results
        end
      end
      answers = workers.map(&:value).reduce({},:merge)
      names.to_h do |name|
        answer = answers.fetch(name)
        raise answer if Exception === answer
        [name,answer]
      end
    end

    def response_json(prompt)
      finished = false
      parts = invoke(prompt).lines.filter_map do |line|
        raise ArgumentError if finished
        event = JSON.parse(line)
        raise ArgumentError unless Hash === event
        case event["type"]
        when "text"
          text = event.dig("part","text")
          raise ArgumentError unless String === text
          text
        when "step_finish"
          raise ArgumentError unless event.dig("part","reason") == "stop"
          finished = true
          nil
        when "step_start", "reasoning" then nil
        else raise ArgumentError
        end
      end
      raise ArgumentError unless finished
      JSON.parse(parts.join)
    end

    def invoke(prompt)
      @provider.invoke(prompt)
    rescue SystemCallError, ArgumentError
      raise Unavailable
    end

    def array_guidance(info)
      return "" unless info["array_matcher"]
      if info["array_test"]
        if info["instructions"].any? { |op| op["op"] == "arrayCompare" }
          return "For arrayCompare, evaluate lhs and rhs for each element (element=true means current item, val is an integer, idx is params[idx], plus/minus/mult are binary arithmetic), then compare lhs to rhs using cmp (lt/le/gt/ge/eq/neq). Apply kind to the resulting booleans. oneTrue means exactly one."
        end
        return "Use #{info["array_test"]} on the array conditions. Only false and nil are falsey, including 0 as truthy. oneTrue means exactly one. Empty arrays satisfy allTrue and noneTrue only."
      end
      if info["array_include"]
        return <<~TEXT
          The final membership test pops the needle first. arrayInclude n compares it to
          the preceding n stack values. literalInclude uses its val array and arrayMember
          pops the array below the needle. Return a disjunction of equality comparisons
          with the needle on the right, in element order. For an empty array return false.
        TEXT
      end
      if info["array_empty"]
        return "opt_empty_p returns a Boolean. For a literal array, return true only when the outer array has zero elements, otherwise false. Nested arrays each count as one element."
      end
      return "Array length is an integer. Even zero is truthy in Ruby. Express truth as an integer comparison." unless info["array_index"]

      limit = YarvArrayExpression.index_limit
      <<~TEXT
        For this program return the exact indexed expression [elements][index], without a Boolean wrapper.
        Array literals may nest and contain integer expressions, comparisons, true, false or nil.
        Each newarray replaces exactly n stack entries with ONE array in push order.
        Emit exactly one pair of literal brackets per newarray or arr value, no extra wrapper.
        An arr literal stores its elements in value. Check each array's element count before answering.
        opt_aref pops the integer index then the array. Negative indices count from the end.
        Outside [-#{limit}, #{limit - 1}] the index raises RangeError. Within this interval
        missing elements yield nil. Only nil and false are falsey. Preserve indexing even if
        all examples use the same element. Do not expand indexing into Boolean cases.
      TEXT
    end

    def propose(info,rows)
      vars = info["params"].each_index.map { |i| "x#{i}" }
      ops = info["instructions"].map { |op| op.slice("op","idx","val","target","n","kind","cmp","lhs","rhs") }
      examples = rows.reject { |r| r["constructor_only"] }.map do |r|
        [r["arguments"] + [r["actual"]],r.fetch("expected_exception") { r.fetch("expected_truth") }]
      end
      division = YarvMatcherBridge.outcome_mode?(info)
      prompt = <<~PROMPT
        No tools. Infer the universal truthiness and exceptions of this Ruby stack program.
        Return exactly one raw JSON object {"predicate":"Ruby expression"} without fences.
        Initial integer locals in index order: #{vars.join(", ")}. Other slots are temporaries.
        Inline assignments preserving operand order. For subtraction and comparisons the
        second-to-top value is the left operand. Use only the supplied variables,
        integer literals, #{info["array_empty"] || info["array_include"] || info["array_test"] ? "true, false, " : ""}parentheses, + - * #{division ? "/ % " : ""}< <= > >= == != && ||. No ** or method calls.
        #{division ? "opt_div uses Ruby floor division. opt_mod uses Ruby % with the divisor sign. Preserve division by zero errors and short-circuit order." : ""}
        #{info["constructor_divisors"] ? "Before the method, evaluate these divisors eagerly. Numbers are variable indices, literal objects are constants. #{JSON.generate(info['constructor_divisors'])} Preserve each possible exception even outside the examples. For a divisor D not already evaluated unconditionally, prepend (1 / D == 1 / D) && to the predicate. Never replace a division error by false." : ""}
        #{array_guidance(info)}
        Program: #{JSON.generate(ops)}
        Examples [inputs, result]: #{JSON.generate(examples)}
      PROMPT
      response = response_json(prompt)
      raise ArgumentError unless Hash === response && response.keys == ["predicate"]
      text = response.fetch("predicate")
      raise ArgumentError unless String === text && text.bytesize <= 4096
      # Validate the alias vocabulary before restoring local names.
      YarvGeneralization.law(info.merge("params"=>vars),text)
      names = vars.zip(info["params"]).to_h
      text.gsub(/\bx\d+\b/) { |key| names.fetch(key) }
    end
  end
end
