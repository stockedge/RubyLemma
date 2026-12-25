# frozen_string_literal: true

require_relative "adapters"
require "digest"

module ML50
  # Versioned expression SDK projection for the four observable decision fields.
  # Only integer arithmetic and Boolean conditions have a Lean interpretation here.
  class DecisionRoundtrip
    TYPES = { "role" => "int", "amount" => "int" }.freeze
    FIELDS = %w[authorized fee approved net].freeze
    TARGETS = %w[ruby python go typescript].freeze
    OPS = { "and" => "∧", "or" => "∨", "lt" => "<", "le" => "≤", "eq" => "=",
            "add" => "+", "sub" => "-", "div" => "/", "mod" => "%" }.freeze
    attr_reader :packets, :source, :emitted, :language

    def initialize(root, lang, fixtures: "test/fixtures/ml50/decisions")
      raise ArgumentError, "unsupported target" unless TARGETS.include?(lang)
      @language = lang
      @source = File.readlines(File.join(root, fixtures, "#{lang}.expr"), chomp: true)
      raise "expected four decision expressions" unless source.size == FIELDS.size
      @packets = source.map { |line| parse(line) }
      @emitted = packets.map do |packet|
        text = Adapters.emit_from_ir(lang, packet)
        raise "IR drift on #{lang} round trip" unless parse(text).eql?(packet)
        text
      end
    end

    def parse(line)
      Adapters.parse_to_ir(language, line, types: TYPES)
    end

    def verify_model!(rows)
      raise "empty policy domain" if rows.empty?
      rows.each do |role, amount, *expected|
        env = { "role" => role, "amount" => amount }
        actual = packets.map do |packet|
          out = AdapterSDK.eval_ir(packet.fetch("ir"), env, profile_id: packet.fetch("profile_id"))
          raise "IR evaluation failed: #{out}" unless out["status"] == "ok"
          out.fetch("value")
        end
        raise "#{language} IR mismatch at #{env}" unless actual.eql?(expected)
      end
    end

    def lean_term(node)
      case node.fetch("kind")
      when "lit"
        value = node.fetch("value")
        raise "non-integer literal" unless value.is_a?(Integer)
        "(#{value} : Int)"
      when "var"
        name = node.fetch("name")
        raise "unresolved policy parameter" unless TYPES.key?(name)
        name
      when "bin"
        op = OPS.fetch(node.fetch("op"))
        lhs = lean_term(node.fetch("lhs"))
        rhs = lean_term(node.fetch("rhs"))
        "(#{lhs} #{op} #{rhs})"
      when "ite"
        "(if #{lean_term(node.fetch('cond'))} then #{lean_term(node.fetch('then'))} else #{lean_term(node.fetch('else'))})"
      else
        raise "unsupported decision IR"
      end
    end

    def theorems(maximum: 1000)
      packets.each_with_index.map do |packet, i|
        field = FIELDS.fetch(i)
        name = "#{language}_#{field}"
        expected = "(decideRequest role amount).#{field}"
        expected = "(if #{expected} then (1 : Int) else 0)" if %w[authorized approved].include?(field)
        <<~LEAN
          theorem #{name} (role amount : Int) :
              #{lean_term(packet.fetch("ir"))} = #{expected} := by
            unfold decideRequest
            by_cases h : role < 1 ∨ role > 2 ∨ amount ≤ 0 ∨ amount > #{Integer(maximum)} <;>
              simp only [h, ite_true, ite_false] <;> (repeat' first | rfl | omega | split | simp)
          #print axioms #{name}
        LEAN
      end.join("\n")
    end

    def boundary_mutant
      text = source.fetch(FIELDS.index("approved"))
      raise "ambiguous approval threshold" unless text.scan("amount <= 500").size == 1
      parse(text.sub("amount <= 500", "amount < 500"))
    end

    def counterexample
      term = lean_term(boundary_mutant.fetch("ir"))
      <<~LEAN
        theorem #{language}_counterexample :
            let role : Int := 1
            let amount : Int := 500
            (decideRequest role amount).approved = true ∧ #{term} = 0 := by decide
        #print axioms #{language}_counterexample
      LEAN
    end

    def program(expressions)
      values = expressions.map { |expr| "(#{expr})" }.join(", ")
      case language
      when "ruby"
        <<~RUBY
          require "json"
          (-1..3).each do |role|
            (-1..1001).each do |amount|
              puts JSON.generate([role,amount,#{values}])
            end
          end
        RUBY
      when "python"
        <<~PY
          import json
          for role in range(-1, 4):
              for amount in range(-1, 1002):
                  print(json.dumps([role,amount,#{values}]))
        PY
      when "typescript"
        <<~TS
          for (let role = -1; role <= 3; role++) {
            for (let amount = -1; amount <= 1001; amount++) {
              console.log(JSON.stringify([role,amount,#{values}]));
            }
          }
        TS
      when "go"
        <<~GO
          package main
          import ("encoding/json"; "os")
          func main() {
            enc := json.NewEncoder(os.Stdout)
            for role := int64(-1); role <= 3; role++ {
              for amount := int64(-1); amount <= 1001; amount++ {
                if err := enc.Encode([]int64{role,amount,#{values}}); err != nil { panic(err) }
              }
            }
          }
        GO
      end
    end
  end
end
