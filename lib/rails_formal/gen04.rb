# frozen_string_literal: true

require_relative "gen03"

module RailsFormal
  # GEN-04.W1: compile a Gen03-validated typed Int/Bool candidate into a
  # standalone Lean universal proposition over a target function.
  module Gen04
    TYPES = %w[Int Bool].freeze
    BINARY_INT_OPS = %w[add sub mul div mod].freeze

    module_function

    def compile(group, candidate)
      raise ArgumentError, "candidate must be a Hash" unless candidate.is_a?(Hash)

      sliced = candidate.slice(*Gen03::CANDIDATE_KEYS)
      validated = Gen03.validate(group, sliced)
      if candidate.key?("payload_sha256")
        claimed = candidate["payload_sha256"]
        expected = validated.fetch("payload_sha256")
        unless claimed.is_a?(String) && claimed == expected
          raise ArgumentError, "payload_sha256 mismatch"
        end
      end

      context = Gen03.normalize_group(group)
      variables = context.fetch(:variables).keys
      unless variables.length == 1
        raise ArgumentError, "Gen04 requires a single input variable"
      end

      variable = variables.first
      {
        "lean_source" => lean_source(validated, variable),
        "payload_sha256" => validated.fetch("payload_sha256")
      }
    end

    def lean_source(validated, variable)
      input_type = validated.fetch("input_type")
      output_type = validated.fetch("output_type")
      pre = lean_expression(validated.fetch("pre"), variable)
      body = lean_expression(validated.fetch("body"), variable)
      lines = [
        "def Pre (#{variable} : #{input_type}) : Prop := (#{pre}) = true",
        "instance (#{variable} : #{input_type}) : Decidable (Pre #{variable}) := by unfold Pre; infer_instance",
        "def rule (#{variable} : #{input_type}) : #{output_type} := #{body}",
        "def Candidate (f : #{input_type} → #{output_type}) : Prop := " \
        "∀ #{variable}, Pre #{variable} → f #{variable} = rule #{variable}",
        "theorem candidate_semantics (f : #{input_type} → #{output_type}) :",
        "    Candidate f ↔ ∀ #{variable}, #{denote(validated.fetch('pre'), variable)} = true →",
        "      f #{variable} = #{denote(validated.fetch('body'), variable)} := by",
        "  unfold Candidate Pre rule",
        "  first | rfl | (simp only [Int.fdiv_eq_ediv] <;> rfl)"
      ]
      "#{lines.join("\n")}\n"
    end

    # Separate interpretation of the validated tree for the generated theorem.
    # Floor division is specified by Euclidean division plus a sign correction.
    def denote(node, variable)
      a, b = node.fetch("args", []).map { |child| denote(child, variable) }
      case node.fetch("op")
      when "var" then variable
      when "const"
        v = node.fetch("value")
        v.is_a?(Integer) ? "(#{v} : Int)" : v.to_s
      when "add" then "(Int.add #{a} #{b})"
      when "sub" then "(Int.sub #{a} #{b})"
      when "mul" then "(Int.mul #{a} #{b})"
      when "div" then "(Int.ediv #{a} #{b} - (if 0 ≤ #{b} ∨ #{b} ∣ #{a} then 0 else 1))"
      when "eq" then "(decide (Eq #{a} #{b}))"
      when "lt" then "(decide (LT.lt #{a} #{b}))"
      when "le" then "(decide (LE.le #{a} #{b}))"
      when "and" then "(Bool.and #{a} #{b})"
      when "or" then "(Bool.or #{a} #{b})"
      when "not" then "(Bool.not #{a})"
      else raise ArgumentError, "no reference semantics"
      end
    end

    def lean_expression(node, variable)
      raise ArgumentError, "AST node must be a Hash" unless node.is_a?(Hash)

      op = node.fetch("op")
      case op
      when "var"
        name = node.fetch("name")
        raise ArgumentError, "unbound variable #{name}" unless name == variable

        variable
      when "const"
        lean_literal(node.fetch("value"))
      when "neg"
        args = ast_args!(node, 1)
        "(-(#{lean_expression(args[0], variable)}))"
      when "not"
        args = ast_args!(node, 1)
        "(!(#{lean_expression(args[0], variable)}))"
      when "add", "sub", "mul"
        args = ast_args!(node, 2)
        left = lean_expression(args[0], variable)
        right = lean_expression(args[1], variable)
        symbol = { "add" => "+", "sub" => "-", "mul" => "*" }.fetch(op)
        "(#{left} #{symbol} #{right})"
      when "div", "mod"
        args = ast_args!(node, 2)
        require_constant_divisor!(args[1], op)
        left = lean_expression(args[0], variable)
        right = lean_expression(args[1], variable)
        function = op == "div" ? "Int.fdiv" : "Int.fmod"
        "(#{function} #{left} #{right})"
      when "eq"
        args = ast_args!(node, 2)
        left = lean_expression(args[0], variable)
        right = lean_expression(args[1], variable)
        "(decide (#{left} = #{right}))"
      when "ne"
        args = ast_args!(node, 2)
        left = lean_expression(args[0], variable)
        right = lean_expression(args[1], variable)
        "(decide (#{left} ≠ #{right}))"
      when "lt", "le", "gt", "ge"
        args = ast_args!(node, 2)
        left = lean_expression(args[0], variable)
        right = lean_expression(args[1], variable)
        symbol = { "lt" => "<", "le" => "≤", "gt" => ">", "ge" => "≥" }.fetch(op)
        "(decide (#{left} #{symbol} #{right}))"
      when "and", "or"
        args = ast_args!(node, 2)
        left = lean_expression(args[0], variable)
        right = lean_expression(args[1], variable)
        symbol = op == "and" ? "&&" : "||"
        "(#{left} #{symbol} #{right})"
      else
        raise ArgumentError, "unsupported operation #{op.inspect}"
      end
    end

    def lean_literal(value)
      return "true" if value == true
      return "false" if value == false
      return "(#{value} : Int)" if value.is_a?(Integer)

      raise ArgumentError, "const value must be Int or Bool"
    end

    def require_constant_divisor!(node, op)
      valid = node.is_a?(Hash) && node["op"] == "const" &&
              node["value"].is_a?(Integer) && !node["value"].zero?
      return if valid && op == "div"
      return if valid && op == "mod"

      raise ArgumentError, "#{op} requires a nonzero constant integer divisor"
    end

    def ast_args!(node, length)
      args = node["args"]
      unless args.is_a?(Array) && args.length == length
        raise ArgumentError, "#{node['op']} expects #{length} argument(s)"
      end

      args
    end

    # Independent Ruby evaluator for typed Gen04 ASTs. Integer division is
    # Ruby floor division; zero divisors raise ZeroDivisionError.
    def evaluate(node, x, variable: "x")
      input_type = literal_type(x)
      raise ArgumentError, "input must be Int or Bool" unless input_type

      type_of_node(node, variable, input_type)
      eval_node(node, { variable => x })
    end

    def literal_type(value)
      return "Int" if value.is_a?(Integer)
      return "Bool" if value == true || value == false

      nil
    end

    def type_of_node(node, variable, input_type)
      raise ArgumentError, "AST node must be a Hash" unless node.is_a?(Hash)

      op = node["op"]
      raise ArgumentError, "AST op must be a String" unless op.is_a?(String)

      case op
      when "var"
        name = node["name"]
        raise ArgumentError, "unbound variable #{name.inspect}" unless name == variable

        input_type
      when "const"
        literal_type(node["value"]) || raise(ArgumentError, "const value must be Int or Bool")
      when "neg"
        args = ast_args!(node, 1)
        unless type_of_node(args[0], variable, input_type) == "Int"
          raise ArgumentError, "neg expects Int"
        end
        "Int"
      when "not"
        args = ast_args!(node, 1)
        unless type_of_node(args[0], variable, input_type) == "Bool"
          raise ArgumentError, "not expects Bool"
        end
        "Bool"
      when *BINARY_INT_OPS
        args = ast_args!(node, 2)
        types = args.map { |arg| type_of_node(arg, variable, input_type) }
        raise ArgumentError, "#{op} expects Int, Int" unless types == %w[Int Int]

        "Int"
      when "and", "or"
        args = ast_args!(node, 2)
        types = args.map { |arg| type_of_node(arg, variable, input_type) }
        raise ArgumentError, "#{op} expects Bool, Bool" unless types == %w[Bool Bool]

        "Bool"
      when "eq", "ne"
        args = ast_args!(node, 2)
        types = args.map { |arg| type_of_node(arg, variable, input_type) }
        unless TYPES.include?(types.first) && types.first == types.last
          raise ArgumentError, "#{op} expects equal operand types"
        end
        "Bool"
      when "lt", "le", "gt", "ge"
        args = ast_args!(node, 2)
        types = args.map { |arg| type_of_node(arg, variable, input_type) }
        raise ArgumentError, "#{op} expects Int, Int" unless types == %w[Int Int]

        "Bool"
      else
        raise ArgumentError, "unsupported operation #{op.inspect}"
      end
    end

    def eval_node(node, env)
      op = node.fetch("op")
      case op
      when "var"
        env.fetch(node.fetch("name"))
      when "const"
        node.fetch("value")
      when "neg"
        -eval_node(node.fetch("args").fetch(0), env)
      when "not"
        !eval_node(node.fetch("args").fetch(0), env)
      when "add"
        eval_node(node.fetch("args").fetch(0), env) + eval_node(node.fetch("args").fetch(1), env)
      when "sub"
        eval_node(node.fetch("args").fetch(0), env) - eval_node(node.fetch("args").fetch(1), env)
      when "mul"
        eval_node(node.fetch("args").fetch(0), env) * eval_node(node.fetch("args").fetch(1), env)
      when "div"
        eval_node(node.fetch("args").fetch(0), env).div(eval_node(node.fetch("args").fetch(1), env))
      when "mod"
        eval_node(node.fetch("args").fetch(0), env).modulo(eval_node(node.fetch("args").fetch(1), env))
      when "eq"
        eval_node(node.fetch("args").fetch(0), env) == eval_node(node.fetch("args").fetch(1), env)
      when "ne"
        eval_node(node.fetch("args").fetch(0), env) != eval_node(node.fetch("args").fetch(1), env)
      when "lt"
        eval_node(node.fetch("args").fetch(0), env) < eval_node(node.fetch("args").fetch(1), env)
      when "le"
        eval_node(node.fetch("args").fetch(0), env) <= eval_node(node.fetch("args").fetch(1), env)
      when "gt"
        eval_node(node.fetch("args").fetch(0), env) > eval_node(node.fetch("args").fetch(1), env)
      when "ge"
        eval_node(node.fetch("args").fetch(0), env) >= eval_node(node.fetch("args").fetch(1), env)
      when "and"
        left = eval_node(node.fetch("args").fetch(0), env)
        left ? eval_node(node.fetch("args").fetch(1), env) : false
      when "or"
        left = eval_node(node.fetch("args").fetch(0), env)
        left ? true : eval_node(node.fetch("args").fetch(1), env)
      else
        raise ArgumentError, "unsupported operation #{op.inspect}"
      end
    end
  end
end
