# frozen_string_literal: true

require_relative "adapters"

module ML50
  # Transport for the nonnegative add/mul fragment in ML50.RoundTrip.
  # Only emit validated nodes. Erased arguments never become target variables.
  module GuardedRoundTrip
    module_function

    TYPES = { "unit" => "int", "qty" => "int" }.freeze
    # The general adapters for these languages accept only the fee conditional.
    # Here we have a separate bounded grammar and a checked argument domain.
    # These local profiles describe guarded addition/multiplication only.
    LOCAL_PROFILES = { "powershell" => "powershell_7_6_9_int32_add_mul" }.freeze
    ARITHMETIC = (%w[perl visual_basic kotlin scala fortran lua vbscript assembly_language] + LOCAL_PROFILES.keys).freeze
    SIGILS = %w[perl powershell].freeze

    def profile_for(language)
      LOCAL_PROFILES.fetch(language) { Adapters.profile_for(language) }
    end
    CONTRACT = { "unit" => "Fin 32", "qty" => "Subtype Nat (> 0)", "within" => "qty <= unit",
                 "nullable" => false, "result" => "nonnegative signed int32", "max_nodes" => 31 }.freeze
    class Rejection < ArgumentError
      attr_reader :kind

      def initialize(kind)
        @kind = kind
        super("guarded round trip rejected: #{kind}")
      end
    end

    def guard!(args)
      raise Rejection.new(:wrong_type) unless args.is_a?(Hash) && args.keys.sort_by(&:to_s) == %w[qty unit]
      u, q = args.values_at("unit", "qty")
      raise Rejection.new(:null_input) if u.nil? || q.nil?
      raise Rejection.new(:wrong_type) unless u.is_a?(Integer) && q.is_a?(Integer)
      raise Rejection.new(:range) unless (0...32).cover?(u) && q >= 0
      raise Rejection.new(:predicate) unless q.positive? && q <= u
      args.dup.freeze
    end

    def decode(text)
      raise Rejection.new(:unsupported) unless text.is_a?(String)
      raise Rejection.new(:resource) if text.bytesize > 512
      tokens = text.split
      raise Rejection.new(:resource) if tokens.size > CONTRACT.fetch("max_nodes")
      stack = []
      tokens.each do |token|
        node, limit = case token
                      when "unit", "qty"
                        [{ "kind" => "var", "name" => token }, 31]
                      when /\A(?:0|[1-9][0-9]*)\z/
                        [{ "kind" => "lit", "value" => token.to_i }, token.to_i]
                      when "add", "mul"
                        raise Rejection.new(:unsupported) if stack.size < 2
                        right, y = stack.pop
                        left, x = stack.pop
                        [{ "kind" => "bin", "op" => token, "lhs" => left, "rhs" => right },
                         token == "add" ? x + y : x * y]
                      else raise Rejection.new(:unsupported)
                      end
        raise Rejection.new(:range) if limit > 2_147_483_647
        stack << [node, limit]
      end
      raise Rejection.new(:unsupported) unless stack.size == 1
      stack.first.first
    end

    def encode(ir, depth = 0)
      raise Rejection.new(:resource) if depth >= CONTRACT.fetch("max_nodes")
      raise Rejection.new(:unsupported) unless ir.is_a?(Hash)
      case ir["kind"]
      when "var" then ir["name"]
      when "lit" then ir["value"].to_s
      when "bin" then [encode(ir["lhs"], depth + 1), encode(ir["rhs"], depth + 1), ir["op"]].join(" ")
      else raise Rejection.new(:unsupported)
      end
    end
    private_class_method :encode

    def import(language, source)
      raise Rejection.new(:unsupported) unless source.is_a?(String)
      raise Rejection.new(:resource) if source.bytesize > 512
      # The target parsers differ on octal literals and line termination.
      if SIGILS.include?(language)
        unless /\A(?:\$(?:unit|qty)\b|[()0-9+* \t])+\z/.match?(source)
          raise Rejection.new(:unsupported)
        end
        source = source.delete("$")
      end
      unless /\A[()a-z0-9+* \t]+\z/.match?(source) && !/\b0[0-9]|\+\+|\*\*/.match?(source)
        raise Rejection.new(:unsupported)
      end
      ir = if ARITHMETIC.include?(language)
             Adapters.parse_infix_expr(source, language)
           else
             Adapters.parse_to_ir(language, source, types: TYPES).fetch("ir")
           end
      wire = encode(ir)
      raise Rejection.new(:unsupported) unless decode(wire).eql?(ir)
      wire
    rescue AdapterSDK::UnsupportedSyntax, AdapterSDK::SchemaViolation
      raise Rejection.new(:unsupported)
    end

    def bounded_batch?(language, expressions, rows)
      return false unless ARITHMETIC.include?(language) && !rows.empty?
      rows.each { |row| guard!(row) }
      expressions.each { |source| import(language, source) }
      true
    rescue Rejection
      false
    end

    def artifact(language, wire, types: TYPES)
      raise Rejection.new(:unsupported) unless TYPES.eql?(types)
      { "language" => language, "source" => emit(language, wire), "contract" => CONTRACT,
        "profile" => profile_for(language), "types" => TYPES }.freeze
    end

    def execute(language, wire, args, types: TYPES)
      row = guard!(args)
      generated = artifact(language, wire, types: types)
      if ARITHMETIC.include?(language)
        require_relative "native_batch"
        result = NativeBatch.run(language, [generated.fetch("source")] * 4, [row])
        return result unless result["status"] == "ok"
        return { "status" => "ok", "value" => result.fetch("values").first.first }
      end
      Adapters.execute_native(language, generated.fetch("source"), row, types: TYPES)
    end

    def emit(language, wire)
      ir = decode(wire)
      if ARITHMETIC.include?(language)
        expression = Adapters.emit_expr(ir, language)
        return expression.gsub(/\b(?:unit|qty)\b/) { |name| "$#{name}" } if language == "powershell"
        return expression
      end
      symbols = Adapters.collect_vars(ir).uniq.to_h { |v| [v, { "resolved" => true, "scope" => "param" }] }
      packet = AdapterSDK.build_ir_packet(language: language, profile_id: Adapters.profile_for(language),
        source_span: { "start_line" => 1, "end_line" => 1 }, types: TYPES, symbol_resolution: symbols, ir: ir)
      Adapters.emit_from_ir(language, packet)
    end
  end
end
