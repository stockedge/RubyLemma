# frozen_string_literal: true

require "json"

module RailsFormal
  module GenTrimDecode
    module_function

    IDENTIFIER = /\A[A-Za-z_][A-Za-z0-9_]*\z/
    METHOD_NAME = /\A[A-Za-z_][A-Za-z0-9_]*[!?=]?\z/
    LABEL_NAME = /\Alabel_(0|[1-9][0-9]*)\z/
    RAW_MODULE_PATH = File.expand_path("trim_decode.lean", __dir__)

    def certificate(seq, base)
      return unless seq.is_a?(Array) && seq[10].is_a?(Array) && seq[13].is_a?(Array)
      labels = {}
      raw = seq[13].map do |instruction|
        case instruction
        when Integer
          nil
        when Symbol
          next if instruction.to_s.start_with?("RUBY_EVENT_")

          label = LABEL_NAME.match(instruction.to_s)
          raise ArgumentError, "invalid label symbol: #{instruction}" unless label

          raise ArgumentError, "duplicate label: #{instruction}" if labels[instruction]

          labels[instruction] = true
          ".label #{Integer(label[1], 10)}"
        when Array
          encode_instruction(instruction)
        else
          raise ArgumentError, "invalid instruction: #{instruction.inspect}"
        end
      end.compact

      raw_lean = raw.join(",")
      "#{base}\n#{File.read(RAW_MODULE_PATH, encoding: "UTF-8")}\n" \
        "def rawTrim : List TrimDecode.Raw := [#{raw_lean}]\n" \
        "theorem trimDecodeExact : TrimDecode.decode #{seq[10].length} rawTrim = some trimOps := by rfl"
    rescue ArgumentError, TypeError, NoMethodError
      nil
    end

    def encode_instruction(instruction)
      raise ArgumentError, "empty instruction" if instruction.empty?

      opcode = instruction[0]
      raise ArgumentError, "opcode must be a Symbol" unless opcode.is_a?(Symbol)

      name = opcode.to_s
      raise ArgumentError, "invalid opcode: #{name}" unless IDENTIFIER.match?(name)

      case instruction.length
      when 1
        ".plain #{JSON.generate(name)}"
      when 2
        operand = instruction[1]
        case operand
        when Integer
          ".integer #{JSON.generate(name)} (#{operand})"
        when String
          codepoints = operand.codepoints.join(",")
          ".text #{JSON.generate(name)} [#{codepoints}]"
        when Symbol
          label = LABEL_NAME.match(operand.to_s)
          raise ArgumentError, "invalid target label: #{operand}" unless label

          ".target #{JSON.generate(name)} #{Integer(label[1], 10)}"
        when Hash
          unless operand.keys.sort_by(&:to_s) == %i[mid flag orig_argc].sort_by(&:to_s) &&
                 operand[:mid].is_a?(Symbol) && (METHOD_NAME.match?(operand[:mid].to_s) || %i[+ - * < > <= >= ==].include?(operand[:mid])) &&
                 operand[:flag].is_a?(Integer) && operand[:flag] >= 0 &&
                 operand[:orig_argc].is_a?(Integer) && operand[:orig_argc] >= 0
            raise ArgumentError, "invalid call operands for #{name}"
          end

          ".call #{JSON.generate(name)} #{JSON.generate(operand[:mid].to_s)} " \
            "#{operand[:flag]} #{operand[:orig_argc]}"
        else
          raise ArgumentError, "invalid operand for #{name}: #{operand.inspect}"
        end
      else
        raise ArgumentError, "invalid instruction length: #{instruction.length}"
      end
    end
  end
end
