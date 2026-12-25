# frozen_string_literal: true
require "digest"
require "json"

module RailsFormal
  # Decode the method actually selected by CRuby, including define_method bodies.
  # Never evaluate application source or accept free variables in a closure.
  module GenBytecode
    module_function

    OPS = {opt_plus: ["add", :+], opt_minus: ["sub", :-], opt_mult: ["mul", :*], opt_and: ["bitAnd", :&], opt_or: ["bitOr", :|]}.freeze

    def capture(tp)
      return unless defined?(RubyVM::InstructionSequence) && Module === tp.self
      method = Module.instance_method(:instance_method).bind_call(tp.self.singleton_class, tp.method_id)
      seq = RubyVM::InstructionSequence.of(method)&.to_a
      return unless seq && method.owner == tp.defined_class && method.source_location == [tp.path, tp.lineno]
      return unless [:block, :method].include?(seq[9]) && seq[11][:lead_num] == 1 &&
                    (seq[11].keys - [:lead_num, :ambiguous_param0]).empty?
      code = instructions(seq)
      return unless code
      expr = case seq[10].size
             when 1 then arithmetic(code, :getlocal_WC_0, 3)
             when 3
               return if tp.self.const_defined?(:Thread, false)
               parallel(code)
             end
      return unless expr
      streams = if expr.first == "fork"
                  a, b = [1,4].map { |i| normalize(instructions(code[i][2])) }
                  [a + b + ["plus"], b + a + ["plus"]]
                else
                  [normalize(code)] * 2
                end
      {"instructions"=>streams, "kind"=>seq[9].to_s, "line"=>tp.lineno, "source_sha256"=>Digest::SHA256.file(tp.path).hexdigest,
       "iseq_sha256"=>Digest::SHA256.hexdigest(Marshal.dump(seq)), "expression"=>expr}
    rescue StandardError
      nil
    end

    def instructions(seq)
      return unless seq[12] == [] && seq[4][:local_size] == seq[10].size
      body = seq[13].reject { |x| Integer === x || (Symbol === x && x.to_s.start_with?("RUBY_EVENT_")) }
      return unless body.all?(Array) && body.pop == [:leave]
      body
    end

    # Independent linear translation. Lean checks it against the reconstructed
    # expression in both completion orders, including operand order for minus.
    def normalize(code)
      code.map do |op, arg|
        case op
        when :getlocal_WC_0, :getlocal_WC_1 then "arg"
        when :putobject then Integer(arg)
        when :putobject_INT2FIX_0_ then 0
        when :putobject_INT2FIX_1_ then 1
        when :opt_plus then "plus"
        when :opt_minus then "minus"
        when :opt_and then "bitAnd"
        when :opt_or then "bitOr"
        when :opt_mult then "times"
        else raise ArgumentError, "unsupported bytecode"
        end
      end
    end

    def arithmetic(code, local, slot)
      stack = []
      code.each do |inst|
        op, arg = inst
        if inst == [local, slot]
          stack << ["var"]
        elsif inst == [:putobject_INT2FIX_0_] || inst == [:putobject_INT2FIX_1_]
          stack << ["lit", op == :putobject_INT2FIX_0_ ? 0 : 1]
        elsif op == :putobject && Integer === arg
          stack << ["lit", arg]
        elsif (spec = OPS[op]) && arg[:mid] == spec.last && arg[:orig_argc] == 1 && stack.length >= 2
          stack << [spec.first, *stack.pop(2)]
        else
          return
        end
      end
      stack.first if stack.one?
    end

    def parallel(code)
      return unless code.size == 11 && code.last.first == :opt_plus &&
                    code.last[1][:mid] == :+ && code.last[1][:orig_argc] == 1
      tasks = [4,3].each_with_index.map do |slot, i|
        const, start, store = code[i*3,3]
        return unless const == [:opt_getconstant_path, [:Thread]] && store == [:setlocal_WC_0, slot]
        op, send_info, block = start
        return unless op == :send && send_info[:mid] == :new && send_info[:orig_argc] == 0 &&
                      block && block[9] == :block && block[10].empty? && block[11].empty?
        read, join = code[6+i*2,2]
        return unless read == [:getlocal_WC_0, slot] && join.first == :opt_send_without_block &&
                      join[1][:mid] == :value && join[1][:orig_argc] == 0
        body = instructions(block)
        expr = body && arithmetic(body, :getlocal_WC_1, 5)
        return unless expr
        expr
      end
      ["fork", *tasks]
    end
  end
end
