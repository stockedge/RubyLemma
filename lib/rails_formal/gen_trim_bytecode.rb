# frozen_string_literal: true
require_relative "gen_trim_paths"

module RailsFormal
  class GenTrimBytecode < GenTrimPaths
    CMP = {
      opt_gt: ">",
      opt_lt: "<",
      opt_eq: "==",
      opt_ge: ">=",
      opt_le: "<="
    }.freeze

    ARITHMETIC = {
      opt_plus: "+",
      opt_minus: "-",
      opt_mult: "*"
    }.freeze

    TRIM = %i[strip lstrip rstrip chop chomp delete_prefix delete_suffix].freeze

    def build(site, units, trace, links)
      base = super
      return unless base

      catch(:unsupported) do
        rows = values(@call.arguments.arguments.first)
        ops, slots = program
        reject unless ops && ops.count { |op| op.start_with?(".branch ") } <= 6

        params = @inputs.values.map do |type, id|
          "(#{id} : #{type == :int ? 'Int' : 'Bool'})"
        end.join(" ")
        cases = @inputs.values.filter_map { |type, id| "cases #{id} <;> " if type == :bool }.join

        vm = File.read(File.join(__dir__, "trim_vm.lean"), encoding: "UTF-8")
        source = +"#{base}\n#{vm}\n\ndef trimOps : List TrimVM.Op := [#{ops.join(',')}]\n"

        proofs = rows.each_with_index.map do |(path, text, _expr, _full), index|
          "theorem trimBytecode#{index} #{params} (h : #{path}) : TrimVM.run #{ops.length} trimOps [#{slots.join(',')}] [] = some (#{text.codepoints.inspect} : List Nat) := by\n  #{cases}simp_all [trimOps, TrimVM.run, List.drop] <;> (repeat' first | split | decide | omega | contradiction)"
        end

        source << proofs.join("\n")
        throw :unsupported if source.bytesize > 524_288

        source
      end
    rescue StandardError
      nil
    end

    private

    def program
      catch(:unsupported) do
        seq = @seq
        reject unless seq.is_a?(Array)
        reject unless seq[9] == :method
        reject unless seq[5] == @method.name.to_s
        reject unless seq[12].is_a?(Array) && seq[12].empty?
        reject unless seq[10].is_a?(Array)
        reject unless seq[11] == {lead_num: @params.size}
        reject unless seq[10].take(@params.size) == @params

        size = seq[10].size
        slots = Array.new(size + 3, ".unset")
        @params.each_with_index do |name, i|
          input = @inputs[name.to_s]
          next unless input
          reject unless input.is_a?(Array) && input.size == 2
          type, id = input
          slot = size + 2 - i
          slots[slot] =
            case type
            when :bool then ".flag #{id}"
            when :int then ".num #{id}"
            else
              reject
            end
        end

        code = []
        labels = {}
        reject unless seq[13].is_a?(Array)

        seq[13].each do |item|
          case item
          when Integer
            next
          when Symbol
            next if item.to_s.start_with?("RUBY_EVENT_")
            reject unless /\Alabel_\d+\z/.match?(item.to_s)
            reject if labels.key?(item)
            labels[item] = code.size
          when Array
            code << item
          else
            reject
          end
        end

        reject if code.size > 128

        ops = code.each_with_index.map do |insn, pc|
          reject unless insn[0].is_a?(Symbol)

          op = insn[0]
          case op
          when :putself
            reject unless insn.size == 1
            ".push .receiver"
          when :leave
            reject unless insn.size == 1
            ".leave"
          when :putobject_INT2FIX_0_
            reject unless insn.size == 1
            ".push (.num 0)"
          when :putobject_INT2FIX_1_
            reject unless insn.size == 1
            ".push (.num 1)"
          when :putobject
            reject unless insn.size == 2
            value = insn[1]
            case value
            when Integer
              ".push (.num (#{value}))"
            when String
              reject unless value.valid_encoding?
              reject unless value.encoding == Encoding::UTF_8 || value.encoding == Encoding::US_ASCII
              reject if value.length > 512
              ".push (.text #{value.codepoints.inspect})"
            else
              reject
            end
          when :putstring, :putchilledstring
            reject unless insn.size == 2 && insn[1].is_a?(String)
            value = insn[1]
            reject unless value.valid_encoding?
            reject unless value.encoding == Encoding::UTF_8 || value.encoding == Encoding::US_ASCII
            reject if value.length > 512
            ".push (.text #{value.codepoints.inspect})"
          when :getlocal_WC_0, :setlocal_WC_0
            reject unless insn.size == 2 && insn[1].is_a?(Integer)
            slot = insn[1]
            reject unless slot >= 3 && slot <= size + 2
            op == :getlocal_WC_0 ? ".load #{slot}" : ".store #{slot}"
          when :branchif, :branchunless, :jump
            reject unless insn.size == 2 && labels.key?(insn[1])
            target = labels[insn[1]]
            reject unless target > pc
            skip = target - pc - 1
            case op
            when :branchif then ".branch true #{skip}"
            when :branchunless then ".branch false #{skip}"
            else ".jump #{skip}"
            end
          when *CMP.keys
            reject unless insn.size == 2
            metadata = insn[1]
            reject unless metadata.eql?({mid: CMP.fetch(op).to_sym, flag: 16, orig_argc: 1})
            ".cmp (fun a b => decide (a #{op == :opt_eq ? "=" : CMP.fetch(op)} b))"
          when *ARITHMETIC.keys
            reject unless insn.size == 2
            metadata = insn[1]
            reject unless metadata.eql?({mid: ARITHMETIC.fetch(op).to_sym, flag: 16, orig_argc: 1})
            ".arithmetic (fun a b => a #{ARITHMETIC.fetch(op)} b)"
          when :opt_send_without_block
            reject unless insn.size == 2
            metadata = insn[1]
            reject unless metadata.is_a?(Hash)
            mid = metadata[:mid]
            argc = metadata[:orig_argc]
            flag = metadata[:flag]

            if mid == :eval
              reject unless metadata.eql?({mid: :eval, flag: 20, orig_argc: 1})
              ".invoke"
            else
              reject unless TRIM.include?(mid)
              reject unless flag == 16
              valid_arity =
                case mid
                when :delete_prefix, :delete_suffix then argc == 1
                when :chomp then argc == 0 || argc == 1
                else argc == 0
                end
              reject unless valid_arity && metadata.eql?({mid: mid, flag: 16, orig_argc: argc}) && Integer === argc
              argc == 0 ? ".trim0 #{TRIM.index(mid)}" : ".trim1 #{TRIM.index(mid)}"
            end
          else
            reject
          end
        end

        [ops, slots]
      end
    end
  end
end
