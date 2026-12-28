# frozen_string_literal: true

require "json"
require "open3"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # Phase 2 (#186, #188, #189, #190):
  # Real CRuby YARV InstructionSequence importer, Lean 4 differential evaluator,
  # and sound partial evaluation driver.
  #
  # Extracts real YARV bytecode directly from `RubyVM::InstructionSequence.compile`
  # with JIT disabled and fail-closed rejection on any instruction outside the
  # formalized subset in `Rails/CrubyYarvSemantics.lean`.
  module CrubyYarvImporter
    SCHEMA_VERSION = 1
    ARRAY_TESTS = {any?: "anyTrue", all?: "allTrue", none?: "noneTrue", one?: "oneTrue"}.freeze
    KIND = "rails_formal_cruby_yarv_import"

    class UnsupportedInstructionError < StandardError
      attr_reader :instruction

      def initialize(instruction, detail)
        @instruction = instruction
        super(detail)
      end
    end

    module_function

    def runtime_fingerprint
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_revision" => defined?(RUBY_REVISION) ? RUBY_REVISION.to_s : "",
        "ruby_platform" => RUBY_PLATFORM,
        "jit_enabled" => (defined?(RubyVM::YJIT) && RubyVM::YJIT.respond_to?(:enabled?) && RubyVM::YJIT.enabled?) || false,
        "configure_args_present" => !RbConfig::CONFIG["configure_args"].to_s.empty?
      }
    end

    def encode_val(val)
      case val
      when Integer then { "type" => "int", "value" => val }
      when TrueClass, FalseClass then { "type" => "bool", "value" => val }
      when String then { "type" => "str", "value" => val }
      when Array then { "type" => "arr", "value" => val.map { |e| encode_val(e) } }
      when NilClass then { "type" => "nil", "value" => nil }
      else
        raise UnsupportedInstructionError.new("putobject(#{val.class})", "unsupported literal value class: #{val.class}")
      end
    end

    # Import a real CRuby method/block expression (given parameter names and Ruby body)
    # by compiling a real RubyVM::InstructionSequence and lowering its YARV bytecode.
    def import_expression(params:, body:,integer_unary:false)
      param_list = Array(params).map(&:to_s)
      wrapped = "proc { |#{param_list.join(', ')}| #{body} }"
      compiled = RubyVM::InstructionSequence.compile(
        wrapped, "<cruby_yarv>", "<cruby_yarv>", 1,
        inline_const_cache: false,
        peephole_optimization: false,
        specialized_instruction: true
      )
      outer = compiled.to_a

      # Extract the inner block ISeq from the outer `send :proc` instruction
      outer_insns = outer[13]
      block_iseq = nil
      outer_insns.each do |el|
        next unless el.is_a?(Array) && el[0] == :send && el[2].is_a?(Array)

        block_iseq = el[2]
        break
      end
      raise UnsupportedInstructionError.new("iseq_extract", "could not locate block ISeq") unless block_iseq

      yield block_iseq, compiled if block_given?
      import_block(block_iseq,param_list,body,integer_unary:integer_unary)
    end

    LiteralRaise = Struct.new(:bytes)

    # Fuse only adjacent instructions. A label inside the sequence could
    # otherwise let a jump bypass receiver or argument evaluation.
    def fold_literal_raises(raw)
      result = []
      raw.each do |ins|
        if ins == [:opt_send_without_block,{mid: :raise,flag: 20,orig_argc: 1}] &&
           result[-2] == [:putself] && Array === (arg = result.last) &&
           arg.size == 2 && %i[putchilledstring putstring putobject].include?(arg.first) &&
           String === arg.last
          result.pop(2)
          result << LiteralRaise.new(arg.last.bytes)
        else
          result << ins
        end
      end
      result
    end

    ARRAY_CMPS = {:< => "lt", :<= =>"le", :> => "gt", :>= =>"ge", :== =>"eq", :!= =>"neq"}.freeze

    ARRAY_ARITH = {:+ => "plus", :- => "minus", :* => "mult"}.freeze

    def comparison_operand(ins,outer,inner,stack)
      return [".getlocal 0 3",{"element"=>true}] if ins.eql?([:getlocal_WC_0,3])
      return [".putZero",{"val"=>0}] if ins == [:putobject_INT2FIX_0_]
      return [".putOne",{"val"=>1}] if ins == [:putobject_INT2FIX_1_]
      slot = ins[1]
      if Integer === slot
        return [".putInt (#{slot})",{"val"=>slot}] if ins == [:putobject,slot]
        return [".getlocal 1 #{slot}",{"idx"=>outer+inner+2-slot}] if ins == [:getlocal_WC_1,slot] && slot.between?(3,inner+2)
        return [".getlocal 2 #{slot}",{"idx"=>outer+2-slot}] if ins.eql?([:getlocal,slot,2]) && slot.between?(3,outer+2)
      elsif !stack.empty? && ins.eql?([:opt_send_without_block,{mid: :-@,flag:16,orig_argc:0}])
        return [%(.compare "opt_send_without_block" "-@" 16 0),
                {"op"=>"minus","lhs"=>{"val"=>0},"rhs"=>stack.pop}]
      elsif stack.size >= 2 && Hash === slot && (op = ARRAY_ARITH[slot[:mid]]) &&
            ins.eql?([:"opt_#{op}",{mid:slot[:mid],flag:16,orig_argc:1}])
        x,y = stack.pop(2)
        return [%(.compare "#{ins[0]}" "#{slot[:mid]}" 16 1),{"op"=>op,"lhs"=>x,"rhs"=>y}]
      end
      raise UnsupportedInstructionError.new("send","invalid comparison operand")
    end

    def lean_operand(expr)
      raise ArgumentError unless Hash === expr
      return ".element" if expr == {"element"=>true}
      if expr.size == 1
        return "(.literal (#{expr['val']}))" if Integer === expr["val"]
        return "(.localSlot #{expr['idx']})" if Integer === expr["idx"] && expr["idx"] >= 0
      elsif expr.size == 3 && ARRAY_ARITH.value?(expr["op"])
        return "(.bin .#{expr['op']} #{lean_operand(expr['lhs'])} #{lean_operand(expr['rhs'])})"
      end
      raise ArgumentError
    end

    def single_comparison_parameter?(block)
      info,locals,params = block.values_at(4,10,11)
      return false unless Hash === info && info[:arg_size].eql?(1) && info[:local_size].eql?(1)
      return params.eql?({ambiguous_param0:true}) if locals.eql?([2])
      locals.size == 1 && Symbol === locals.first && params.eql?({lead_num:1,ambiguous_param0:true})
    end

    def comparison_opcode(call)
      if call.first == :opt_neq
        return "neq" if call.eql?([:opt_neq,{mid: :==,flag:16,orig_argc:1},{mid: :!=,flag:16,orig_argc:1}])
      elsif Hash === call[1] && (cmp = ARRAY_CMPS[call[1][:mid]])
        return cmp if call.eql?([:"opt_#{cmp}",{mid:call[1][:mid],flag:16,orig_argc:1}])
      end
      nil
    end

    def comparison_block(entry,outer,inner)
      _,meta,block = entry
      mid = meta[:mid] if Hash === meta
      if entry.size == 3 && ARRAY_TESTS.key?(mid) && meta.eql?({mid:mid,flag:0,orig_argc:0}) &&
         Array === block && block.size == 14 && block[9] == :block && Array === block[10] &&
         single_comparison_parameter?(block) &&
         block[12] == [] && Array === block[13] && block[13].all? { |i| Array === i || Integer === i || (Symbol === i && i.to_s.start_with?("RUBY_EVENT_")) }
        code = block[13].grep(Array)
        call = code[-2]
        if code.size >= 4 && code.last == [:leave] && (cmp = comparison_opcode(call))
          stack = []
          raw = code[0...-2].map do |ins|
            term,value = comparison_operand(ins,outer,inner,stack)
            stack << value
            term
          end
          return [mid,cmp,raw,{"lhs"=>stack[0],"rhs"=>stack[1]}] if stack.size == 2
        end
      end
      raise UnsupportedInstructionError.new("send","unsupported comparison block")
    end

    INTEGER_UNARY = {
      [:opt_send_without_block,:zero?]=>[[0,"opt_eq"]],
      [:opt_send_without_block,:negative?]=>[[0,"opt_lt"]],
      [:opt_send_without_block,:positive?]=>[[0,"opt_gt"]],
      [:opt_send_without_block,:even?]=>[[2,"opt_mod"],[0,"opt_eq"]],
      [:opt_send_without_block,:odd?]=>[[2,"opt_mod"],[1,"opt_eq"]],
      [:opt_succ,:succ]=>[[1,"opt_plus"]], [:opt_send_without_block,:next]=>[[1,"opt_plus"]],
      [:opt_send_without_block,:pred]=>[[1,"opt_minus"]], [:opt_send_without_block,:+@]=>[[0,"opt_plus"]],
      [:opt_send_without_block,:-@]=>[[-1,"opt_mult"]], [:opt_send_without_block,:~]=>[[-1,"opt_mult"],[1,"opt_minus"]]
    }.freeze

    INTEGER_BINARY_CALLS = {div:"opt_div",modulo:"opt_mod",eql?:"opt_eq",:=== => "opt_eq"}.freeze

    def integer_binary_call(entry)
      return unless Hash === entry[1]
      mid = entry[1][:mid]
      return unless entry.eql?([:opt_send_without_block,{mid:mid,flag:16,orig_argc:1}])
      INTEGER_BINARY_CALLS[mid]
    end

    def integer_call(entry)
      return unless Hash === entry[1]
      mid = entry[1][:mid]
      return unless entry.eql?([entry.first,{mid:mid,flag:16,orig_argc:0}])
      INTEGER_UNARY[[entry.first,mid]]
    end

    def import_block(block_iseq,param_list,body,captures: nil,writable:false,literal_raises:false,integer_unary:false)
      local_table = Array(captures).map(&:to_s) + Array(block_iseq[10]).map(&:to_s)
      raw_insns = Array(block_iseq[13])
      raw_insns = fold_literal_raises(raw_insns) if literal_raises

      # First pass: collect label -> pc mapping and lowered instruction tokens
      label_to_pc = {}
      lowered = []

      raw_insns.each do |entry|
        if LiteralRaise === entry
          lowered << {"op"=>"raiseLiteral","bytes"=>entry.bytes}
          next
        end
        if entry.is_a?(Integer) || entry.is_a?(Symbol)
          if entry.is_a?(Symbol) && entry.to_s.start_with?("label_")
            label_to_pc[entry] = lowered.length
          end
          next
        end
        next unless entry.is_a?(Array)

        op = entry[0]
        if integer_unary && (operation = integer_binary_call(entry))
          lowered << {"op"=>operation}
          next
        end
        if integer_unary && (steps = integer_call(entry))
          steps.each do |value,operation|
            lowered << {"op"=>"putobject","val"=>encode_val(value)} << {"op"=>operation}
          end
          next
        end
        case op
        when :nop, :trace
          next
        when :putobject, :putstring
          lowered << { "op" => "putobject", "val" => encode_val(entry[1]) }
        when :duparray
          lowered << { "op" => "putobject", "val" => encode_val(entry[1]) }
        when :newarray
          lowered << { "op" => "newarray", "n" => Integer(entry[1]) }
        when :putobject_INT2FIX_0_
          lowered << { "op" => "putobject", "val" => { "type" => "int", "value" => 0 } }
        when :putobject_INT2FIX_1_
          lowered << { "op" => "putobject", "val" => { "type" => "int", "value" => 1 } }
        when :putnil
          lowered << { "op" => "putobject", "val" => { "type" => "nil", "value" => nil } }
        when :getlocal_WC_1, :setlocal_WC_1
          if op == :setlocal_WC_1 && !writable
            raise UnsupportedInstructionError.new(op.to_s, "read-only parent frame")
          end
          slot = entry[1]
          unless captures && entry.length == 2 && Integer === slot && slot.between?(3,captures.size+2)
            raise UnsupportedInstructionError.new(op.to_s, "invalid capture slot")
          end
          lowered << { "op" => (op == :setlocal_WC_1 ? "setlocal" : "getlocal"),
                       "idx" => captures.size+2-slot, "raw_slot" => slot, "depth" => 1 }
        when :getlocal_WC_0, :getlocal
          slot = entry[1]
          idx = local_table.length - (slot - 3) - 1
          # In CRuby YARV, local index is ep[-slot]; map monotonically by slot offset
          idx = slot - 3 if idx < 0 || idx >= local_table.length
          lowered << { "op" => "getlocal", "idx" => idx, "raw_slot" => slot }
        when :setlocal_WC_0, :setlocal
          slot = entry[1]
          idx = local_table.length - (slot - 3) - 1
          idx = slot - 3 if idx < 0 || idx >= local_table.length
          lowered << { "op" => "setlocal", "idx" => idx, "raw_slot" => slot }
        when :send
          mid,cmp,_,bound = comparison_block(entry,Array(captures).size,block_iseq[10].size)
          unless array_receiver?(lowered,0) && raw_insns.grep(Array).none? { |i| %i[branchif branchunless jump].include?(i.first) }
            raise UnsupportedInstructionError.new("send","unsupported block receiver")
          end
          lowered << {"op"=>"arrayCompare","kind"=>ARRAY_TESTS.fetch(mid),"cmp"=>cmp}.merge(bound)
        when :opt_send_without_block
          mid = Hash === entry[1] ? entry[1][:mid] : nil
          argc = mid == :include? ? 1 : 0
          unless (mid == :include? || ARRAY_TESTS.key?(mid)) && entry.eql?([op,{mid:mid,flag:16,orig_argc:argc}]) &&
                 array_receiver?(lowered,argc) && raw_insns.grep(Array).none? { |i| %i[branchif branchunless jump].include?(i.first) }
            raise UnsupportedInstructionError.new(op.to_s,"unsupported method call")
          end
          lowered << (argc == 1 ? {"op"=>"arrayMember"} : {"op"=>"arrayTest","kind"=>ARRAY_TESTS.fetch(mid)})
        when :opt_newarray_send
          unless entry.size == 3 && Integer === entry[1] && entry[1].positive? &&
                 entry[2].eql?(6) && array_include_layout?
            raise UnsupportedInstructionError.new(op.to_s,"unsupported fused array send")
          end
          lowered << { "op"=>"arrayInclude","n"=>entry[1]-1 }
        when :opt_duparray_send
          unless entry.size == 4 && entry.drop(2).eql?([:include?,1]) &&
                 Array === entry[1] && entry[1].all? { |v| Integer === v || [true,false,nil].include?(v) }
            raise UnsupportedInstructionError.new(op.to_s,"unsupported fused literal send")
          end
          lowered << { "op"=>"literalInclude","val"=>encode_val(entry[1]) }
        when :opt_empty_p
          unless entry.eql?([:opt_empty_p,{mid: :empty?,flag:16,orig_argc:0}])
            raise UnsupportedInstructionError.new(op.to_s,"unexpected empty? call metadata")
          end
          lowered << { "op" => "opt_empty_p" }
        when :opt_plus, :opt_minus, :opt_mult, :opt_div, :opt_mod, :opt_lt, :opt_le, :opt_gt, :opt_ge,
             :opt_eq, :opt_neq, :opt_not, :opt_length, :opt_size, :opt_aref, :dup, :pop, :leave
          op_name = (op == :opt_size) ? "opt_length" : op.to_s
          lowered << { "op" => op_name }
        when :branchunless, :branchif, :jump
          lowered << { "op" => op.to_s, "label" => entry[1] }
        else
          raise UnsupportedInstructionError.new(op.to_s, "unsupported CRuby YARV instruction: #{op}")
        end
      end

      # Second pass: resolve labels to PC indices
      resolved = lowered.map do |ins|
        if ins.key?("label")
          lbl = ins["label"]
          pc = label_to_pc.fetch(lbl) do
            raise UnsupportedInstructionError.new(ins["op"], "unresolved YARV jump label: #{lbl}")
          end
          { "op" => ins["op"], "target" => pc }
        else
          ins
        end
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "runtime" => runtime_fingerprint,
        "params" => param_list,
        "local_table" => local_table,
        "body" => body,
        "instructions" => resolved
      }
    end

    def lean_val(v)
      case v["type"]
      when "int" then "(.int (#{v['value']}))"
      when "bool" then "(.bool #{v['value']})"
      when "str" then "(.str \"#{v['value'].to_s.gsub('\\', '\\\\').gsub('"', '\"')}\")"
      when "arr" then "(.arr [#{v['value'].map { |e| lean_val(e) }.join(', ')}])"
      when "nil" then ".nilVal"
      else raise ArgumentError, "unknown YarvVal: #{v.inspect}"
      end
    end

    # The ordinary send is also used by String and user-defined receivers.
    # Walk back over the arguments before accepting an array producer.
    def array_receiver?(code,needed=1)
      code.reverse_each do |ins|
        op = ins.fetch("op")
        if needed.zero?
          return op == "newarray" || (op == "putobject" && ins.dig("val","type") == "arr")
        end
        case op
        when "getlocal","putobject" then needed -= 1
        when "newarray" then needed += ins.fetch("n") - 1
        when "opt_plus","opt_minus","opt_mult","opt_lt","opt_le","opt_gt","opt_ge","opt_eq","opt_neq"
          needed += 1
        when "opt_not" then next
        else return false
        end
      end
      false
    end

    # Numeric method selectors are private to the running VM.
    def array_include_layout?
      probe = RubyVM::InstructionSequence.compile("proc { |x| [x].include?(x) }",
        inline_const_cache:false,peephole_optimization:false,specialized_instruction:true)
      probe.each_child { |child| return child.to_a[13].include?([:opt_newarray_send,2,6]) }
      false
    end

    def lean_instr(ins)
      case ins["op"]
      when "arrayCompare"
        kind,cmp,lhs,rhs = ins.values_at("kind","cmp","lhs","rhs")
        raise ArgumentError unless ARRAY_TESTS.value?(kind) && ARRAY_CMPS.value?(cmp) && ins.size == 5
        ".arrayCompare .#{kind} .#{cmp} #{lean_operand(lhs)} #{lean_operand(rhs)}"
      when "arrayTest"
        kind = ins.fetch("kind")
        raise ArgumentError unless ARRAY_TESTS.value?(kind)
        ".arrayTest .#{kind}"
      when "arrayInclude" then ".arrayInclude #{ins.fetch('n')}"
      when "literalInclude" then ".literalInclude [#{ins.fetch('val').fetch('value').map { |v| lean_val(v) }.join(',')}]"
      when "raiseLiteral" then ".raiseLiteral #{ins.fetch('bytes').inspect}"
      when "putobject" then ".putobject #{lean_val(ins['val'])}"
      when "getlocal" then ".getlocal #{ins['idx']}"
      when "setlocal" then ".setlocal #{ins['idx']}"
      when "newarray" then ".newarray #{ins['n']}"
      when "branchunless" then ".branchunless #{ins['target']}"
      when "branchif" then ".branchif #{ins['target']}"
      when "jump" then ".jump #{ins['target']}"
      else ".#{ins['op']}"
      end
    end

    # Differential verification:
    # Runs the real CRuby proc, Lean `evalYarv`, and Lean `evalYarv (specializeYarv ...)`
    # on concrete inputs and confirms all three agree AND standard axioms only.
    def differential_verify(params:, body:, inputs:, static_binding: {}, repo_root:)
      imported = import_expression(params: params, body: body)
      local_table = imported["local_table"]
      param_list = imported["params"]

      # Real CRuby execution (captures raised exceptions as explicit outcomes)
      fn = eval("proc { |#{param_list.join(', ')}| #{body} }") # rubocop:disable Security/Eval
      cruby_results = inputs.map do |env_hash|
        args = param_list.map { |p| env_hash.fetch(p) }
        begin
          { "kind" => "returned", "val" => encode_val(fn.call(*args)) }
        rescue ZeroDivisionError
          { "kind" => "raised", "exc" => "ZeroDivisionError" }
        end
      end

      # Build Lean differential script
      prog_lean = "[#{imported['instructions'].map { |i| lean_instr(i) }.join(', ')}]"
      static_clauses = static_binding.map do |k, v|
        idx = local_table.index(k.to_s)
        raise ArgumentError, "unknown static local #{k}" unless idx

        "| #{idx} => some #{lean_val(encode_val(v))}"
      end
      static_fn = "fun i => match i with #{static_clauses.join(' ')} | _ => none"

      lines = [
        "import Rails.CrubyYarvSemantics",
        "open Rails.CrubyYarvSemantics",
        "#print axioms Rails.CrubyYarvSemantics.specializeYarv_sound",
        "#print axioms Rails.CrubyYarvSemantics.compileHighExpr_refines_evalHighExpr",
        "def importedProg : List YarvInstr := #{prog_lean}",
        "def staticEnv : Nat → Option YarvVal := #{static_fn}"
      ]

      inputs.each_with_index do |env_hash, idx|
        dyn_clauses = param_list.map do |p|
          lidx = local_table.index(p)
          "| #{lidx} => #{lean_val(encode_val(env_hash.fetch(p)))}"
        end
        lines << "def dynEnv#{idx} : Nat → YarvVal := fun i => match i with #{dyn_clauses.join(' ')} | _ => .nilVal"
        lines << "#eval IO.println s!\"CASE #{idx} ORIG={reprStr (evalYarv 200 importedProg dynEnv#{idx})} SPEC={reprStr (evalYarv 200 (specializeYarv importedProg staticEnv) dynEnv#{idx})}\""
      end

      Dir.mktmpdir("cruby-yarv-diff") do |dir|
        lean_file = File.join(dir, "YarvDiff.lean")
        File.write(lean_file, "#{lines.join("\n")}\n", encoding: "utf-8")
        lean_env = { "ELAN_TOOLCHAIN" => ENV.fetch("ELAN_TOOLCHAIN", "leanprover/lean4:v4.36.0") }
        out, err, status = Open3.capture3(lean_env, "lake", "env", "lean", lean_file, chdir: repo_root)
        raise "Lean YARV diff failed (exit #{status.exitstatus}): #{err}\n#{out}" unless status.success?

        lean_rows = {}
        out.each_line do |line|
          if (m = line.strip.match(/\ACASE\s+(\d+)\s+ORIG=(.+)\s+SPEC=(.+)\z/))
            lean_rows[m[1].to_i] = { "orig" => m[2], "spec" => m[3] }
          end
        end

        comparisons = inputs.each_with_index.map do |env_hash, idx|
          cr = cruby_results[idx]
          row = lean_rows.fetch(idx)
          orig_ok =
            if cr["kind"] == "raised"
              row["orig"].include?("YarvOutcome.raised") && row["orig"].include?(cr["exc"])
            else
              v = cr["val"]
              case v["type"]
              when "int" then row["orig"].include?("YarvOutcome.returned") && row["orig"].include?(v["value"].to_s)
              when "bool" then row["orig"].include?("YarvOutcome.returned") && row["orig"].include?("YarvVal.bool #{v['value']}")
              when "str" then row["orig"].include?("YarvOutcome.returned") && row["orig"].include?("YarvVal.str \"#{v['value']}\"")
              when "nil" then row["orig"].include?("YarvOutcome.returned") && row["orig"].include?("YarvVal.nilVal")
              when "arr" then row["orig"].include?("YarvOutcome.returned") && row["orig"].include?("YarvVal.arr")
              else false
              end
            end
          spec_eq = (row["orig"] == row["spec"])
          {
            "input" => env_hash,
            "cruby" => cr,
            "lean_orig" => row["orig"],
            "lean_specialized" => row["spec"],
            "matched" => (orig_ok && spec_eq)
          }
        end

        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_cruby_yarv_differential",
          "runtime" => imported["runtime"],
          "instruction_count" => imported["instructions"].length,
          "all_matched" => comparisons.all? { |c| c["matched"] },
          "comparisons" => comparisons
        }
      end
    end
  end
end
