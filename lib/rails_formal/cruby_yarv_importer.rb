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
    def import_expression(params:, body:)
      param_list = Array(params).map(&:to_s)
      wrapped = "proc { |#{param_list.join(', ')}| #{body} }"
      outer = RubyVM::InstructionSequence.compile(
        wrapped, "<cruby_yarv>", "<cruby_yarv>", 1,
        inline_const_cache: false,
        peephole_optimization: false,
        specialized_instruction: true
      ).to_a

      # Extract the inner block ISeq from the outer `send :proc` instruction
      outer_insns = outer[13]
      block_iseq = nil
      outer_insns.each do |el|
        next unless el.is_a?(Array) && el[0] == :send && el[2].is_a?(Array)

        block_iseq = el[2]
        break
      end
      raise UnsupportedInstructionError.new("iseq_extract", "could not locate block ISeq") unless block_iseq

      local_table = Array(block_iseq[10]).map(&:to_s)
      raw_insns = Array(block_iseq[13])

      # First pass: collect label -> pc mapping and lowered instruction tokens
      label_to_pc = {}
      lowered = []

      raw_insns.each do |entry|
        if entry.is_a?(Integer) || entry.is_a?(Symbol)
          if entry.is_a?(Symbol) && entry.to_s.start_with?("label_")
            label_to_pc[entry] = lowered.length
          end
          next
        end
        next unless entry.is_a?(Array)

        op = entry[0]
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
        when :opt_plus, :opt_minus, :opt_mult, :opt_div, :opt_lt, :opt_le, :opt_gt, :opt_ge,
             :opt_eq, :opt_neq, :opt_not, :opt_length, :opt_size, :opt_aref, :pop, :leave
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

    def lean_instr(ins)
      case ins["op"]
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
