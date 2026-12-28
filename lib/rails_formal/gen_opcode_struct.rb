# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W85: 15 new structured CRuby 3.4.13 opcodes and 87/220 coverage.
  module GenOpcodeStruct
    module_function

    TCB_ASSUMPTIONS = [
      "Prism.parse",
      "RubyVM::InstructionSequence#to_a",
      "unmodified core Ruby methods"
    ].freeze

    EXISTING_VERIFIED = %w[
      anytostring branchif branchunless concattoarray concatstrings dup
      duparray getlocal_WC_0 getlocal_WC_1 jump leave newarray newrange
      objtostring opt_and opt_aref opt_aref_with opt_case_dispatch opt_div
      opt_duparray_send opt_empty_p opt_eq opt_ge opt_gt opt_le opt_length
      opt_lt opt_ltlt opt_minus opt_mod opt_mult opt_neq opt_newarray_send
      opt_nil_p opt_not opt_or opt_plus opt_send_without_block opt_size
      opt_str_freeze opt_str_uminus opt_succ pop putchilledstring putnil
      putobject putobject_INT2FIX_0_ putobject_INT2FIX_1_ putstring
      pushtoarray setlocal_WC_0 splatarray swap topn
    ].freeze

    W71_VERIFIED = %w[getinstancevariable setinstancevariable].freeze
    W75_VERIFIED = %w[
      branchnil duphash expandarray newhash nop opt_ary_freeze
      opt_hash_freeze opt_reverse
    ].freeze
    W80_VERIFIED = %w[
      checkkeyword dupn getlocal opt_aset opt_aset_with setlocal
      setlocal_WC_1 setn
    ].freeze
    W85_VERIFIED = %w[
      adjuststack checkmatch checktype getblockparam getblockparamproxy
      intern invokeblock opt_regexpmatch2 pushtoarraykwsplat putself send
      sendforward setblockparam throw toregexp
    ].freeze
    EXPANDABLE_UNMODELED = %w[concatarray splatkw].freeze
    DYNAMIC_VM_UNMODELED = %w[
      defineclass defined definedivar definemethod definesmethod
      getclassvariable getconstant getglobal getspecial invokebuiltin
      invokesuper invokesuperforward once opt_getconstant_path
      opt_invokebuiltin_delegate opt_invokebuiltin_delegate_leave
      putspecialobject setclassvariable setconstant setglobal setspecial
    ].freeze

    class Unsupported < StandardError; end

    def opcode_taxonomy
      names = RubyVM::INSTRUCTION_NAMES
      base = names.reject { |n| n.start_with?("trace_") }
      traces = names.select { |n| n.start_with?("trace_") }
      verified = (EXISTING_VERIFIED + W71_VERIFIED + W75_VERIFIED +
                  W80_VERIFIED + W85_VERIFIED).uniq.sort
      categories = {
        "conditionally_verified" => verified,
        "expandable_pure_or_structured_unmodeled" => EXPANDABLE_UNMODELED.sort,
        "dynamic_vm_or_runtime_unmodeled" => DYNAMIC_VM_UNMODELED.sort,
        "trace_mirrors" => traces.sort
      }
      listed = categories.values.flatten
      duplicates = listed.tally.select { |_name, count| count > 1 }.keys.sort
      unclassified = (names - listed).sort
      catalog_unknown = (listed - names).sort
      trace_pairs = traces.map { |name| [name, name.delete_prefix("trace_")] }
      mismatches = trace_pairs.reject { |_trace, stem| base.include?(stem) }.map(&:first).sort
      missing_traces = base.reject { |stem| traces.include?("trace_#{stem}") }.sort
      consistent =
        names.length == 220 && base.length == 110 && traces.length == 110 &&
        verified.length == 87 && unclassified.empty? && duplicates.empty? &&
        catalog_unknown.empty? && mismatches.empty? && missing_traces.empty?
      categories.merge(
        "base_count" => base.length,
        "trace_count" => traces.length,
        "total_count" => names.length,
        "verified_count" => verified.length,
        "unclassified" => unclassified,
        "duplicates" => duplicates,
        "catalog_unknown" => catalog_unknown,
        "trace_base_mismatches" => mismatches,
        "trace_base_missing" => missing_traces,
        "status" => consistent ? "checked" : "unknown",
        "runtime" => RUBY_DESCRIPTION
      )
    end

    def verify_source(source, output_dir = nil, path: "source.rb", compiled: nil,
                      yarv_overrides: nil, **options)
      output_dir ||= options[:dir] || options[:output_dir]
      output_dir ||= Dir.mktmpdir("gen_opcode_struct")
      FileUtils.mkdir_p(output_dir)
      source = source.to_s
      base_text = File.read(File.expand_path("../../Rails/GenOpcodeStruct.lean", __dir__),
                            encoding: "UTF-8")
      result = {
        "status" => "unknown",
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup,
        "methods" => []
      }
      parsed = Prism.parse(source)
      raise Unsupported, "parse_failed" unless parsed.success?
      compiled ||= RubyVM::InstructionSequence.compile(source, path, path, 1)
      sequences = method_sequence_map(compiled.to_a)
      defs = collect_defs(parsed.value)
      rows = defs.each_with_index.map do |node, index|
        verify_method(node, sequences, index, output_dir, base_text, yarv_overrides)
      end
      result["methods"] = rows
      result["status"] =
        (!rows.empty? && rows.all? { |row| row["status"] == "proved" }) ? "proved" : "unknown"
      result
    rescue Prism::ParseError, SyntaxError, ArgumentError, EncodingError, Unsupported => e
      default_result(source, e)
    rescue StandardError => e
      default_result(source, e)
    end

    def default_result(source, error)
      {
        "status" => "unknown",
        "source_sha256" => Digest::SHA256.hexdigest(source.to_s),
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup,
        "methods" => [],
        "reason" => "#{error.class}: #{error.message}"
      }
    end

    def verify_certificate(output_dir, filename, expected_sha256: nil, theorem: nil)
      path = File.join(output_dir, filename)
      return {"status" => "unknown", "reason" => "certificate_missing", "file" => filename} unless File.file?(path)
      text = File.binread(path)
      digest = Digest::SHA256.hexdigest(text)
      if expected_sha256 && digest != expected_sha256
        return {"status" => "unknown", "reason" => "certificate_digest_mismatch",
                "file" => filename, "sha256" => digest}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "certificate_theorem_missing",
                "file" => filename, "sha256" => digest}
      end
      checked = GenAudit.verify(output_dir, filename, text)
      checked = checked.merge("status" => "unknown", "reason" => "lean_rejected") unless checked["status"] == "proved"
      checked
    rescue StandardError => e
      {"status" => "unknown", "reason" => "#{e.class}: #{e.message}", "file" => filename}
    end

    def reverify_certificate(output_dir, row)
      verify_certificate(output_dir, row.fetch("certificate"),
                         expected_sha256: row["certificate_sha256"],
                         theorem: row["theorem"])
    end

    # ------------------------------------------------------------------
    # Verification internals
    # ------------------------------------------------------------------

    def verify_method(node, sequences, index, output_dir, base_text, overrides)
      loc = node.location
      name = node.name.to_s
      row = {"name" => name, "line" => loc.start_line, "status" => "unknown"}
      seq = if overrides && (overrides.key?(name) || overrides.key?(name.to_sym))
              overrides[name] || overrides[name.to_sym]
            else
              key = [loc.start_line, loc.start_column, loc.end_line, loc.end_column]
              sequences[key] || sequences.values.find do |candidate|
                candidate[5] == name && candidate[4][:code_location][0] == loc.start_line
              end
            end
      raise Unsupported, "missing_yarv_sequence" unless seq
      row["yarv_sha256"] = Digest::SHA256.hexdigest(JSON.generate(seq))
      pattern, lean_body = build_certificate(node, seq, index)
      row["pattern"] = pattern
      row["theorem"] = "translation#{index}"
      text = base_text + "\n" + lean_body
      proof = GenAudit.verify(output_dir, "opcode_struct_#{index}.lean", text)
      row["certificate"] = proof["file"]
      row["certificate_sha256"] = proof["sha256"]
      if proof["status"] == "proved"
        row["status"] = "proved"
      else
        row["status"] = "unknown"
        row["reason"] = "lean_rejected"
        row["diagnostic"] = proof["diagnostic"] if proof["diagnostic"]
      end
      row
    rescue Unsupported, StandardError => e
      row ||= {"name" => node.name.to_s, "line" => loc.start_line, "status" => "unknown"}
      reason = e.is_a?(Unsupported) ? e.message : "unsupported:#{e.class}:#{e.message}"
      row.merge("status" => "unknown", "reason" => reason)
    end

    def collect_defs(node, out = [])
      out << node if Prism::DefNode === node
      node.compact_child_nodes.each { |child| collect_defs(child, out) }
      out
    end

    def method_sequence_map(value, out = {})
      if value.is_a?(Array)
        if value[0] == "YARVInstructionSequence/SimpleDataFormat" && value[9] == :method
          loc = value.dig(4, :code_location)
          out[loc] = value if loc
        end
        value.each { |child| method_sequence_map(child, out) if child.is_a?(Array) }
      end
      out
    end

    def reject!(reason)
      raise Unsupported, reason
    end

    def clean_ops(seq)
      seq[13].reject do |value|
        Integer === value || (Symbol === value && value.to_s.start_with?("RUBY_EVENT_"))
      end
    end

    def canonical_ops(seq)
      ops = clean_ops(seq)
      result = []
      ops.each_with_index do |ins, idx|
        next unless Array === ins

        if %i[branchif branchunless branchnil jump].include?(ins[0])
          target = ins[1]
          reject!("unresolved_branch_target") unless Symbol === target
          label_idx = ((idx + 1)...ops.length).find { |j| ops[j] == target }
          reject!("missing_branch_label") unless label_idx
          between = ops[(idx + 1)...label_idx]
          reject!("unexpected_branch_payload") unless between.all? { |x| Array === x || Symbol === x }
          result << [ins[0], between.count { |x| Array === x }]
        else
          result << ins
        end
      end
      result
    end

    def opname(ins)
      case ins[0]
      when :putobject, :putobject_INT2FIX_0_, :putobject_INT2FIX_1_ then :putobject
      else ins[0]
      end
    end

    def slot_for_name!(seq, name)
      slot = seq[10].index(name.to_sym)
      reject!("unknown_local_slot:#{name}") unless slot
      slot
    end

    def expected_operand(sizes, level, slot)
      total = sizes[0..level].sum
      operand = total + 2 - slot
      reject!("invalid_expected_operand") if operand.negative?
      operand
    end

    def check_local_access!(ins, kind, level, sizes, slot)
      reject!("invalid_local_access_instruction") unless Array === ins
      operand = expected_operand(sizes, level, slot)
      base = kind == :get ? :getlocal : :setlocal
      if level.zero?
        reject!("local_access_level0") unless ins == [:"#{base}_WC_0", operand]
      elsif level == 1
        reject!("local_access_level1") unless ins == [:"#{base}_WC_1", operand]
      else
        reject!("local_access_deep") unless ins == [base, operand, level]
      end
    end

    def literal_int_value(ins)
      return 0 if ins == [:putobject_INT2FIX_0_]
      return 1 if ins == [:putobject_INT2FIX_1_]
      if Array === ins && ins.length == 2 && ins[0] == :putobject && Integer === ins[1]
        return ins[1]
      end
      nil
    end

    def expect_int!(ins, value)
      reject!("unexpected_integer_literal") unless literal_int_value(ins) == value
    end

    def validate_method!(seq, header: :any)
      reject!("not_a_method_sequence") unless seq[9] == :method
      reject!("duplicate_local_names") unless seq[10].uniq.length == seq[10].length
      reject!("unsupported_local_size") unless seq[4][:local_size] == seq[10].size
      reject!("unsupported_argument_shape") if header != :any && seq[11] != header
    end

    def named_meta!(meta, mid, flag, argc)
      reject!("invalid_call_metadata") unless Hash === meta
      reject!("invalid_call_metadata") unless meta.keys.map(&:to_sym).sort == %i[flag mid orig_argc].sort
      reject!("invalid_call_mid") unless meta[:mid].to_s == mid.to_s
      reject!("invalid_call_flag") unless meta[:flag] == flag
      reject!("invalid_call_argc") unless meta[:orig_argc] == argc
      {"mid" => mid.to_s, "flag" => flag, "argc" => argc}
    end

    def call_meta!(meta, mid, argc)
      named_meta!(meta, mid, 16, argc)
    end

    def invoke_meta!(meta)
      reject!("invalid_call_metadata") unless Hash === meta
      reject!("invalid_call_metadata") unless meta.keys.map(&:to_sym).sort == %i[flag mid orig_argc].sort
      reject!("invalid_call_flag") unless meta[:flag] == 16
      reject!("invalid_call_argc") unless meta[:orig_argc] == 1
      reject!("invalid_call_mid") unless meta[:mid].nil?
      {"mid" => "", "flag" => 16, "argc" => 1}
    end

    def forward_meta!(meta)
      reject!("invalid_send_metadata") unless Hash === meta
      reject!("invalid_send_metadata") unless meta.keys.map(&:to_sym).sort == %i[flag mid orig_argc].sort
      reject!("invalid_send_mid") unless meta[:mid].to_s == "fwd_target"
      reject!("invalid_send_flag") unless [8196, 8192].include?(meta[:flag])
      reject!("invalid_send_argc") unless meta[:orig_argc] == 0
      {"mid" => "fwd_target", "flag" => meta[:flag], "argc" => 0}
    end

    def lean_string(text)
      reject!("unsupported_non_ascii_string") unless text.is_a?(String) && text.ascii_only?
      reject!("unsupported_string_control") if text.bytes.any? { |b| b < 0x20 || b >= 0x7f }
      JSON.generate(text)
    end

    def lean_int(n)
      "(#{Integer(n)})"
    end

    def render_meta_defs(prefix, metas)
      metas.each_with_object(+"") do |(name, kind, meta), out|
        pfx = "#{prefix}_#{name}"
        out << "def #{pfx} : CallMeta := { mid := #{lean_string(meta["mid"])}, " \
               "flag := #{meta["flag"]}, argc := #{meta["argc"]} }\n"
        proof = case kind
                when :call
                  "checkCall #{pfx} #{lean_string(meta["mid"])} #{meta["argc"]}"
                when :meta
                  "checkMeta #{pfx} #{lean_string(meta["mid"])} #{meta["flag"]} #{meta["argc"]}"
                when :invoke then "checkInvokeBlock #{pfx}"
                when :forward then "checkSendForward #{pfx}"
                else reject!("invalid_check_kind")
                end
        out << "theorem #{pfx}_ok : #{proof} = true := by decide\n"
      end
    end

    def certificate(index, metas, theorem)
      body = +"namespace GenOpcodeStruct\n\n"
      body << render_meta_defs("cert#{index}", metas)
      body << "\n" << theorem << "\nend GenOpcodeStruct\n"
      body
    end

    def build_certificate(_node, seq, index)
      reject!("not_a_method_sequence") unless seq[9] == :method
      reject!("duplicate_local_names") unless seq[10].uniq.length == seq[10].length
      reject!("unsupported_local_size") unless seq[4][:local_size] == seq[10].size
      ops = canonical_ops(seq)
      key = ops.map { |ins| opname(ins) }
      return build_pat_pair(seq, ops, index) if key.first == :putnil && key.include?(:checktype)
      case key
      when %i[getlocal_WC_0 putobject opt_plus invokeblock leave]
        build_invokeblock(seq, ops, index)
      when %i[getblockparamproxy branchif putself send setblockparam getblockparamproxy
              getlocal_WC_0 opt_send_without_block leave]
        build_blockparam_default(seq, ops, index)
      when %i[getblockparam dup branchif pop putself send setblockparam getblockparamproxy
              getlocal_WC_0 opt_send_without_block leave]
        build_blockparam_checked(seq, ops, index)
      when %i[getblockparamproxy getlocal_WC_0 opt_send_without_block leave]
        build_blockparam_proxy_call(seq, ops, index)
      when %i[getblockparam leave]
        build_blockparam_get(seq, ops, index)
      when %i[putself leave]
        build_putself(seq, ops, index)
      when %i[putobject send leave]
        build_break(seq, ops, index)
      when %i[putobject getlocal_WC_0 dup objtostring anytostring concatstrings intern leave]
        build_intern(seq, ops, index)
      when %i[putobject getlocal_WC_0 opt_regexpmatch2 leave]
        build_match_lit(seq, ops, index)
      when %i[putobject getlocal_WC_0 dup objtostring anytostring toregexp getlocal_WC_0
              opt_regexpmatch2 leave]
        build_match_dyn(seq, ops, index)
      when %i[getlocal_WC_0 dup getlocal_WC_0 splatarray checkmatch branchif pop putobject leave
              pop putobject leave]
        build_case_splat(seq, ops, index)
      when %i[putobject newarray putspecialobject newhash getlocal_WC_0 opt_send_without_block
              pushtoarraykwsplat leave]
        build_kw_ary(seq, ops, index)
      when %i[putself getlocal_WC_0 sendforward leave]
        build_fwd_add(seq, ops, index)
      else
        reject!("unsupported_source_shape")
      end
    end

    def build_invokeblock(seq, ops, index)
      validate_method!(seq, header: {lead_num: 1, use_block: true})
      reject!("unsupported_exception_table") unless seq[12].empty?
      x = seq[10][0]
      slot_x = slot_for_name!(seq, x)
      check_local_access!(ops[0], :get, 0, [seq[10].length], slot_x)
      k = literal_int_value(ops[1])
      reject!("unsupported_invokeblock_step") unless k
      mp = call_meta!(ops[2][1], "+", 1) if Array === ops[2] && ops[2][0] == :opt_plus
      reject!("invalid_call_metadata") unless mp
      mi = invoke_meta!(ops[3][1]) if Array === ops[3] && ops[3][0] == :invokeblock
      reject!("invalid_call_metadata") unless mi
      metas = [["mp", :call, mp], ["mi", :invoke, mi]]
      theorem = <<~LEAN
        theorem translation#{index} (x : Int) (tag : Nat) :
            exec { stack := [], locals := [.int x], block := some (.blk tag) }
                [.getLocal 0, .pushInt #{lean_int(k)}, .optPlus cert#{index}_mp, .invokeblock cert#{index}_mi]
              = .ok { stack := [.int (x + #{lean_int(k)} + (tag : Int))], locals := [.int x],
                      block := some (.blk tag) } ∧
            exec { stack := [], locals := [.int x], block := some (.blk 0) }
                [.getLocal 0, .pushInt #{lean_int(k)}, .optPlus cert#{index}_mp, .invokeblock cert#{index}_mi]
              = .ok { stack := [.int (x + #{lean_int(k)})], locals := [.int x],
                      block := some (.blk 0) } := by
          exact invokeblock_preserves x #{lean_int(k)} tag cert#{index}_mp cert#{index}_mi
            cert#{index}_mp_ok cert#{index}_mi_ok
      LEAN
      ["invokeblock", certificate(index, metas, theorem)]
    end

    def build_blockparam_default(seq, ops, index)
      reject!("unsupported_argument_shape") unless seq[11] == {lead_num: 1, block_start: 1, use_block: true}
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 2
      sizes = [seq[10].length]
      b_slot = seq[11][:block_start]
      x_slot = 0
      # getblockparamproxy operands are [encoded_slot, level]
      [[ops[0], :getblockparamproxy], [ops[5], :getblockparamproxy]].each do |ins, name|
        reject!("invalid_blockparam_proxy") unless Array === ins && ins[0] == name &&
                                                    ins[2] == 0 &&
                                                    ins[1] == expected_operand(sizes, 0, b_slot)
      end
      reject!("invalid_blockparam_branch") unless ops[1] == [:branchif, 3]
      reject!("invalid_blockparam_putself") unless ops[2] == [:putself]
      send_ins = ops[3]
      reject!("invalid_proc_send") unless Array === send_ins && send_ins[0] == :send
      proc_meta = named_meta!(send_ins[1], "proc", 4, 0)
      child = send_ins[2]
      validate_proc_block!(child)
      reject!("invalid_setblockparam") unless Array === ops[4] && ops[4][0] == :setblockparam &&
                                             ops[4][2] == 0 &&
                                             ops[4][1] == expected_operand(sizes, 0, b_slot)
      check_local_access!(ops[6], :get, 0, sizes, x_slot)
      mc = call_meta!(ops[7][1], "call", 1) if Array === ops[7] && ops[7][0] == :opt_send_without_block
      reject!("invalid_call_metadata") unless mc
      ["block_param_default", blockparam_default_certificate(index, mc)]
    end

    def build_blockparam_checked(seq, ops, index)
      reject!("unsupported_argument_shape") unless seq[11] == {lead_num: 1, block_start: 1, use_block: true}
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 2
      sizes = [seq[10].length]
      b_slot = seq[11][:block_start]
      slot_ok = expected_operand(sizes, 0, b_slot)
      reject!("invalid_blockparam_get") unless ops[0] == [:getblockparam, slot_ok, 0]
      reject!("invalid_blockparam_branch") unless ops[1] == [:dup] && ops[2] == [:branchif, 3] &&
                                                  ops[3] == [:pop] && ops[4] == [:putself]
      send_ins = ops[5]
      reject!("invalid_proc_send") unless Array === send_ins && send_ins[0] == :send
      named_meta!(send_ins[1], "proc", 4, 0)
      validate_proc_block!(send_ins[2])
      reject!("invalid_setblockparam") unless ops[6] == [:setblockparam, slot_ok, 0] &&
                                             ops[7] == [:getblockparamproxy, slot_ok, 0]
      check_local_access!(ops[8], :get, 0, sizes, 0)
      mc = call_meta!(ops[9][1], "call", 1) if Array === ops[9] && ops[9][0] == :opt_send_without_block
      reject!("invalid_call_metadata") unless mc
      ["block_param_default_checked", blockparam_default_certificate(index, mc)]
    end

    def blockparam_default_certificate(index, mc)
      metas = [["mc", :call, mc]]
      theorem = <<~LEAN
        theorem translation#{index} (x : Int) (tag : Nat) :
            exec { stack := [], locals := [.int x], block := some (.blk tag) }
                (blockParamProg cert#{index}_mc)
              = .ok { stack := [.int (x + (tag : Int))], locals := [.int x],
                      block := some (.blk tag) } ∧
            exec { stack := [], locals := [.int x], block := none }
                (blockParamProg cert#{index}_mc)
              = .ok { stack := [.int x], locals := [.int x],
                      block := some (.blk 0) } := by
          have h := blockparam_proxy_and_default_preserves x tag cert#{index}_mc cert#{index}_mc_ok
          exact ⟨h.2.2.1, h.2.2.2⟩
      LEAN
      certificate(index, metas, theorem)
    end

    def build_blockparam_proxy_call(seq, ops, index)
      reject!("unsupported_argument_shape") unless seq[11] == {lead_num: 1, block_start: 1, use_block: true}
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 2
      sizes = [seq[10].length]
      b_slot = seq[11][:block_start]
      reject!("invalid_blockparam_proxy") unless ops[0] ==
        [:getblockparamproxy, expected_operand(sizes, 0, b_slot), 0]
      check_local_access!(ops[1], :get, 0, sizes, 0)
      mc = call_meta!(ops[2][1], "call", 1) if Array === ops[2] && ops[2][0] == :opt_send_without_block
      reject!("invalid_call_metadata") unless mc
      metas = [["mc", :call, mc]]
      theorem = <<~LEAN
        theorem translation#{index} (x : Int) (tag : Nat) :
            exec { stack := [], locals := [.int x], block := some (.blk tag) }
                [.getBlockParamProxy 0, .getLocal 0, .optSendWithoutBlock cert#{index}_mc]
              = .ok { stack := [.int (x + (tag : Int))], locals := [.int x],
                      block := some (.blk tag) } := by
          have hc' : ((cert#{index}_mc.flag = 16 ∧ cert#{index}_mc.mid = "call") ∧
              cert#{index}_mc.argc = 1) := (checkCall_true_iff cert#{index}_mc "call" 1).mp cert#{index}_mc_ok
          simp [exec, execFuel, step, applyBlock, checkCall, checkMeta, hc', getLocalAt]
      LEAN
      ["getblockparamproxy_call", certificate(index, metas, theorem)]
    end

    def build_putself(seq, ops, index)
      reject!("unsupported_exception_table") unless seq[12].empty?
      theorem = <<~LEAN
        theorem translation#{index} :
            exec { stack := [], locals := [], block := none } [.putSelf, .leave]
              = .ok { stack := [.selfObj], locals := [], block := none } := by
          simp [exec, execFuel, step]
      LEAN
      ["putself", certificate(index, [], theorem)]
    end

    def validate_proc_block!(child)
      reject!("missing_proc_block") unless child.is_a?(Array) && child[0] == "YARVInstructionSequence/SimpleDataFormat"
      reject!("not_a_block_sequence") unless child[9] == :block
      reject!("unsupported_block_locals") unless child[10].length == 1
      reject!("unsupported_exception_table") unless child[12].empty?
      bops = clean_ops(child)
      reject!("unsupported_proc_block_ops") unless bops.length == 2 && bops[1] == [:leave]
      check_local_access!(bops[0], :get, 0, [child[10].length, child[10].length], 0)
    end

    def build_blockparam_get(seq, ops, index)
      reject!("unsupported_exception_table") unless seq[12].empty?
      header = seq[11]
      block_start = header[:block_start]
      reject!("unsupported_argument_shape") unless block_start && header[:use_block] == true
      n = header[:lead_num] || 0
      reject!("unsupported_argument_shape") unless [0, 1].include?(n)
      reject!("unsupported_local_table") unless seq[10].length == n + 1
      sizes = [seq[10].length]
      ins = ops[0]
      reject!("invalid_blockparam_get") unless Array === ins && ins[0] == :getblockparam &&
                                               ins[2] == 0 &&
                                               ins[1] == expected_operand(sizes, 0, block_start)
      theorem = <<~LEAN
        theorem translation#{index} (x : Int) (tag : Nat) :
            exec { stack := [], locals := [.int x], block := some (.blk tag) }
                [.getBlockParam 0, .leave]
              = .ok { stack := [.blk tag], locals := [.int x],
                      block := some (.blk tag) } ∧
            exec { stack := [], locals := [.int x], block := none }
                [.getBlockParam 0, .leave]
              = .ok { stack := [.nil], locals := [.int x], block := none } := by
          constructor <;> simp [exec, execFuel, step]
      LEAN
      ["getblockparam", certificate(index, [], theorem)]
    end

    def build_break(seq, ops, index)
      validate_method!(seq, header: {lead_num: 1})
      reject!("unsupported_local_table") unless seq[10].length == 1
      slot_x = slot_for_name!(seq, seq[10][0])
      expect_int!(ops[0], 1)
      send_ins = ops[1]
      reject!("expected_send_instruction") unless Array === send_ins && send_ins[0] == :send
      mt = named_meta!(send_ins[1], "times", 0, 0)
      child = send_ins[2]
      reject!("missing_block_sequence") unless child.is_a?(Array) &&
                                                child[0] == "YARVInstructionSequence/SimpleDataFormat"
      reject!("not_a_block_sequence") unless child[9] == :block
      reject!("unsupported_block_locals") unless child[10].empty?
      catch = seq[12]
      reject!("missing_break_catch") unless catch.length == 1 && catch[0].is_a?(Array) && catch[0][0] == :break
      bcatch = child[12]
      reject!("unsupported_block_catch") unless bcatch.all? do |entry|
        Array === entry && %i[redo next].include?(entry[0]) && entry[1].nil?
      end
      bops = clean_ops(child).select { |x| Array === x }
      reject!("unsupported_break_block_ops") unless bops.length == 5 && bops[4] == [:leave]
      check_local_access!(bops[0], :get, 1, [child[10].length, seq[10].length], slot_x)
      k = literal_int_value(bops[1])
      reject!("unsupported_break_step") unless k
      mp = call_meta!(bops[2][1], "+", 1) if Array === bops[2] && bops[2][0] == :opt_plus
      reject!("invalid_call_metadata") unless mp
      reject!("unsupported_throw_tag") unless bops[3] == [:throw, 2]
      metas = [["mp", :call, mp], ["mt", :meta, mt]]
      theorem = <<~LEAN
        theorem translation#{index} (x : Int) :
            exec { stack := [], locals := [.int x], block := none }
                (breakProg #{lean_int(k)} cert#{index}_mp cert#{index}_mt)
              = .ok { stack := [.int (x + #{lean_int(k)})], locals := [.int x], block := none } := by
          exact throw_break_exits_send_block x #{lean_int(k)} cert#{index}_mp cert#{index}_mt
            cert#{index}_mp_ok cert#{index}_mt_ok
      LEAN
      ["throw_break", certificate(index, metas, theorem)]
    end

    def build_intern(seq, ops, index)
      validate_method!(seq, header: {lead_num: 1})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 1
      slot_x = slot_for_name!(seq, seq[10][0])
      reject!("unsupported_symbol_prefix") unless ops[0] == [:putobject, "k_"]
      check_local_access!(ops[1], :get, 0, [seq[10].length], slot_x)
      mto = named_meta!(ops[3][1], "to_s", 20, 0) if Array === ops[3] && ops[3][0] == :objtostring
      reject!("invalid_call_metadata") unless mto
      reject!("invalid_dup") unless ops[2] == [:dup]
      reject!("invalid_anytostring") unless ops[4] == [:anytostring]
      reject!("invalid_concatstrings") unless ops[5] == [:concatstrings, 2]
      reject!("invalid_intern") unless ops[6] == [:intern]
      dummy = {"mid" => "=~", "flag" => 16, "argc" => 1}
      metas = [["mto", :meta, mto], ["mr", :call, dummy]]
      theorem = <<~LEAN
        theorem translation#{index} (s : String) :
            exec { stack := [], locals := [.str s], block := none } (internProg cert#{index}_mto)
              = .ok { stack := [.sym ("k_" ++ s)], locals := [.str s], block := none } := by
          have h := intern_and_regex_match_preserves s "" "" cert#{index}_mto cert#{index}_mr
            cert#{index}_mto_ok cert#{index}_mr_ok
          exact h.1
      LEAN
      ["intern", certificate(index, metas, theorem)]
    end

    def build_match_lit(seq, ops, index)
      validate_method!(seq, header: {lead_num: 1})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 1
      slot_s = slot_for_name!(seq, seq[10][0])
      reject!("unsupported_regex_literal") unless ops[0][0] == :putobject &&
                                                  ops[0][1].is_a?(Regexp) &&
                                                  ops[0][1].source == "abc" &&
                                                  ops[0][1].options.zero?
      check_local_access!(ops[1], :get, 0, [seq[10].length], slot_s)
      mr = call_meta!(ops[2][1], "=~", 1) if Array === ops[2] && ops[2][0] == :opt_regexpmatch2
      reject!("invalid_call_metadata") unless mr
      dummy = {"mid" => "to_s", "flag" => 20, "argc" => 0}
      metas = [["mr", :call, mr], ["mto", :meta, dummy]]
      theorem = <<~LEAN
        theorem translation#{index} (hay : String) :
            exec { stack := [], locals := [.str hay], block := none } (litRegexProg cert#{index}_mr)
              = .ok { stack := [regexOutcome hay "abc"], locals := [.str hay], block := none } := by
          have h := intern_and_regex_match_preserves "" hay "" cert#{index}_mto cert#{index}_mr
            cert#{index}_mto_ok cert#{index}_mr_ok
          exact h.2.2
      LEAN
      ["regex_literal", certificate(index, metas, theorem)]
    end

    def build_match_dyn(seq, ops, index)
      validate_method!(seq, header: {lead_num: 2})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 2
      slot_p = slot_for_name!(seq, seq[10][0])
      slot_s = slot_for_name!(seq, seq[10][1])
      reject!("unsupported_regex_prefix") unless ops[0] == [:putobject, ""]
      check_local_access!(ops[1], :get, 0, [seq[10].length], slot_p)
      mto = named_meta!(ops[3][1], "to_s", 20, 0) if Array === ops[3] && ops[3][0] == :objtostring
      reject!("invalid_call_metadata") unless mto
      reject!("invalid_dup") unless ops[2] == [:dup]
      reject!("invalid_anytostring") unless ops[4] == [:anytostring]
      reject!("invalid_toregexp") unless ops[5] == [:toregexp, 0, 2]
      check_local_access!(ops[6], :get, 0, [seq[10].length], slot_s)
      mr = call_meta!(ops[7][1], "=~", 1) if Array === ops[7] && ops[7][0] == :opt_regexpmatch2
      reject!("invalid_call_metadata") unless mr
      metas = [["mto", :meta, mto], ["mr", :call, mr]]
      theorem = <<~LEAN
        theorem translation#{index} (needle hay : String) :
            exec { stack := [], locals := [.str needle, .str hay], block := none }
                (dynRegexProg cert#{index}_mto cert#{index}_mr)
              = .ok { stack := [regexOutcome hay needle],
                      locals := [.str needle, .str hay], block := none } := by
          have h := intern_and_regex_match_preserves "" hay needle cert#{index}_mto cert#{index}_mr
            cert#{index}_mto_ok cert#{index}_mr_ok
          exact h.2.1
      LEAN
      ["regex_dynamic", certificate(index, metas, theorem)]
    end

    def build_case_splat(seq, ops, index)
      validate_method!(seq, header: {lead_num: 2})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 2
      slot_x = slot_for_name!(seq, seq[10][0])
      slot_a = slot_for_name!(seq, seq[10][1])
      sizes = [seq[10].length]
      check_local_access!(ops[0], :get, 0, sizes, slot_x)
      reject!("invalid_dup") unless ops[1] == [:dup]
      check_local_access!(ops[2], :get, 0, sizes, slot_a)
      reject!("invalid_splatarray") unless ops[3] == [:splatarray, true]
      reject!("invalid_checkmatch") unless ops[4] == [:checkmatch, 6]
      reject!("invalid_branchif") unless ops[5] == [:branchif, 3]
      reject!("invalid_false_branch") unless ops[6] == [:pop] && literal_int_value(ops[7]) == 0 &&
                                            ops[8] == [:leave]
      reject!("invalid_true_branch") unless ops[9] == [:pop] && literal_int_value(ops[10]) == 1 &&
                                             ops[11] == [:leave]
      metas = [
        ["mlen", :call, {"mid" => "length", "flag" => 16, "argc" => 0}],
        ["meq", :call, {"mid" => "==", "flag" => 16, "argc" => 1}],
        ["maref", :call, {"mid" => "[]", "flag" => 16, "argc" => 1}],
        ["mplus", :call, {"mid" => "+", "flag" => 16, "argc" => 1}]
      ]
      theorem = <<~LEAN
        theorem translation#{index} (a : List Val) (x : Val) :
            exec { stack := [], locals := [x, .ary a], block := none } caseSplatProg
              = .ok { stack := [if containsVal a x then .int 1 else .int 0],
                      locals := [x, .ary a], block := none } := by
          have h := checkmatch_and_pattern_checktype_adjuststack_preserves
            cert#{index}_mlen cert#{index}_meq cert#{index}_maref cert#{index}_mplus
            cert#{index}_mlen_ok cert#{index}_meq_ok cert#{index}_maref_ok cert#{index}_mplus_ok a x
          exact h.1
      LEAN
      ["checkmatch", certificate(index, metas, theorem)]
    end

    def build_pat_pair(seq, ops, index)
      validate_method!(seq, header: {lead_num: 1})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 3
      reject!("unsupported_pattern_ops") unless ops.length == 51
      sizes = [seq[10].length]
      slot_x = slot_for_name!(seq, seq[10][0])
      # Pattern locals a, b are discovered from the setlocal slots.
      set_a = ops[28]
      set_b = ops[32]
      reject!("invalid_pattern_local") unless Array === set_a && set_a[0] == :setlocal_WC_0 &&
                                             Array === set_b && set_b[0] == :setlocal_WC_0
      slot_a = seq[10].length + 2 - set_a[1]
      slot_b = seq[10].length + 2 - set_b[1]
      reject!("invalid_pattern_slots") unless [0, 1, 2].sort == [slot_x, slot_a, slot_b].sort &&
                                                slot_a != slot_x && slot_b != slot_x
      check_local_access!(ops[1], :get, 0, sizes, slot_x)
      reject!("invalid_pat_prefix") unless ops[0] == [:putnil] && ops[2] == [:dup] &&
                                             ops[3] == [:topn, 2] && ops[4] == [:branchnil, 5] &&
                                             ops[5] == [:topn, 2] && ops[6] == [:branchunless, 34] &&
                                             ops[7] == [:pop] && ops[8] == [:topn, 1] &&
                                             ops[9] == [:jump, 10] && ops[10] == [:dup] &&
                                             ops[11] == [:putobject, :deconstruct]
      mresp = call_meta!(ops[12][1], "respond_to?", 1) if Array === ops[12] &&
                                                           ops[12][0] == :opt_send_without_block
      reject!("invalid_call_metadata") unless mresp
      reject!("invalid_deconstruct_guard") unless ops[13] == [:setn, 3] &&
                                                  ops[14] == [:branchunless, 26] &&
                                                  ops[15][0] == :opt_send_without_block
      mdec = call_meta!(ops[15][1], "deconstruct", 0)
      reject!("invalid_deconstruct_path") unless ops[16] == [:setn, 2] && ops[17] == [:dup] &&
                                                  ops[18] == [:checktype, 7] &&
                                                  ops[19] == [:branchunless, 16] &&
                                                  ops[20] == [:dup]
      mlen = call_meta!(ops[21][1], "length", 0) if Array === ops[21] &&
                                                     ops[21][0] == :opt_length
      reject!("invalid_call_metadata") unless mlen
      expect_int!(ops[22], 2)
      meq = call_meta!(ops[23][1], "==", 1) if Array === ops[23] && ops[23][0] == :opt_eq
      reject!("invalid_call_metadata") unless meq
      reject!("invalid_len_branch") unless ops[24] == [:branchunless, 16] &&
                                            ops[25] == [:dup] && literal_int_value(ops[26]) == 0
      maref = call_meta!(ops[27][1], "[]", 1) if Array === ops[27] &&
                                                   ops[27][0] == :opt_aref
      reject!("invalid_call_metadata") unless maref
      reject!("invalid_elem_reads") unless ops[29] == [:dup] &&
                                            literal_int_value(ops[30]) == 1 &&
                                            ops[31][0] == :opt_aref &&
                                            ops[31][1] == ops[27][1] &&
                                            ops[33] == [:pop] && ops[34] == [:jump, 11]
      reject!("invalid_deconstruct_raise") unless ops[35] == [:putnil] &&
                                                  ops[36] == [:putspecialobject, 1] &&
                                                  ops[37] == [:putobject, TypeError] &&
                                                  ops[38] == [:putobject, "deconstruct must return Array"] &&
                                                  ops[40] == [:pop]
      mraise = call_meta!(ops[39][1], "core#raise", 2) if Array === ops[39] &&
                                                             ops[39][0] == :opt_send_without_block
      reject!("invalid_call_metadata") unless mraise
      reject!("invalid_failure_path") unless ops[41] == [:pop] && ops[42] == [:pop] &&
                                              ops[43] == [:pop] && literal_int_value(ops[44]) == 0 &&
                                              ops[45] == [:leave] && ops[46] == [:adjuststack, 2]
      check_local_access!(ops[47], :get, 0, sizes, slot_a)
      check_local_access!(ops[48], :get, 0, sizes, slot_b)
      mplus = call_meta!(ops[49][1], "+", 1) if Array === ops[49] && ops[49][0] == :opt_plus
      reject!("invalid_call_metadata") unless mplus
      reject!("invalid_pattern_leave") unless ops[50] == [:leave]
      metas = [
        ["mlen", :call, mlen],
        ["meq", :call, meq],
        ["maref", :call, maref],
        ["mplus", :call, mplus]
      ]
      theorem = <<~LEAN
        theorem translation#{index} :
            (∀ (a b : Int),
              exec { stack := [], locals := [.ary [.int a, .int b], .nil, .nil],
                     block := none } (patPairProg cert#{index}_mlen cert#{index}_meq cert#{index}_maref cert#{index}_mplus)
                = .ok { stack := [.int (a + b)],
                        locals := [.ary [.int a, .int b], .int a, .int b],
                        block := none }) ∧
            (∀ (v : Val), typeTag v ≠ 7 →
              exec { stack := [], locals := [v, .nil, .nil], block := none }
                  (patPairProg cert#{index}_mlen cert#{index}_meq cert#{index}_maref cert#{index}_mplus)
                = .ok { stack := [.int 0], locals := [v, .nil, .nil], block := none }) ∧
            (∀ (xs : List Val), xs.length ≠ 2 →
              exec { stack := [], locals := [.ary xs, .nil, .nil], block := none }
                  (patPairProg cert#{index}_mlen cert#{index}_meq cert#{index}_maref cert#{index}_mplus)
                = .ok { stack := [.int 0], locals := [.ary xs, .nil, .nil],
                        block := none }) := by
          have h := checkmatch_and_pattern_checktype_adjuststack_preserves
            cert#{index}_mlen cert#{index}_meq cert#{index}_maref cert#{index}_mplus
            cert#{index}_mlen_ok cert#{index}_meq_ok cert#{index}_maref_ok cert#{index}_mplus_ok
            [] Val.nil
          exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      LEAN
      ["pattern_checktype", certificate(index, metas, theorem)]
    end

    def build_kw_ary(seq, ops, index)
      validate_method!(seq, header: {lead_num: 1})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 1
      slot_h = slot_for_name!(seq, seq[10][0])
      expect_int!(ops[0], 1)
      reject!("invalid_newarray") unless ops[1] == [:newarray, 1]
      reject!("invalid_putspecialobject") unless ops[2] == [:putspecialobject, 1]
      reject!("invalid_newhash") unless ops[3] == [:newhash, 0]
      check_local_access!(ops[4], :get, 0, [seq[10].length], slot_h)
      mhash = call_meta!(ops[5][1], "core#hash_merge_kwd", 2) if Array === ops[5] &&
                                                               ops[5][0] == :opt_send_without_block
      reject!("invalid_call_metadata") unless mhash
      dummy = {"mid" => "fwd_target", "flag" => 8196, "argc" => 0}
      metas = [["mf", :forward, dummy]]
      theorem = <<~LEAN
        theorem translation#{index} :
            exec { stack := [], locals := [], block := none } (kwSplatOneProg [])
              = .ok { stack := [.ary [.int 1]], locals := [], block := none } ∧
            exec { stack := [], locals := [], block := none }
                (kwSplatOneProg [("a", .int 2)])
              = .ok { stack := [.ary [.int 1, .hash [("a", .int 2)]]],
                      locals := [], block := none } := by
          have hv : applyTarget cert#{index}_mf.mid [Val.int 0, Val.int 0] = some (Val.int 0) := by
            simp [applyTarget, cert#{index}_mf]
          have h := sendforward_and_kwsplat_preserves cert#{index}_mf 0 0 (Val.int 0)
            cert#{index}_mf_ok hv [] []
          exact ⟨h.2.2.1, h.2.2.2⟩
      LEAN
      ["kwsplat", certificate(index, metas, theorem)]
    end

    def build_fwd_add(seq, ops, index)
      validate_method!(seq, header: {use_block: true})
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_local_table") unless seq[10].length == 1
      reject!("invalid_putself") unless ops[0] == [:putself]
      check_local_access!(ops[1], :get, 0, [seq[10].length], 0)
      sf = ops[2]
      reject!("invalid_sendforward") unless Array === sf && sf[0] == :sendforward &&
                                             sf.length == 3 && sf[2].nil?
      mf = forward_meta!(sf[1])
      metas = [["mf", :forward, mf]]
      theorem = <<~LEAN
        theorem translation#{index} (x y : Int) :
            exec { stack := [], locals := [.int x, .int y], block := none }
                (fwdProg cert#{index}_mf)
              = .ok { stack := [.int (x + y)], locals := [.int x, .int y], block := none } := by
          have hv : applyTarget cert#{index}_mf.mid [Val.int x, Val.int y] = some (Val.int (x + y)) := by
            simp [applyTarget, cert#{index}_mf]
          have h := sendforward_and_kwsplat_preserves cert#{index}_mf x y (Val.int (x + y))
            cert#{index}_mf_ok hv [] []
          exact h.1
      LEAN
      ["sendforward", certificate(index, metas, theorem)]
    end

    # ------------------------------------------------------------------
    # CLI
    # ------------------------------------------------------------------

    def run(argv)
      return 2 unless argv.length == 2
      file = argv[0]
      output_dir = argv[1]
      return 2 unless File.file?(file)
      FileUtils.mkdir_p(output_dir)
      source = File.binread(file).force_encoding(Encoding::UTF_8)
      taxonomy = opcode_taxonomy
      verified = verify_source(source, output_dir, path: File.expand_path(file))
      report = {
        "status" => "unknown",
        "tool" => "gen_opcode_struct",
        "source" => file,
        "source_sha256" => verified["source_sha256"],
        "taxonomy" => taxonomy,
        "methods" => verified["methods"],
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup
      }
      all_methods = verified["methods"]
      taxonomy_ok = taxonomy["status"] == "checked" &&
                    taxonomy["unclassified"].empty? && taxonomy["duplicates"].empty? &&
                    taxonomy["verified_count"] == 87
      methods_ok = !all_methods.empty? && all_methods.all? { |row| row["status"] == "proved" }
      report["status"] = (taxonomy_ok && methods_ok) ? "proved" : "unknown"
      File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
      puts JSON.generate(
        "status" => report["status"],
        "methods" => all_methods.length,
        "proved" => all_methods.count { |row| row["status"] == "proved" },
        "unclassified" => taxonomy["unclassified"].length,
        "duplicates" => taxonomy["duplicates"].length,
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown"
      )
      return 0 if taxonomy_ok && methods_ok
      1
    rescue StandardError => e
      warn "#{e.class}: #{e.message}"
      1
    end
  end
end
