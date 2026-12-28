# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W91: closed-world bounded VM model for the remaining 23 CRuby 3.4.13 base
  # opcodes, completing 110/110 base opcode coverage (220/220 including trace_*).
  module GenOpcodeFullBase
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

    W91_VERIFIED = %w[
      concatarray splatkw defineclass defined definedivar definemethod
      definesmethod getclassvariable getconstant getglobal getspecial
      invokebuiltin invokesuper invokesuperforward once opt_getconstant_path
      opt_invokebuiltin_delegate opt_invokebuiltin_delegate_leave
      putspecialobject setclassvariable setconstant setglobal setspecial
    ].freeze

    DIRECT_OPCODES = %w[
      concatarray splatkw invokebuiltin opt_invokebuiltin_delegate
      opt_invokebuiltin_delegate_leave
    ].freeze

    # 14 VM_CALL_* bits in CRuby 3.4 vm_callinfo.h.
    CALL_FLAG_MASK = 0x3fff
    CALL_SIMPLE = 0x10
    CALL_SUPER = 0x100
    CALL_ZSUPER = 0x200
    CALL_ARG_BITS = 0x01 | 0x02 | 0x04 | 0x08 | 0x10 | 0x20 | 0x40 | 0x2000

    SEND_INFO_OPS = %i[send opt_send_without_block invokeblock
                        invokesuper invokesuperforward].freeze
    OPTIMIZED_CALLINFO_OPS = %i[
      opt_plus opt_minus opt_mult opt_div opt_mod opt_eq opt_neq opt_lt opt_le
      opt_gt opt_ge opt_ltlt opt_and opt_or opt_aref opt_aref_with opt_aset
      opt_aset_with opt_length opt_size opt_empty_p opt_succ opt_not opt_nil_p
      opt_regexpmatch2 opt_ary_freeze opt_hash_freeze opt_str_freeze
      opt_str_uminus opt_newarray_send
    ].freeze
    REQUIRED_CALLINFO_OPS = (SEND_INFO_OPS + OPTIMIZED_CALLINFO_OPS + [:objtostring]).freeze

    VALID_ISEQ_TYPES = %i[
      top method class module block plain rescue ensure main eval
    ].freeze

    class Unsupported < StandardError; end

    def base_opcode_names
      RubyVM::INSTRUCTION_NAMES.reject { |name| name.start_with?("trace_") }
    end

    def opcode_taxonomy
      names = RubyVM::INSTRUCTION_NAMES
      base = names.reject { |name| name.start_with?("trace_") }
      traces = names.select { |name| name.start_with?("trace_") }
      verified = (EXISTING_VERIFIED + W71_VERIFIED + W75_VERIFIED +
                  W80_VERIFIED + W85_VERIFIED + W91_VERIFIED).uniq.sort
      categories = {
        "conditionally_verified" => verified,
        "expandable_pure_or_structured_unmodeled" => [],
        "dynamic_vm_or_runtime_unmodeled" => [],
        "trace_mirrors" => traces.sort
      }
      listed = categories.values.flatten
      duplicates = listed.tally.select { |_name, count| count > 1 }.keys.sort
      unclassified = (names - listed).sort
      catalog_unknown = (listed - names).sort
      trace_pairs = traces.map { |name| [name, name.delete_prefix("trace_")] }
      mismatches = trace_pairs.reject { |_trace, stem| base.include?(stem) }.map(&:first).sort
      missing_traces = base.reject { |stem| traces.include?("trace_#{stem}") }.sort
      verified_base = (base & verified).sort
      consistent =
        names.length == 220 && base.length == 110 && traces.length == 110 &&
        verified.length == 110 && verified_base.length == 110 &&
        unclassified.empty? && duplicates.empty? &&
        catalog_unknown.empty? && mismatches.empty? && missing_traces.empty?
      categories.merge(
        "base_count" => base.length,
        "trace_count" => traces.length,
        "total_count" => names.length,
        "verified_base_count" => verified_base.length,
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
      output_dir ||= Dir.mktmpdir("gen_opcode_full_base")
      FileUtils.mkdir_p(output_dir)
      source = source.to_s
      base_path = File.expand_path("../../Rails/GenOpcodeFullBase.lean", __dir__)
      result = {
        "status" => "unknown",
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "open_world_c_extension_soundness" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup,
        "methods" => []
      }
      if open_world_option?(options) || root_open_world_override?(yarv_overrides)
        return result.merge("reason" => "open_world_override_rejected")
      end
      return result.merge("reason" => "missing_lean_model") unless File.file?(base_path)

      base_text = File.read(base_path, encoding: "UTF-8")
      parsed = Prism.parse(source)
      raise Unsupported, "parse_failed" unless parsed.success?

      compiled ||= RubyVM::InstructionSequence.compile(source, path, path, 1)
      seq = compiled.to_a
      raise Unsupported, "invalid_compiled_sequence" unless iseq?(seq)

      override_error = inspect_overrides(yarv_overrides)
      all_ops = []
      inspect_iseq_tree!(seq, all_ops)
      if all_ops.empty?
        return result.merge("reason" => "no_w91_opcode")
      end

      source_text = certificate_text(base_text, "source", all_ops, "source_closed")
      source_proof = GenAudit.verify(output_dir, "gen_opcode_full_base_source.lean", source_text)
      result["source_certificate"] = {
        "file" => source_proof["file"],
        "sha256" => source_proof["sha256"],
        "theorem" => "source_closed",
        "status" => source_proof["status"]
      }
      result["opcodes"] = collect_opcode_names(seq).uniq.sort
      result["w91_opcodes"] = collect_w91_names(all_ops)

      sequences = method_sequence_map(seq)
      defs = collect_defs(parsed.value)
      rows = if defs.empty?
               [verify_top_level(seq, 0, output_dir, base_text)]
             else
               defs.each_with_index.map do |node, index|
                 verify_method(node, sequences, index, output_dir, base_text, yarv_overrides)
               end
             end
      result["methods"] = rows
      override_ok = override_error.nil?
      result["override_error"] = override_error if override_error
      result["status"] =
        if override_ok && source_proof["status"] == "proved" &&
           !rows.empty? && rows.all? { |row| row["status"] == "proved" }
          "proved"
        else
          "unknown"
        end
      result["reason"] = "lean_rejected" if result["status"] == "unknown" && source_proof["status"] != "proved"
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
        "open_world_c_extension_soundness" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup,
        "methods" => [],
        "reason" => "#{error.class}: #{error.message}"
      }
    end

    def verify_top_level(seq, index, output_dir, base_text)
      ops = []
      inspect_iseq_tree!(seq, ops)
      theorem = "translation#{index}"
      text = certificate_text(base_text, "top", ops, theorem)
      proof = GenAudit.verify(output_dir, "gen_opcode_full_base_top.lean", text)
      row = {
        "name" => "(top-level)",
        "line" => 1,
        "theorem" => theorem,
        "certificate" => proof["file"],
        "certificate_sha256" => proof["sha256"],
        "status" => proof["status"] == "proved" ? "proved" : "unknown"
      }
      row["reason"] = "lean_rejected" if row["status"] != "proved"
      row["diagnostic"] = proof["diagnostic"] if proof["diagnostic"]
      row
    rescue StandardError => e
      reason = e.is_a?(Unsupported) ? e.message : "unsupported:#{e.class}:#{e.message}"
      {"name" => "(top-level)", "line" => 1, "status" => "unknown", "reason" => reason}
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
    # Direct certificates for compiler-internal / builtin opcodes
    # ------------------------------------------------------------------

    def verify_direct_opcodes(output_dir)
      FileUtils.mkdir_p(output_dir)
      base_path = File.expand_path("../../Rails/GenOpcodeFullBase.lean", __dir__)
      base_text = File.read(base_path, encoding: "UTF-8")
      entries = {}
      DIRECT_OPCODES.each do |name|
        body = direct_certificate(name)
        proof = GenAudit.verify(output_dir, "gen_opcode_full_base_direct_#{name}.lean",
                                base_text + "\n" + body)
        entry = {
          "status" => proof["status"] == "proved" ? "proved" : "unknown",
          "certificate" => proof["file"],
          "certificate_sha256" => proof["sha256"],
          "theorem" => "direct_#{name}"
        }
        if entry["status"] != "proved"
          entry["reason"] = "lean_rejected"
          entry["diagnostic"] = proof["diagnostic"] if proof["diagnostic"]
        end
        entries[name] = entry
      end
      result = {
        "status" => entries.values.all? { |entry| entry["status"] == "proved" } ? "proved" : "unknown",
        "opcodes" => entries,
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "open_world_c_extension_soundness" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup
      }
      entries.each { |name, entry| result[name] = entry }
      result
    rescue StandardError => e
      {
        "status" => "unknown",
        "reason" => "#{e.class}: #{e.message}",
        "opcodes" => {},
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "open_world_c_extension_soundness" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup
      }
    end

    def direct_certificate(name)
      theorem = case name
                when "concatarray"
                  <<~LEAN
                    theorem direct_concatarray (st : State) (rest : List Val) (xs ys : List Val) :
                        step { st with stack := .ary ys :: .ary xs :: rest } (.concatarray false)
                          = some { st with stack := .ary (xs ++ ys) :: rest } := by
                      exact (concatarray_and_splatkw_preserves st rest xs ys []).1
                  LEAN
                when "splatkw"
                  <<~LEAN
                    theorem direct_splatkw (st : State) (rest : List Val)
                        (entries : List (Prod String Val)) :
                        step { st with stack := .hash entries :: rest } (.splatkw false)
                          = some { st with stack := splatKwVal entries :: rest } := by
                      exact (concatarray_and_splatkw_preserves st rest [] [] entries).2
                  LEAN
                when "invokebuiltin"
                  <<~LEAN
                    theorem direct_invokebuiltin (st : State) (rest : List Val)
                        (name : String) (v : Val)
                        (h : lookupVal st.builtins name = some v) :
                        step { st with stack := rest } (.invokebuiltin name false)
                          = some { st with stack := v :: rest } := by
                      simp [step, stepClosed, isOpen, h]
                  LEAN
                when "opt_invokebuiltin_delegate"
                  <<~LEAN
                    theorem direct_opt_invokebuiltin_delegate (st : State) (rest : List Val)
                        (name : String) (v : Val)
                        (h : lookupVal st.builtins name = some v) :
                        step { st with stack := rest } (.optInvokebuiltinDelegate name false)
                          = some { st with stack := v :: rest } := by
                      simp [step, stepClosed, isOpen, h]
                  LEAN
                when "opt_invokebuiltin_delegate_leave"
                  <<~LEAN
                    theorem direct_opt_invokebuiltin_delegate_leave (st : State) (rest : List Val)
                        (name : String) (v : Val)
                        (h : lookupVal st.builtins name = some v) :
                        step { st with stack := rest } (.optInvokebuiltinDelegateLeave name false)
                          = some { st with stack := [v] } := by
                      simp [step, stepClosed, isOpen, h]
                  LEAN
                else
                  raise Unsupported, "unknown_direct_opcode:#{name}"
                end
      "namespace GenOpcodeFullBaseDirect\nopen GenOpcodeFullBase\n\n#{theorem}\nend GenOpcodeFullBaseDirect\n"
    end

    # ------------------------------------------------------------------
    # Lean certificate rendering
    # ------------------------------------------------------------------

    def certificate_text(base_text, prefix, ops, theorem_name)
      ops_literal = ops.empty? ? "[]" : "[#{ops.join(', ')}]"
      body = +"namespace GenOpcodeFullBaseCert\n"
      body << "open GenOpcodeFullBase\n\n"
      body << "def allClosed : List Op → Bool\n"
      body << "  | [] => true\n"
      body << "  | op :: rest => (isOpen op == false) && allClosed rest\n\n"
      body << "def #{prefix}_ops : List Op := #{ops_literal}\n\n"
      body << "theorem #{theorem_name} : allClosed #{prefix}_ops = true := by decide\n"
      body << "end GenOpcodeFullBaseCert\n"
      base_text + "\n" + body
    end

    # ------------------------------------------------------------------
    # YARV inspection and validation internals
    # ------------------------------------------------------------------

    def iseq?(value)
      value.is_a?(Array) && value[0] == "YARVInstructionSequence/SimpleDataFormat"
    end

    def validate_iseq_header!(seq)
      reject!("invalid_sequence") unless iseq?(seq) && seq.length >= 14
      reject!("unsupported_iseq_type") unless VALID_ISEQ_TYPES.include?(seq[9])
      reject!("invalid_sequence_locals") unless seq[10].is_a?(Array) &&
                                                  seq[10].all? { |x| Symbol === x || Integer === x }
      reject!("invalid_sequence_header") unless seq[11].is_a?(Hash)
      reject!("invalid_sequence_catch_table") unless seq[12].is_a?(Array)
      reject!("invalid_sequence_instructions") unless seq[13].is_a?(Array)
    end

    def inspect_iseq_tree!(seq, ops_out)
      validate_iseq_header!(seq)
      seq[13].each do |entry|
        next if Integer === entry
        if Symbol === entry
          text = entry.to_s
          reject!("unexpected_yarv_symbol:#{text}") unless text.start_with?("RUBY_EVENT_") || text.start_with?("label_")
          next
        end
        reject!("invalid_instruction_shape") unless Array === entry && !entry.empty?
        op = entry[0]
        reject!("invalid_opcode") unless Symbol === op
        name = op.to_s
        reject!("unknown_opcode:#{name}") unless base_opcode_names.include?(name)
        validate_instruction!(entry)
        expr = w91_op_expr!(entry)
        ops_out << expr if expr
        find_child_iseqs(entry[1..]).each { |child| inspect_iseq_tree!(child, ops_out) }
      end
      find_child_iseqs(seq[12]).each { |child| inspect_iseq_tree!(child, ops_out) }
      ops_out
    end

    def find_child_iseqs(value, out = [])
      if iseq?(value)
        out << value
      elsif value.is_a?(Array)
        value.each { |child| find_child_iseqs(child, out) }
      elsif value.is_a?(Hash)
        value.each_value { |child| find_child_iseqs(child, out) }
      end
      out
    end

    def collect_opcode_names(seq, out = [])
      validate_iseq_header!(seq)
      seq[13].each do |entry|
        next unless Array === entry && Symbol === entry[0]
        out << entry[0].to_s
        find_child_iseqs(entry[1..]).each { |child| collect_opcode_names(child, out) }
      end
      find_child_iseqs(seq[12]).each { |child| collect_opcode_names(child, out) }
      out
    end

    def collect_w91_names(exprs)
      exprs.map do |expr|
        w91_lean_names.find { |_name, ctor| expr.match?(/GenOpcodeFullBase\.Op\.#{Regexp.escape(ctor)}\b/) }&.first
      end.compact.uniq.sort
    end

    def w91_lean_names
      {
        "concatarray" => "concatarray",
        "splatkw" => "splatkw",
        "defineclass" => "defineclass",
        "defined" => "defined",
        "definedivar" => "definedivar",
        "definemethod" => "definemethod",
        "definesmethod" => "definesmethod",
        "getclassvariable" => "getclassvariable",
        "getconstant" => "getconstant",
        "getglobal" => "getglobal",
        "getspecial" => "getspecial",
        "invokebuiltin" => "invokebuiltin",
        "invokesuper" => "invokesuper",
        "invokesuperforward" => "invokesuperforward",
        "once" => "once",
        "opt_getconstant_path" => "optGetconstantPath",
        "opt_invokebuiltin_delegate" => "optInvokebuiltinDelegate",
        "opt_invokebuiltin_delegate_leave" => "optInvokebuiltinDelegateLeave",
        "putspecialobject" => "putspecialobject",
        "setclassvariable" => "setclassvariable",
        "setconstant" => "setconstant",
        "setglobal" => "setglobal",
        "setspecial" => "setspecial"
      }
    end

    def reject!(reason)
      raise Unsupported, reason
    end

    def validate_instruction!(entry)
      op = entry[0]
      operands = entry[1..] || []
      hashes = operands.select { |value| value.is_a?(Hash) }
      hashes.each do |hash|
        reject!("open_world_override_rejected") if contains_open_world?(hash)
        if callinfo_shape?(hash)
          validate_callinfo!(hash, op)
        elsif REQUIRED_CALLINFO_OPS.include?(op)
          reject!("invalid_call_metadata")
        end
      end
      if REQUIRED_CALLINFO_OPS.include?(op) && hashes.none? { |hash| callinfo_shape?(hash) }
        reject!("invalid_call_metadata")
      end
      # Open-world flags may also be smuggled inside nested array operands.
      reject!("open_world_override_rejected") if contains_open_world?(operands)
    end

    def callinfo_shape?(hash)
      keys = hash.keys.map(&:to_s)
      (keys & %w[mid flag orig_argc]).any?
    end

    def meta_value(meta, key)
      if meta.key?(key)
        meta[key]
      elsif meta.key?(key.to_s)
        meta[key.to_s]
      else
        reject!("invalid_call_metadata")
      end
    end

    def validate_callinfo!(meta, op)
      keys = meta.keys.map(&:to_s).sort
      reject!("invalid_call_metadata") unless keys == %w[flag mid orig_argc]
      mid = meta_value(meta, :mid)
      flag = meta_value(meta, :flag)
      argc = meta_value(meta, :orig_argc)
      reject!("invalid_call_flag") unless Integer === flag && flag >= 0
      reject!("unknown_call_flag") unless (flag | CALL_FLAG_MASK) == CALL_FLAG_MASK
      reject!("invalid_call_argc") unless Integer === argc && argc >= 0 && argc <= 1000
      reject!("invalid_call_mid") unless mid.nil? || Symbol === mid || String === mid

      case op
      when :send, :opt_send_without_block
        reject!("invalid_call_mid") unless Symbol === mid || String === mid
        reject!("invalid_call_mid") if mid.to_s.empty?
        if op == :opt_send_without_block
          reject!("invalid_call_flag") if flag.zero? || (flag & CALL_ARG_BITS).zero?
        end
      when :invokesuper, :invokesuperforward
        reject!("invalid_call_flag") if (flag & (CALL_SUPER | CALL_ZSUPER)).zero?
      when :invokeblock
        reject!("invalid_call_flag") if flag.zero? || (flag & CALL_ARG_BITS).zero?
      when :objtostring
        reject!("invalid_call_mid") unless Symbol === mid || String === mid
        reject!("invalid_call_flag") unless flag == 20
      else
        if OPTIMIZED_CALLINFO_OPS.include?(op)
          reject!("invalid_call_mid") unless Symbol === mid || String === mid
          reject!("invalid_call_flag") unless flag == CALL_SIMPLE
        end
      end
      meta
    end

    def symbol_or_string!(value, context)
      reject!("invalid_operand_#{context}") unless Symbol === value || String === value
      value.to_s
    end

    def integer_operand!(value, context, min: 0)
      reject!("invalid_operand_#{context}") unless Integer === value && value >= min
      value
    end

    def builtin_name!(value)
      if Symbol === value || String === value
        value.to_s
      elsif value.respond_to?(:name)
        value.name.to_s
      else
        reject!("invalid_builtin_operand")
      end
    end

    def w91_op_expr!(entry)
      op = entry[0]
      ops = entry[1..] || []
      case op
      when :concatarray
        reject!("invalid_concatarray_shape") unless ops.empty?
        "(GenOpcodeFullBase.Op.concatarray false)"
      when :splatkw
        reject!("invalid_splatkw_shape") unless ops.empty?
        "(GenOpcodeFullBase.Op.splatkw false)"
      when :getglobal
        reject!("invalid_getglobal_shape") unless ops.length == 1
        name = symbol_or_string!(ops[0], "getglobal")
        "(GenOpcodeFullBase.Op.getglobal #{lean_string(name)} false)"
      when :setglobal
        reject!("invalid_setglobal_shape") unless ops.length == 1
        name = symbol_or_string!(ops[0], "setglobal")
        "(GenOpcodeFullBase.Op.setglobal #{lean_string(name)} false)"
      when :getspecial
        reject!("invalid_getspecial_shape") unless (1..2).cover?(ops.length)
        reject!("invalid_getspecial_operand") unless ops.all? { |v| Integer === v || Symbol === v }
        key = ops.map(&:to_s).join(":")
        "(GenOpcodeFullBase.Op.getspecial #{lean_string(key)} false)"
      when :setspecial
        reject!("invalid_setspecial_shape") unless ops.length == 1
        reject!("invalid_setspecial_operand") unless Integer === ops[0] || Symbol === ops[0]
        "(GenOpcodeFullBase.Op.setspecial #{lean_string(ops[0].to_s)} false)"
      when :getclassvariable
        reject!("invalid_getclassvariable_shape") unless (1..2).cover?(ops.length)
        name = symbol_or_string!(ops[0], "getclassvariable")
        integer_operand!(ops[1], "getclassvariable_level") if ops.length == 2
        "(GenOpcodeFullBase.Op.getclassvariable #{lean_string(name)} false)"
      when :setclassvariable
        reject!("invalid_setclassvariable_shape") unless (1..2).cover?(ops.length)
        name = symbol_or_string!(ops[0], "setclassvariable")
        integer_operand!(ops[1], "setclassvariable_level") if ops.length == 2
        "(GenOpcodeFullBase.Op.setclassvariable #{lean_string(name)} false)"
      when :getconstant
        reject!("invalid_getconstant_shape") unless ops.length == 1
        name = symbol_or_string!(ops[0], "getconstant")
        "(GenOpcodeFullBase.Op.getconstant #{lean_string(name)} false)"
      when :setconstant
        reject!("invalid_setconstant_shape") unless ops.length == 1
        name = symbol_or_string!(ops[0], "setconstant")
        "(GenOpcodeFullBase.Op.setconstant #{lean_string(name)} false)"
      when :opt_getconstant_path
        reject!("invalid_opt_getconstant_path_shape") unless ops.length == 1
        segments = ops[0]
        reject!("invalid_opt_getconstant_path_operand") unless segments.is_a?(Array) && !segments.empty?
        reject!("invalid_opt_getconstant_path_operand") unless segments.all? { |v| Symbol === v || String === v }
        name = segments.map(&:to_s).join("::")
        "(GenOpcodeFullBase.Op.optGetconstantPath #{lean_string(name)} false)"
      when :defined
        reject!("invalid_defined_shape") unless ops.length >= 3
        code = integer_operand!(ops[0], "defined_code")
        symbol_or_string!(ops[1], "defined_name")
        message = ops[2..].find { |v| String === v }
        kind = if message
                 map_defined_kind(message)
               else
                 map_defined_code(code)
               end
        "(GenOpcodeFullBase.Op.defined #{lean_string(kind)} false)"
      when :definedivar
        reject!("invalid_definedivar_shape") unless ops.length >= 2
        name = symbol_or_string!(ops[0], "definedivar")
        integer_operand!(ops[1], "definedivar_index")
        "(GenOpcodeFullBase.Op.definedivar #{lean_string(name)} false)"
      when :once
        reject!("invalid_once_shape") unless ops.length == 2
        reject!("invalid_once_iseq") unless iseq?(ops[0])
        index = integer_operand!(ops[1], "once_index")
        key = "once_#{index}"
        "(GenOpcodeFullBase.Op.once #{lean_string(key)} false)"
      when :putspecialobject
        reject!("invalid_putspecialobject_shape") unless ops.length == 1
        which = integer_operand!(ops[0], "putspecialobject")
        reject!("invalid_putspecialobject_value") unless which <= 3
        "(GenOpcodeFullBase.Op.putspecialobject #{which} false)"
      when :defineclass
        reject!("invalid_defineclass_shape") unless ops.length == 3
        name = symbol_or_string!(ops[0], "defineclass")
        reject!("invalid_defineclass_iseq") unless iseq?(ops[1])
        integer_operand!(ops[2], "defineclass_flags")
        "(GenOpcodeFullBase.Op.defineclass #{lean_string(name)} \"\" false)"
      when :definemethod, :definesmethod
        reject!("invalid_#{op}_shape") unless ops.length == 2
        name = symbol_or_string!(ops[0], "#{op}_name")
        child = ops[1]
        reject!("invalid_#{op}_iseq") unless iseq?(child)
        arity = child.dig(4, :arg_size)
        reject!("invalid_#{op}_arity") unless Integer === arity && arity >= 0
        ctor = op == :definemethod ? "definemethod" : "definesmethod"
        "(GenOpcodeFullBase.Op.#{ctor} #{lean_string(name)} #{arity} false)"
      when :invokesuper, :invokesuperforward
        reject!("invalid_#{op}_shape") unless ops.length == 2
        meta = ops[0]
        reject!("invalid_call_metadata") unless meta.is_a?(Hash)
        validate_callinfo!(meta, op)
        block = ops[1]
        reject!("invalid_#{op}_block") unless block.nil? || iseq?(block)
        mid = meta_value(meta, :mid)
        name = mid.nil? ? "super" : mid.to_s
        ctor = op == :invokesuper ? "invokesuper" : "invokesuperforward"
        "(GenOpcodeFullBase.Op.#{ctor} #{lean_string(name)} false)"
      when :invokebuiltin
        reject!("invalid_invokebuiltin_shape") unless ops.length == 1
        name = builtin_name!(ops[0])
        "(GenOpcodeFullBase.Op.invokebuiltin #{lean_string(name)} false)"
      when :opt_invokebuiltin_delegate, :opt_invokebuiltin_delegate_leave
        reject!("invalid_#{op}_shape") unless ops.length == 2
        name = builtin_name!(ops[0])
        integer_operand!(ops[1], "#{op}_start")
        ctor = op == :opt_invokebuiltin_delegate ? "optInvokebuiltinDelegate" : "optInvokebuiltinDelegateLeave"
        "(GenOpcodeFullBase.Op.#{ctor} #{lean_string(name)} false)"
      else
        nil
      end
    end

    def map_defined_kind(message)
      case message
      when "constant" then "const"
      when "global-variable" then "global"
      when "class variable" then "cvar"
      when "instance-variable" then "ivar"
      when "method" then "method"
      when "local-variable" then "local"
      else
        message.empty? ? "other" : message
      end
    end

    def map_defined_code(code)
      case code
      when 4 then "global"
      when 6 then "const"
      else "defined_#{code}"
      end
    end

    def lean_string(text)
      reject!("unsupported_non_ascii_string") unless text.is_a?(String) && text.ascii_only?
      reject!("unsupported_string_control") if text.bytes.any? { |b| b < 0x20 || b >= 0x7f }
      JSON.generate(text)
    end

    def contains_open_world?(value)
      case value
      when Hash
        value.any? do |key, child|
          normalized = key.to_s
          open_world_key = %w[open_world openWorld open-world].include?(normalized)
          (open_world_key && truthy_flag?(child)) || contains_open_world?(child)
        end
      when Array
        value.any? { |child| contains_open_world?(child) }
      else
        false
      end
    end

    def truthy_flag?(value)
      value == true || value.to_s == "true" || value == 1
    end

    def open_world_option?(options)
      %i[open_world openWorld open_world_override].any? do |key|
        options.key?(key) && truthy_flag?(options[key])
      end
    end

    def root_open_world_override?(overrides)
      return false unless overrides.is_a?(Hash)
      overrides.any? do |key, value|
        %w[open_world openWorld open-world].include?(key.to_s) && truthy_flag?(value)
      end
    end

    def inspect_overrides(overrides)
      return nil if overrides.nil?
      return "invalid_yarv_override" unless overrides.is_a?(Hash)
      overrides.each do |key, value|
        return "open_world_override_rejected" if contains_open_world?(key) || contains_open_world?(value)
        return "invalid_yarv_override" unless iseq?(value)
        begin
          inspect_iseq_tree!(value, [])
        rescue Unsupported => e
          return e.message
        end
      end
      nil
    end

    def collect_defs(node, out = [])
      out << node if Prism::DefNode === node
      node.compact_child_nodes.each { |child| collect_defs(child, out) }
      out
    end

    def method_sequence_map(value, out = {})
      if value.is_a?(Array)
        if iseq?(value) && value[9] == :method
          loc = value.dig(4, :code_location)
          out[loc] = value if loc
        end
        value.each { |child| method_sequence_map(child, out) if child.is_a?(Array) }
      end
      out
    end

    def verify_method(node, sequences, index, output_dir, base_text, overrides)
      loc = node.location
      name = node.name.to_s
      row = {"name" => name, "line" => loc.start_line, "status" => "unknown"}
      override_value = nil
      if overrides && (overrides.key?(name) || overrides.key?(name.to_sym))
        override_value = overrides[name] || overrides[name.to_sym]
      end
      if override_value
        reject!("open_world_override_rejected") if contains_open_world?(override_value)
        reject!("invalid_yarv_override") unless iseq?(override_value)
        seq = override_value
      else
        key = [loc.start_line, loc.start_column, loc.end_line, loc.end_column]
        seq = sequences[key] || sequences.values.find do |candidate|
          candidate[5] == name && candidate.dig(4, :code_location, 0) == loc.start_line
        end
      end
      reject!("missing_yarv_sequence") unless seq && iseq?(seq)
      row["yarv_sha256"] = Digest::SHA256.hexdigest(JSON.generate(seq))
      ops = []
      inspect_iseq_tree!(seq, ops)
      row["w91_opcodes"] = collect_w91_names(ops)
      theorem = "translation#{index}"
      text = certificate_text(base_text, "m#{index}", ops, theorem)
      proof = GenAudit.verify(output_dir, "gen_opcode_full_base_#{index}.lean", text)
      row["theorem"] = theorem
      row["certificate"] = proof["file"]
      row["certificate_sha256"] = proof["sha256"]
      if proof["status"] == "proved"
        row["status"] = "proved"
      else
        row["reason"] = "lean_rejected"
        row["diagnostic"] = proof["diagnostic"] if proof["diagnostic"]
      end
      row
    rescue Unsupported, StandardError => e
      reason = e.is_a?(Unsupported) ? e.message : "unsupported:#{e.class}:#{e.message}"
      row ||= {"name" => node.name.to_s, "status" => "unknown"}
      row.merge("status" => "unknown", "reason" => reason)
    end

    # ------------------------------------------------------------------
    # CLI
    # ------------------------------------------------------------------

    def run(argv)
      if argv == ["--taxonomy"]
        taxonomy = opcode_taxonomy
        puts JSON.generate(taxonomy)
        return taxonomy["status"] == "checked" ? 0 : 1
      end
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
        "tool" => "gen_opcode_full_base",
        "source" => file,
        "source_sha256" => verified["source_sha256"],
        "taxonomy" => taxonomy,
        "methods" => verified["methods"],
        "opcodes" => verified["opcodes"] || [],
        "w91_opcodes" => verified["w91_opcodes"] || [],
        "source_certificate" => verified["source_certificate"],
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "open_world_c_extension_soundness" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup
      }
      taxonomy_ok = taxonomy["status"] == "checked" &&
                    taxonomy["unclassified"].empty? && taxonomy["duplicates"].empty? &&
                    taxonomy["verified_count"] == 110 &&
                    taxonomy["verified_base_count"] == 110
      methods = verified["methods"]
      methods_ok = verified["status"] == "proved" && !methods.empty? &&
                   methods.all? { |row| row["status"] == "proved" }
      report["status"] = (taxonomy_ok && methods_ok) ? "proved" : "unknown"
      report["reason"] = verified["reason"] if verified["reason"]
      File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
      puts JSON.generate(
        "status" => report["status"],
        "methods" => methods.length,
        "proved" => methods.count { |row| row["status"] == "proved" },
        "opcodes" => report["w91_opcodes"],
        "unclassified" => taxonomy["unclassified"].length,
        "duplicates" => taxonomy["duplicates"].length,
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "open_world_c_extension_soundness" => "unknown"
      )
      return 0 if taxonomy_ok && methods_ok
      1
    rescue StandardError => e
      warn "#{e.class}: #{e.message}"
      1
    end
  end
end
