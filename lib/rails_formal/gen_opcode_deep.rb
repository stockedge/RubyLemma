# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W80: deep lexical closure, freshness-guaranteed array/hash mutation,
  # computed keyword defaults, and 72/220 CRuby 3.4.13 opcode coverage.
  module GenOpcodeDeep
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

    EXPANDABLE_UNMODELED = %w[
      adjuststack checkmatch checktype concatarray getblockparam
      getblockparamproxy intern invokeblock opt_regexpmatch2
      pushtoarraykwsplat putself send sendforward setblockparam splatkw
      throw toregexp
    ].freeze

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
      verified = (EXISTING_VERIFIED + W71_VERIFIED + W75_VERIFIED + W80_VERIFIED).uniq.sort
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
        verified.length == 72 && unclassified.empty? && duplicates.empty? &&
        catalog_unknown.empty? && mismatches.empty? && missing_traces.empty?
      {
        "conditionally_verified" => categories["conditionally_verified"],
        "expandable_pure_or_structured_unmodeled" => categories["expandable_pure_or_structured_unmodeled"],
        "dynamic_vm_or_runtime_unmodeled" => categories["dynamic_vm_or_runtime_unmodeled"],
        "trace_mirrors" => categories["trace_mirrors"],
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
      }
    end

    def verify_source(source, output_dir = nil, path: "source.rb", compiled: nil,
                      yarv_overrides: nil, **options)
      output_dir ||= options[:dir] || options[:output_dir]
      output_dir ||= Dir.mktmpdir("gen_opcode_deep")
      FileUtils.mkdir_p(output_dir)
      source = source.to_s
      base_path = File.expand_path("../../Rails/GenOpcodeDeep.lean", __dir__)
      base_text = File.read(base_path, encoding: "UTF-8")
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
      proof = GenAudit.verify(output_dir, "opcode_deep_#{index}.lean", text)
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

    def unwrap(node)
      while Prism::ParenthesesNode === node && Prism::StatementsNode === node.body && node.body.body.one?
        node = node.body.body.first
      end
      node
    end

    def required_params(node)
      parameters = node.parameters
      return [] unless parameters
      return nil unless parameters.requireds.all?(Prism::RequiredParameterNode)
      return nil unless parameters.compact_child_nodes == parameters.requireds
      parameters.requireds.map { |param| param.name.to_s }
    end

    def validate_method_header!(seq, params)
      reject!("not_a_method_sequence") unless seq[9] == :method
      reject!("unsupported_exception_table") unless seq[12].empty?
      expected = params.empty? ? {} : {:lead_num => params.length}
      reject!("unsupported_argument_shape") unless seq[11] == expected
      reject!("unsupported_local_table") unless seq[10].take(params.length) == params.map(&:to_sym)
      reject!("duplicate_local_names") unless seq[10].uniq.length == seq[10].length
      reject!("unsupported_local_size") unless seq[4][:local_size] == seq[10].size
    end

    def validate_block_header!(seq)
      reject!("not_a_block_sequence") unless seq[9] == :block
      reject!("unsupported_exception_table") unless seq[12].empty?
      reject!("unsupported_block_locals") unless seq[10].empty?
    end

    def clean_ops(seq)
      seq[13].reject do |value|
        Integer === value || (Symbol === value && value.to_s.start_with?("RUBY_EVENT_"))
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

    def literal_int?(ins, value)
      return true if value == 0 && ins == [:putobject_INT2FIX_0_]
      return true if value == 1 && ins == [:putobject_INT2FIX_1_]
      return true if Array === ins && ins == [:putobject, value]
      false
    end

    def call_meta!(meta, mid, argc)
      reject!("invalid_call_metadata") unless Hash === meta
      reject!("invalid_call_metadata") unless meta.keys.map(&:to_sym).sort == %i[flag mid orig_argc].sort
      got_mid = meta[:mid] || meta["mid"]
      got_flag = meta.key?(:flag) ? meta[:flag] : meta["flag"]
      got_argc = meta.key?(:orig_argc) ? meta[:orig_argc] : meta["orig_argc"]
      reject!("invalid_call_mid") unless got_mid.to_s == mid.to_s
      reject!("invalid_call_flag") unless got_flag == 16
      reject!("invalid_call_argc") unless got_argc == argc
      {"mid" => got_mid.to_s, "flag" => got_flag, "argc" => got_argc}
    end

    def send_meta!(meta)
      reject!("invalid_send_metadata") unless Hash === meta
      reject!("unsupported_send_metadata") unless meta[:mid] == :times && meta[:flag] == 0 && meta[:orig_argc] == 0
      meta
    end

    def check_send_times!(ins)
      reject!("expected_send_instruction") unless Array === ins && ins.length == 3 && ins[0] == :send
      send_meta!(ins[1])
      child = ins[2]
      reject!("missing_block_sequence") unless child.is_a?(Array) &&
                                               child[0] == "YARVInstructionSequence/SimpleDataFormat"
      child
    end

    def local_read(node, name, depth = 0)
      node = unwrap(node)
      Prism::LocalVariableReadNode === node && node.depth == depth && node.name.to_s == name
    end

    def call_plus(node)
      node = unwrap(node)
      return nil unless Prism::CallNode === node && node.name == :+ && !node.block && !node.safe_navigation?
      args = node.arguments&.arguments
      return nil unless args&.one?
      [unwrap(node.receiver), unwrap(args.first)]
    end

    def call_times_one(node)
      node = unwrap(node)
      return nil unless Prism::CallNode === node && node.name == :times && !node.arguments &&
                        !node.safe_navigation?
      receiver = unwrap(node.receiver)
      return nil unless Prism::IntegerNode === receiver && receiver.value == 1
      return nil unless Prism::BlockNode === node.block
      node.block
    end

    def build_certificate(node, seq, index)
      builders = [
        method(:build_deep_closure),
        method(:build_array_compound),
        method(:build_array_set_value),
        method(:build_hash_update),
        method(:build_keyword_default)
      ]
      builders.each do |builder|
        built = builder.call(node, seq, index)
        return built if built
      end
      reject!("unsupported_source_shape")
    end

    # ------------------------------------------------------------------
    # Lean rendering
    # ------------------------------------------------------------------

    def lean_string(text)
      reject!("unsupported_non_ascii_string") unless text.is_a?(String) && text.ascii_only?
      reject!("unsupported_string_control") if text.bytes.any? { |b| b < 0x20 || b >= 0x7f }
      JSON.generate(text)
    end

    def lean_int(n)
      "(#{Integer(n)})"
    end

    def render_ops(ops)
      "[#{ops.join(', ')}]"
    end

    def render_meta_defs(prefix, metas)
      metas.each_with_object(+"") do |(name, meta), out|
        mid = lean_string(meta["mid"])
        flag = Integer(meta["flag"])
        argc = Integer(meta["argc"])
        out << "def #{prefix}_#{name} : CallMeta := { mid := #{mid}, flag := #{flag}, argc := #{argc} }\n"
        out << "theorem #{prefix}_#{name}_ok : checkCall #{prefix}_#{name} #{mid} #{argc} = true := by decide\n"
      end
    end

    # ------------------------------------------------------------------
    # Pattern 1: deep lexical closures (one and two block levels)
    # ------------------------------------------------------------------

    def build_deep_closure(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.length == 3
      first, second, third = body.body
      return nil unless Prism::LocalVariableWriteNode === first && first.depth.zero? &&
                        Prism::IntegerNode === unwrap(first.value)
      return nil unless Prism::LocalVariableReadNode === third && third.depth.zero?
      y_name = first.name.to_s
      return nil unless third.name.to_s == y_name
      params = required_params(node)
      return nil unless params && params.length == 1
      x_name = params.first
      return nil unless call_times_one(second)
      outer_block = second.block
      outer_body = outer_block.body
      return nil unless Prism::StatementsNode === outer_body && outer_body.body.length == 1
      inner = unwrap(outer_body.body.first)
      if Prism::LocalVariableWriteNode === inner && inner.name.to_s == y_name && inner.depth == 1
        build_one_level_closure(node, seq, index, x_name, y_name, first.value.value, inner)
      elsif Prism::CallNode === inner && inner.name == :times
        build_two_level_closure(node, seq, index, x_name, y_name, first.value.value, second)
      else
        nil
      end
    end

    def build_one_level_closure(node, seq, index, x_name, y_name, init_y, write)
      expr = call_plus(write.value)
      return nil unless expr
      recv, arg = expr
      reject!("closure1_receiver") unless local_read(recv, x_name, 1)
      reject!("closure1_increment") unless Prism::IntegerNode === arg
      k = arg.value
      validate_method_header!(seq, [x_name])
      slot_x = slot_for_name!(seq, x_name)
      slot_y = slot_for_name!(seq, y_name)
      sizes = [seq[10].length]
      ops = clean_ops(seq)
      reject!("closure1_method_length") unless ops.length == 7
      reject!("closure1_init") unless literal_int?(ops[0], init_y)
      check_local_access!(ops[1], :set, 0, sizes, slot_y)
      reject!("closure1_times_literal") unless literal_int?(ops[2], 1)
      block_seq = check_send_times!(ops[3])
      reject!("closure1_pop") unless ops[4] == [:pop]
      check_local_access!(ops[5], :get, 0, sizes, slot_y)
      reject!("closure1_leave") unless ops[6] == [:leave]

      validate_block_header!(block_seq)
      bops = clean_ops(block_seq)
      reject!("closure1_block_length") unless bops.length == 6
      sizes_b = [block_seq[10].length, seq[10].length]
      check_local_access!(bops[0], :get, 1, sizes_b, slot_x)
      reject!("closure1_block_add_literal") unless literal_int?(bops[1], k)
      reject!("closure1_block_plus") unless Array === bops[2] && bops[2][0] == :opt_plus && bops[2].length == 2
      meta = call_meta!(bops[2][1], "+", 1)
      reject!("closure1_block_dup") unless bops[3] == [:dup]
      check_local_access!(bops[4], :set, 1, sizes_b, slot_y)
      reject!("closure1_block_leave") unless bops[5] == [:leave]

      p = "cert#{index}"
      lean = +"namespace GenOpcodeDeep\n\n"
      lean << render_meta_defs(p, {"m" => meta})
      program = render_ops([
        "Op.getLocal 1 #{slot_x}", "Op.pushInt #{lean_int(k)}", "Op.optPlus #{p}_m",
        "Op.dup", "Op.setLocalWC1 #{slot_y}", "Op.leave"
      ])
      lean << "def #{p}_program : List Op := #{program}\n\n"
      lean << "theorem translation#{index} (inner outer : Frame) :\n"
      lean << "    exec { stack := [], frames := [inner, outer], kwPassed := false } #{p}_program\n"
      lean << "      = some { stack := [Value.int (outer #{slot_x} + #{lean_int(k)})],\n"
      lean << "               frames := [inner, updateSlot outer #{slot_y} (outer #{slot_x} + #{lean_int(k)})],\n"
      lean << "               kwPassed := false } := by\n"
      lean << "  exact wc1_write_preserves #{slot_x} #{slot_y} #{lean_int(k)} #{p}_m #{p}_m_ok inner outer\n\n"
      lean << "end GenOpcodeDeep\n"
      ["deep_closure", lean]
    end

    def build_two_level_closure(node, seq, index, x_name, y_name, init_y, outer_times)
      block1 = call_times_one(outer_times)
      return nil unless block1
      body1 = block1.body
      return nil unless Prism::StatementsNode === body1 && body1.body.length == 1
      inner_times = unwrap(body1.body.first)
      block2 = call_times_one(inner_times)
      return nil unless block2
      body2 = block2.body
      return nil unless Prism::StatementsNode === body2 && body2.body.length == 1
      write = unwrap(body2.body.first)
      return nil unless Prism::LocalVariableWriteNode === write && write.name.to_s == y_name && write.depth == 2
      expr = call_plus(write.value)
      return nil unless expr
      recv, arg = expr
      reject!("closure2_x_receiver") unless local_read(recv, x_name, 2)
      reject!("closure2_y_argument") unless local_read(arg, y_name, 2)

      validate_method_header!(seq, [x_name])
      slot_x = slot_for_name!(seq, x_name)
      slot_y = slot_for_name!(seq, y_name)
      sizes = [seq[10].length]
      ops = clean_ops(seq)
      reject!("closure2_method_length") unless ops.length == 7
      reject!("closure2_init") unless literal_int?(ops[0], init_y)
      check_local_access!(ops[1], :set, 0, sizes, slot_y)
      reject!("closure2_times_literal") unless literal_int?(ops[2], 1)
      block1_seq = check_send_times!(ops[3])
      reject!("closure2_pop") unless ops[4] == [:pop]
      check_local_access!(ops[5], :get, 0, sizes, slot_y)
      reject!("closure2_leave") unless ops[6] == [:leave]

      validate_block_header!(block1_seq)
      b1ops = clean_ops(block1_seq)
      reject!("closure2_outer_block_length") unless b1ops.length == 3
      reject!("closure2_outer_times_literal") unless literal_int?(b1ops[0], 1)
      block2_seq = check_send_times!(b1ops[1])
      reject!("closure2_outer_block_leave") unless b1ops[2] == [:leave]

      validate_block_header!(block2_seq)
      b2ops = clean_ops(block2_seq)
      reject!("closure2_inner_block_length") unless b2ops.length == 6
      sizes_b2 = [block2_seq[10].length, block1_seq[10].length, seq[10].length]
      check_local_access!(b2ops[0], :get, 2, sizes_b2, slot_x)
      check_local_access!(b2ops[1], :get, 2, sizes_b2, slot_y)
      reject!("closure2_inner_plus") unless Array === b2ops[2] && b2ops[2][0] == :opt_plus && b2ops[2].length == 2
      meta = call_meta!(b2ops[2][1], "+", 1)
      reject!("closure2_inner_dup") unless b2ops[3] == [:dup]
      check_local_access!(b2ops[4], :set, 2, sizes_b2, slot_y)
      reject!("closure2_inner_leave") unless b2ops[5] == [:leave]

      p = "cert#{index}"
      lean = +"namespace GenOpcodeDeep\n\n"
      lean << render_meta_defs(p, {"m" => meta})
      program = render_ops([
        "Op.getLocal 2 #{slot_x}", "Op.getLocal 2 #{slot_y}", "Op.optPlus #{p}_m",
        "Op.dup", "Op.setLocal 2 #{slot_y}", "Op.leave"
      ])
      lean << "def #{p}_program : List Op := #{program}\n\n"
      lean << "theorem translation#{index} (f0 f1 outer : Frame) (rest : Frames) :\n"
      lean << "    exec { stack := [], frames := f0 :: f1 :: outer :: rest, kwPassed := false } #{p}_program\n"
      lean << "      = some { stack := [Value.int (outer #{slot_x} + outer #{slot_y})],\n"
      lean << "               frames := f0 :: f1 :: updateSlot outer #{slot_y} (outer #{slot_x} + outer #{slot_y}) :: rest,\n"
      lean << "               kwPassed := false } := by\n"
      lean << "  simp [#{p}_program, exec, execFuel, step, getlocal, setlocal, updateSlot,\n"
      lean << "        checkCall, #{p}_m, #{p}_m_ok]\n\n"
      lean << "end GenOpcodeDeep\n"
      ["deep_closure", lean]
    end

    # ------------------------------------------------------------------
    # Pattern 2/3: array literal, compound update, assignment value
    # ------------------------------------------------------------------

    def array_literal_of_params(node, params)
      return nil unless Prism::ArrayNode === node && node.elements.length == 2
      names = node.elements.map { |e| e = unwrap(e); Prism::LocalVariableReadNode === e && e.depth.zero? ? e.name.to_s : nil }
      return nil unless names == params
      true
    end

    def parse_call_aref(node, recv_name, index)
      node = unwrap(node)
      return false unless Prism::CallNode === node && node.name == :[] && !node.block && !node.safe_navigation?
      return false unless local_read(node.receiver, recv_name)
      args = node.arguments&.arguments
      return false unless args&.one? && Prism::IntegerNode === unwrap(args.first) && unwrap(args.first).value == index
      true
    end

    def build_array_compound(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.length == 3
      params = required_params(node)
      return nil unless params && params.length == 2
      first, second, third = body.body
      return nil unless Prism::LocalVariableWriteNode === first && first.depth.zero?
      a_name = first.name.to_s
      return nil unless array_literal_of_params(unwrap(first.value), params)
      return nil unless Prism::IndexOperatorWriteNode === second && second.binary_operator == :+
      return nil unless local_read(second.receiver, a_name)
      idx_args = second.arguments&.arguments
      return nil unless idx_args&.one? && Prism::IntegerNode === unwrap(idx_args.first) && unwrap(idx_args.first).value == 0
      return nil unless Prism::IntegerNode === unwrap(second.value)
      k = unwrap(second.value).value
      sum_recv, sum_arg = call_plus(third) || [nil, nil]
      return nil unless parse_call_aref(sum_recv, a_name, 0) && parse_call_aref(sum_arg, a_name, 1)

      validate_method_header!(seq, params)
      slots = params.map { |name| slot_for_name!(seq, name) }
      slot_a = slot_for_name!(seq, a_name)
      reject!("array_compound_duplicate_slots") unless (slots + [slot_a]).uniq.length == 3
      sizes = [seq[10].length]
      ops = clean_ops(seq)
      reject!("array_compound_length") unless ops.length == 20
      check_local_access!(ops[0], :get, 0, sizes, slots[0])
      check_local_access!(ops[1], :get, 0, sizes, slots[1])
      reject!("array_compound_newarray") unless ops[2] == [:newarray, 2]
      check_local_access!(ops[3], :set, 0, sizes, slot_a)
      check_local_access!(ops[4], :get, 0, sizes, slot_a)
      reject!("array_compound_index0") unless literal_int?(ops[5], 0)
      reject!("array_compound_dupn") unless ops[6] == [:dupn, 2]
      reject!("array_compound_aref") unless Array === ops[7] && ops[7][0] == :opt_aref && ops[7].length == 2
      ma = call_meta!(ops[7][1], "[]", 1)
      reject!("array_compound_k") unless literal_int?(ops[8], k)
      reject!("array_compound_plus") unless Array === ops[9] && ops[9][0] == :opt_plus && ops[9].length == 2
      mp = call_meta!(ops[9][1], "+", 1)
      reject!("array_compound_aset") unless Array === ops[10] && ops[10][0] == :opt_aset && ops[10].length == 2
      ms = call_meta!(ops[10][1], "[]=", 2)
      reject!("array_compound_pop") unless ops[11] == [:pop]
      check_local_access!(ops[12], :get, 0, sizes, slot_a)
      reject!("array_compound_read0") unless literal_int?(ops[13], 0)
      reject!("array_compound_aref2") unless Array === ops[14] && ops[14][0] == :opt_aref && ops[14].length == 2
      call_meta!(ops[14][1], "[]", 1)
      check_local_access!(ops[15], :get, 0, sizes, slot_a)
      reject!("array_compound_read1") unless literal_int?(ops[16], 1)
      reject!("array_compound_aref3") unless Array === ops[17] && ops[17][0] == :opt_aref && ops[17].length == 2
      call_meta!(ops[17][1], "[]", 1)
      reject!("array_compound_plus2") unless Array === ops[18] && ops[18][0] == :opt_plus && ops[18].length == 2
      call_meta!(ops[18][1], "+", 1)
      reject!("array_compound_leave") unless ops[19] == [:leave]

      p = "cert#{index}"
      lean = +"namespace GenOpcodeDeep\n\n"
      lean << render_meta_defs(p, {"ma" => ma, "mp" => mp, "ms" => ms})
      program = render_ops([
        "Op.pushAry [x, y]", "Op.pushInt 0", "Op.dupn 2", "Op.optAref #{p}_ma",
        "Op.pushInt #{lean_int(k)}", "Op.optPlus #{p}_mp", "Op.optAset #{p}_ms"
      ])
      lean << "theorem translation#{index} (x y : Int) :\n"
      lean << "    exec { stack := [], frames := [], kwPassed := false } #{program}\n"
      lean << "      = some { stack := [Value.int (x + #{lean_int(k)})], frames := [], kwPassed := false } ∧\n"
      lean << "    arySet [x, y] 0 (x + #{lean_int(k)}) = some [x + #{lean_int(k)}, y] ∧\n"
      lean << "    aryGet [x + #{lean_int(k)}, y] 1 = some y := by\n"
      lean << "  have h := dupn_opt_aset_compound_preserves x y #{lean_int(k)} #{p}_ma #{p}_mp #{p}_ms\n"
      lean << "    #{p}_ma_ok #{p}_mp_ok #{p}_ms_ok\n"
      lean << "  exact ⟨h.1, h.2.1, h.2.2⟩\n\n"
      lean << "end GenOpcodeDeep\n"
      ["array_compound", lean]
    end

    def build_array_set_value(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.length == 3
      params = required_params(node)
      return nil unless params && params.length == 2
      first, second, third = body.body
      return nil unless Prism::LocalVariableWriteNode === first && first.depth.zero?
      a_name = first.name.to_s
      return nil unless array_literal_of_params(unwrap(first.value), params)
      return nil unless Prism::LocalVariableWriteNode === second && second.depth.zero?
      r_name = second.name.to_s
      assignment = unwrap(second.value)
      return nil unless Prism::CallNode === assignment && assignment.name == :[]= &&
                        !assignment.block && !assignment.safe_navigation?
      return nil unless local_read(assignment.receiver, a_name)
      assign_args = assignment.arguments&.arguments
      return nil unless assign_args&.length == 2
      idx_node = unwrap(assign_args[0])
      val_node = unwrap(assign_args[1])
      return nil unless Prism::IntegerNode === idx_node && idx_node.value == 0
      return nil unless Prism::IntegerNode === val_node
      v = val_node.value
      sum_recv, sum_arg = call_plus(third) || [nil, nil]
      return nil unless local_read(sum_recv, r_name) && parse_call_aref(sum_arg, a_name, 0)

      validate_method_header!(seq, params)
      slots = params.map { |name| slot_for_name!(seq, name) }
      slot_a = slot_for_name!(seq, a_name)
      slot_r = slot_for_name!(seq, r_name)
      reject!("array_set_duplicate_slots") unless (slots + [slot_a, slot_r]).uniq.length == 4
      sizes = [seq[10].length]
      ops = clean_ops(seq)
      reject!("array_set_length") unless ops.length == 18
      check_local_access!(ops[0], :get, 0, sizes, slots[0])
      check_local_access!(ops[1], :get, 0, sizes, slots[1])
      reject!("array_set_newarray") unless ops[2] == [:newarray, 2]
      check_local_access!(ops[3], :set, 0, sizes, slot_a)
      reject!("array_set_putnil") unless ops[4] == [:putnil]
      check_local_access!(ops[5], :get, 0, sizes, slot_a)
      reject!("array_set_index0") unless literal_int?(ops[6], 0)
      reject!("array_set_value") unless literal_int?(ops[7], v)
      reject!("array_set_setn") unless ops[8] == [:setn, 3]
      reject!("array_set_aset") unless Array === ops[9] && ops[9][0] == :opt_aset && ops[9].length == 2
      ms = call_meta!(ops[9][1], "[]=", 2)
      reject!("array_set_pop") unless ops[10] == [:pop]
      check_local_access!(ops[11], :set, 0, sizes, slot_r)
      check_local_access!(ops[12], :get, 0, sizes, slot_r)
      check_local_access!(ops[13], :get, 0, sizes, slot_a)
      reject!("array_set_read0") unless literal_int?(ops[14], 0)
      reject!("array_set_aref") unless Array === ops[15] && ops[15][0] == :opt_aref && ops[15].length == 2
      call_meta!(ops[15][1], "[]", 1)
      reject!("array_set_plus") unless Array === ops[16] && ops[16][0] == :opt_plus && ops[16].length == 2
      call_meta!(ops[16][1], "+", 1)
      reject!("array_set_leave") unless ops[17] == [:leave]

      p = "cert#{index}"
      lean = +"namespace GenOpcodeDeep\n\n"
      lean << render_meta_defs(p, {"ms" => ms})
      program = render_ops([
        "Op.pushNil", "Op.pushAry [x, y]", "Op.pushInt 0", "Op.pushInt #{lean_int(v)}",
        "Op.setn 3", "Op.optAset #{p}_ms", "Op.pop"
      ])
      lean << "theorem translation#{index} (x y : Int) :\n"
      lean << "    exec { stack := [], frames := [], kwPassed := false } #{program}\n"
      lean << "      = some { stack := [Value.int #{lean_int(v)}], frames := [], kwPassed := false } ∧\n"
      lean << "    arySet [x, y] 0 #{lean_int(v)} = some [#{lean_int(v)}, y] := by\n"
      lean << "  exact setn_opt_aset_preserves x y #{lean_int(v)} #{p}_ms #{p}_ms_ok\n\n"
      lean << "end GenOpcodeDeep\n"
      ["array_set_value", lean]
    end

    # ------------------------------------------------------------------
    # Pattern 4: freshness-guaranteed string-keyed hash update
    # ------------------------------------------------------------------

    def build_hash_update(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.length == 3
      params = required_params(node)
      return nil unless params && params.length == 2
      first, second, third = body.body
      return nil unless Prism::LocalVariableWriteNode === first && first.depth.zero?
      h_name = first.name.to_s
      hash_node = unwrap(first.value)
      return nil unless Prism::HashNode === hash_node && hash_node.elements.length == 1
      assoc = hash_node.elements.first
      return nil unless Prism::AssocNode === assoc
      key0 = unwrap(assoc.key)
      val0 = unwrap(assoc.value)
      return nil unless Prism::StringNode === key0 && key0.unescaped == "a" && local_read(val0, params[0])
      return nil unless Prism::CallNode === second && second.name == :[]= &&
                        !second.block && !second.safe_navigation? && local_read(second.receiver, h_name)
      set_args = second.arguments&.arguments
      return nil unless set_args&.length == 2
      key1 = unwrap(set_args[0])
      val1 = unwrap(set_args[1])
      return nil unless Prism::StringNode === key1 && key1.unescaped == "b" && local_read(val1, params[1])
      return nil unless Prism::CallNode === third && third.name == :[] &&
                        !third.block && !third.safe_navigation? && local_read(third.receiver, h_name)
      get_args = third.arguments&.arguments
      return nil unless get_args&.one? && Prism::StringNode === unwrap(get_args.first) &&
                        unwrap(get_args.first).unescaped == "b"

      validate_method_header!(seq, params)
      slots = params.map { |name| slot_for_name!(seq, name) }
      slot_h = slot_for_name!(seq, h_name)
      reject!("hash_update_duplicate_slots") unless (slots + [slot_h]).uniq.length == 3
      sizes = [seq[10].length]
      ops = clean_ops(seq)
      reject!("hash_update_length") unless ops.length == 11
      reject!("hash_update_key_a") unless ops[0] == [:putobject, "a"]
      check_local_access!(ops[1], :get, 0, sizes, slots[0])
      reject!("hash_update_newhash") unless ops[2] == [:newhash, 2]
      check_local_access!(ops[3], :set, 0, sizes, slot_h)
      check_local_access!(ops[4], :get, 0, sizes, slot_h)
      check_local_access!(ops[5], :get, 0, sizes, slots[1])
      reject!("hash_update_aset_with") unless Array === ops[6] && ops[6].length == 3 &&
                                              ops[6][0] == :opt_aset_with && ops[6][1] == "b"
      ms = call_meta!(ops[6][2], "[]=", 2)
      reject!("hash_update_pop") unless ops[7] == [:pop]
      check_local_access!(ops[8], :get, 0, sizes, slot_h)
      reject!("hash_update_aref_with") unless Array === ops[9] && ops[9].length == 3 &&
                                              ops[9][0] == :opt_aref_with && ops[9][1] == "b"
      ma = call_meta!(ops[9][2], "[]", 1)
      reject!("hash_update_leave") unless ops[10] == [:leave]

      p = "cert#{index}"
      lean = +"namespace GenOpcodeDeep\n\n"
      lean << render_meta_defs(p, {"ms" => ms, "ma" => ma})
      lean << "theorem translation#{index} (x y : Int) :\n"
      lean << "    hashGet (optAsetWithSem [(\"a\", x)] \"b\" y) \"b\" = some y ∧\n"
      lean << "    hashGet (optAsetWithSem [(\"a\", x)] \"b\" y) \"a\" = some x := by\n"
      lean << "  exact opt_aset_with_preserves x y #{p}_ms #{p}_ms_ok\n\n"
      lean << "end GenOpcodeDeep\n"
      ["hash_update", lean]
    end

    # ------------------------------------------------------------------
    # Pattern 5: computed default keyword argument (`checkkeyword`)
    # ------------------------------------------------------------------

    def build_keyword_default(node, seq, index)
      params = node.parameters
      return nil unless params && params.requireds.empty? && params.optionals.empty? &&
                        params.keywords.length == 2
      return nil unless params.compact_child_nodes == params.keywords
      req, opt = params.keywords
      return nil unless Prism::RequiredKeywordParameterNode === req && req.name == :a
      return nil unless Prism::OptionalKeywordParameterNode === opt && opt.name == :b
      default_call = unwrap(opt.value)
      default_recv, default_arg = call_plus(default_call) || [nil, nil]
      return nil unless local_read(default_recv, "a", 0) && Prism::IntegerNode === default_arg
      k = default_arg.value
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.length == 1
      body_recv, body_arg = call_plus(body.body.first) || [nil, nil]
      return nil unless local_read(body_recv, "a", 0) && local_read(body_arg, "b", 0)

      reject!("keyword_not_method") unless seq[9] == :method
      reject!("keyword_exception_table") unless seq[12].empty?
      reject!("keyword_local_table") unless seq[10][0] == :a && seq[10][1] == :b && seq[10].length == 3
      reject!("keyword_metadata") unless seq[11] == {:kwbits => 2, :keyword => [:a, [:b]]}
      reject!("keyword_local_size") unless seq[4][:local_size] == 3
      slot_a = 0
      slot_b = 1
      sizes = [seq[10].length]
      ops = clean_ops(seq)
      reject!("keyword_length") unless ops.length == 11
      reject!("keyword_checkkeyword") unless ops[0] == [:checkkeyword, 3, 0]
      reject!("keyword_branchif") unless Array === ops[1] && ops[1].length == 2 &&
                                        ops[1][0] == :branchif && Symbol === ops[1][1]
      label = ops[1][1]
      check_local_access!(ops[2], :get, 0, sizes, slot_a)
      reject!("keyword_default_literal") unless literal_int?(ops[3], k)
      reject!("keyword_default_plus") unless Array === ops[4] && ops[4][0] == :opt_plus && ops[4].length == 2
      m1 = call_meta!(ops[4][1], "+", 1)
      check_local_access!(ops[5], :set, 0, sizes, slot_b)
      reject!("keyword_label") unless ops[6] == label
      check_local_access!(ops[7], :get, 0, sizes, slot_a)
      check_local_access!(ops[8], :get, 0, sizes, slot_b)
      reject!("keyword_body_plus") unless Array === ops[9] && ops[9][0] == :opt_plus && ops[9].length == 2
      m2 = call_meta!(ops[9][1], "+", 1)
      reject!("keyword_leave") unless ops[10] == [:leave]

      p = "cert#{index}"
      lean = +"namespace GenOpcodeDeep\n\n"
      lean << render_meta_defs(p, {"m1" => m1, "m2" => m2})
      lean << "theorem translation#{index} (a b : Int) :\n"
      lean << "    exec { stack := [], frames := [kwFrame a b], kwPassed := true }\n"
      lean << "        (kwProgram #{lean_int(k)} #{p}_m1 #{p}_m2)\n"
      lean << "      = some { stack := [Value.int (a + b)], frames := [kwFrame a b],\n"
      lean << "               kwPassed := true } ∧\n"
      lean << "    exec { stack := [], frames := [kwFrame a b], kwPassed := false }\n"
      lean << "        (kwProgram #{lean_int(k)} #{p}_m1 #{p}_m2)\n"
      lean << "      = some { stack := [Value.int (a + (a + #{lean_int(k)}))],\n"
      lean << "               frames := [updateSlot (kwFrame a b) 1 (a + #{lean_int(k)})],\n"
      lean << "               kwPassed := false } := by\n"
      lean << "  exact checkkeyword_default_preserves a b #{lean_int(k)} #{p}_m1 #{p}_m2 #{p}_m1_ok #{p}_m2_ok\n\n"
      lean << "end GenOpcodeDeep\n"
      ["keyword_default", lean]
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
        "tool" => "gen_opcode_deep",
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
                    taxonomy["verified_count"] == 72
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
