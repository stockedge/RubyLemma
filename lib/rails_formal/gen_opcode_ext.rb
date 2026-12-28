# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "prism"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W75: CRuby 3.4.13 pure-opcode taxonomy and direct YARV translation
  # validation for the extension instructions modelled in Rails/GenOpcodeExt.lean.
  module GenOpcodeExt
    module_function

    TCB_ASSUMPTIONS = [
      "Prism.parse",
      "RubyVM::InstructionSequence#to_a",
      "unmodified core Ruby methods"
    ].freeze

    # The 54 base instructions already covered by W1-W70.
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

    ADDED_VERIFIED = %w[
      branchnil duphash expandarray newhash nop opt_ary_freeze
      opt_hash_freeze opt_reverse
    ].freeze

    EXPANDABLE_UNMODELED = %w[
      adjuststack checkkeyword checkmatch checktype concatarray dupn
      getblockparam getblockparamproxy getinstancevariable getlocal intern
      invokeblock opt_aset opt_aset_with opt_regexpmatch2 pushtoarraykwsplat
      putself send sendforward setblockparam setinstancevariable setlocal
      setlocal_WC_1 setn splatkw throw toregexp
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
      verified = (EXISTING_VERIFIED + ADDED_VERIFIED).uniq.sort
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
        verified.length == 62 && unclassified.empty? && duplicates.empty? &&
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

    # Verify a Ruby source string.  A separate file opcode_ext_N.lean is emitted
    # for each method and checked by Lean (through GenAudit.verify).
    def verify_source(source, output_dir = nil, path: "source.rb", compiled: nil,
                      yarv_overrides: nil, **options)
      output_dir ||= options[:dir] || options[:output_dir]
      output_dir ||= Dir.mktmpdir("gen_opcode_ext")
      FileUtils.mkdir_p(output_dir)
      source = source.to_s
      base_path = File.expand_path("../../Rails/GenOpcodeExt.lean", __dir__)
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
      result ||= {
        "status" => "unknown",
        "source_sha256" => Digest::SHA256.hexdigest(source.to_s),
        "whole_cruby_compiler_correctness" => "unknown",
        "dynamic_redefinition_absence" => "unknown",
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup,
        "methods" => []
      }
      result.merge("status" => "unknown", "reason" => "#{e.class}: #{e.message}")
    rescue StandardError => e
      result ||= {}
      result.merge("status" => "unknown", "reason" => "#{e.class}: #{e.message}",
                   "whole_cruby_compiler_correctness" => "unknown",
                   "dynamic_redefinition_absence" => "unknown",
                   "tcb_assumptions" => TCB_ASSUMPTIONS.dup, "methods" => result["methods"] || [])
    end

    def verify_certificate(output_dir, filename, expected_sha256: nil, theorem: nil)
      path = File.join(output_dir, filename)
      unless File.file?(path)
        return {"status" => "unknown", "reason" => "certificate_missing", "file" => filename}
      end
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
    # Ruby-side verifier internals
    # ------------------------------------------------------------------

    def verify_method(node, sequences, index, output_dir, base_text, overrides)
      loc = node.location
      row = {
        "name" => node.name.to_s,
        "line" => loc.start_line,
        "status" => "unknown"
      }
      seq = if overrides && (overrides.key?(node.name.to_s) || overrides.key?(node.name.to_sym))
              overrides[node.name.to_s] || overrides[node.name.to_sym]
            else
              key = [loc.start_line, loc.start_column, loc.end_line, loc.end_column]
              sequences[key] || sequences.values.find do |candidate|
                candidate[5] == node.name.to_s && candidate[4][:code_location][0] == loc.start_line
              end
            end
      raise Unsupported, "missing_yarv_sequence" unless seq
      row["yarv_sha256"] = Digest::SHA256.hexdigest(JSON.generate(seq))

      pattern, lean_body = build_certificate(node, seq, index)
      row["pattern"] = pattern
      row["theorem"] = "translation#{index}"
      text = base_text + "\n" + lean_body
      proof = GenAudit.verify(output_dir, "opcode_ext_#{index}.lean", text)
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
    rescue Unsupported => e
      row ||= {"name" => node.name.to_s, "line" => loc.start_line, "status" => "unknown"}
      row.merge("status" => "unknown", "reason" => e.message)
    rescue KeyError, TypeError, ArgumentError, NoMethodError, Prism::Error => e
      row ||= {"name" => node.name.to_s, "line" => loc.start_line, "status" => "unknown"}
      row.merge("status" => "unknown", "reason" => "unsupported:#{e.message}")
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

    def method_params!(node)
      parameters = node.parameters
      return [] unless parameters
      reject!("unsupported_parameters") unless parameters.requireds.all?(Prism::RequiredParameterNode)
      reject!("unsupported_parameters") unless parameters.compact_child_nodes == parameters.requireds
      parameters.requireds.map(&:name)
    end

    def validate_sequence_header!(node, seq, params, allow_catch: false)
      reject!("not_a_method_sequence") unless seq[9] == :method
      reject!("unsupported_exception_table") unless allow_catch || seq[12].empty?
      expected = params.empty? ? {} : {:lead_num => params.length}
      reject!("unsupported_argument_shape") unless seq[11] == expected
      reject!("unsupported_local_table") unless seq[10].take(params.length) == params.map(&:to_sym)
      reject!("duplicate_local_names") unless seq[10].uniq.length == seq[10].length
      reject!("unsupported_local_size") unless seq[4][:local_size] == seq[10].size
    end

    def clean_ops(seq)
      seq[13].reject do |value|
        Integer === value || (Symbol === value && value.to_s.start_with?("RUBY_EVENT_"))
      end
    end

    def slot_from_operand!(seq, operand)
      size = seq[10].size
      reject!("invalid_local_operand") unless Integer === operand && operand.between?(3, size + 2)
      size + 2 - operand
    end

    def slot_for_name!(seq, name)
      slot = seq[10].index(name.to_sym)
      reject!("unknown_local_slot:#{name}") unless slot
      slot
    end

    def call_meta!(meta, mid, argc)
      reject!("invalid_call_metadata") unless Hash === meta
      reject!("invalid_call_metadata") unless meta.keys.map(&:to_sym).sort == %i[flag mid orig_argc].sort
      reject!("invalid_call_mid") unless meta[:mid].to_s == mid.to_s
      reject!("invalid_call_flag") unless meta[:flag] == 16
      reject!("invalid_call_argc") unless meta[:orig_argc] == argc
      meta
    end

    def source_ref!(node, params)
      node = unwrap(node)
      case node
      when Prism::LocalVariableReadNode
        reject!("dynamic_local_depth") unless node.depth.zero? && params.include?(node.name)
        {"kind" => :param, "name" => node.name.to_s}
      when Prism::IntegerNode
        {"kind" => :int, "value" => node.value}
      when Prism::NilNode
        {"kind" => :nil, "value" => nil}
      when Prism::TrueNode
        {"kind" => :bool, "value" => true}
      when Prism::FalseNode
        {"kind" => :bool, "value" => false}
      when Prism::SymbolNode
        {"kind" => :symbol, "value" => node.unescaped}
      else
        reject!("unsupported_source_expression:#{node.class}")
      end
    end

    def yarv_leaf!(ins, seq, params)
      reject!("invalid_leaf_instruction") unless Array === ins
      case ins[0]
      when :getlocal_WC_0
        reject!("invalid_leaf_instruction") unless ins.length == 2
        slot = slot_from_operand!(seq, ins[1])
        name = seq[10][slot].to_s
        reject!("non_parameter_local:#{name}") unless params.include?(name.to_sym)
        {"kind" => :param, "name" => name, "slot" => slot}
      when :putobject
        reject!("invalid_leaf_instruction") unless ins.length == 2
        value = ins[1]
        case value
        when Integer then {"kind" => :int, "value" => value, "slot" => nil}
        when Symbol then {"kind" => :symbol, "value" => value.to_s, "slot" => nil}
        when true, false then {"kind" => :bool, "value" => value, "slot" => nil}
        else reject!("unsupported_leaf_literal:#{value.class}")
        end
      when :putobject_INT2FIX_0_
        reject!("invalid_leaf_instruction") unless ins.length == 1
        {"kind" => :int, "value" => 0, "slot" => nil}
      when :putobject_INT2FIX_1_
        reject!("invalid_leaf_instruction") unless ins.length == 1
        {"kind" => :int, "value" => 1, "slot" => nil}
      when :putnil
        reject!("invalid_leaf_instruction") unless ins.length == 1
        {"kind" => :nil, "value" => nil, "slot" => nil}
      else
        reject!("unsupported_leaf_instruction:#{ins[0]}")
      end
    end

    def match_ref!(source_ref, yarv_ref)
      reject!("leaf_kind_mismatch:#{source_ref['kind']}:#{yarv_ref['kind']}") unless source_ref["kind"] == yarv_ref["kind"]
      case source_ref["kind"]
      when :param
        reject!("leaf_parameter_mismatch") unless source_ref["name"] == yarv_ref["name"]
      when :int, :bool, :symbol
        reject!("leaf_value_mismatch") unless source_ref["value"] == yarv_ref["value"]
      when :nil
        # both nil
      end
      yarv_ref
    end

    def build_certificate(node, seq, index)
      builders = [
        [:safe_nav, method(:build_safe_nav)],
        [:lookup, method(:build_lookup)],
        [:multi_write, method(:build_multi_write)],
        [:nop, method(:build_nop)]
      ]
      builders.each do |_tag, builder|
        built = builder.call(node, seq, index)
        return built if built
      end
      reject!("unsupported_source_shape")
    end

    # ------------------------------------------------------------------
    # Lean text helpers
    # ------------------------------------------------------------------

    def lean_string(text)
      reject!("unsupported_non_ascii_string") unless text.is_a?(String) && text.ascii_only?
      reject!("unsupported_string_control") if text.bytes.any? { |b| b < 0x20 || b >= 0x7f }
      JSON.generate(text)
    end

    def lean_int(n)
      "(#{Integer(n)})"
    end

    def lean_opt_int(value)
      value.nil? ? "none" : "some (#{Integer(value)})"
    end

    def lean_value_from_ref(ref, dynamic_names = {})
      case ref["kind"]
      when :int then "Value.int #{lean_int(ref['value'])}"
      when :nil then "Value.nil"
      when :bool then "Value.bool #{ref['value'] ? 'true' : 'false'}"
      when :symbol then "Value.sym #{lean_string(ref['value'])}"
      when :param
        name = dynamic_names.fetch(ref["name"]) { reject!("missing_dynamic_binding:#{ref['name']}") }
        "Value.int #{name}"
      else
        reject!("unsupported_value_ref")
      end
    end

    def render_meta(name, meta)
      "def #{name} : CallMeta := { mid := #{lean_string(meta[:mid].to_s)}, flag := #{Integer(meta[:flag])}, argc := #{Integer(meta[:orig_argc])} }\n"
    end

    def render_meta_hypothesis(name, hyp_name, mid, argc)
      "theorem #{hyp_name} : checkCall #{lean_string(mid)} #{Integer(argc)} #{name} = true := by decide\n"
    end

    def render_op_from_leaf(ref, prefix = "cert")
      case ref["kind"]
      when :param then "Op.getLocal #{ref['slot']}"
      when :int then "Op.pushInt #{lean_int(ref['value'])}"
      when :nil then "Op.pushVal Value.nil"
      when :bool then "Op.pushVal (Value.bool #{ref['value'] ? 'true' : 'false'})"
      when :symbol then "Op.pushSym #{lean_string(ref['value'])}"
      else reject!("unsupported_op_leaf")
      end
    end

    def render_ops(ops)
      "[#{ops.join(', ')}]"
    end

    # ------------------------------------------------------------------
    # Safe navigation: x&.abs, x&.succ, x&.+(k)
    # ------------------------------------------------------------------

    def build_safe_nav(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.one?
      call = unwrap(body.body.first)
      return nil unless Prism::CallNode === call && call.safe_navigation?
      params = method_params!(node)
      validate_sequence_header!(node, seq, params)
      x = source_ref!(call.receiver, params)
      reject!("safe_nav_receiver") unless x["kind"] == :param
      f_kind = nil
      f_arg = nil
      fingerprint = nil
      case call.name
      when :abs
        reject!("safe_nav_arguments") if call.arguments || call.block
        f_kind = :abs
        fingerprint = ["abs", 0]
      when :succ
        reject!("safe_nav_arguments") if call.arguments || call.block
        f_kind = :succ
        fingerprint = ["succ", 0]
      when :+
        args = call.arguments&.arguments
        reject!("safe_nav_arguments") unless !call.block && args&.one? && Prism::IntegerNode === args.first
        f_kind = :plus
        f_arg = args.first.value
        fingerprint = ["+", 1]
      else
        reject!("unsupported_safe_navigation_method:#{call.name}")
      end
      ops = clean_ops(seq)
      reject!("safe_nav_sequence") unless ops.any?
      first = ops[0]
      reject!("safe_nav_getlocal") unless Array === first && first[0] == :getlocal_WC_0
      slot = slot_from_operand!(seq, first[1])
      reject!("safe_nav_receiver_slot") unless seq[10][slot].to_s == x["name"]
      reject!("safe_nav_dup") unless ops[1] == [:dup]
      reject!("safe_nav_branchnil") unless Array === ops[2] && ops[2][0] == :branchnil && Symbol === ops[2][1]
      label = ops[2][1]
      mid_ops = ops[3...-2]
      reject!("safe_nav_sequence") unless ops[-2] == label && ops[-1] == [:leave]
      reject!("safe_nav_body") unless mid_ops
      call_meta = nil
      case f_kind
      when :abs
        reject!("safe_nav_body") unless mid_ops.length == 1 && Array === mid_ops[0] &&
                                     mid_ops[0][0] == :opt_send_without_block
        call_meta = call_meta!(mid_ops[0][1], "abs", 0)
      when :succ
        reject!("safe_nav_body") unless mid_ops.length == 1 && Array === mid_ops[0]
        if mid_ops[0][0] == :opt_succ
          call_meta = call_meta!(mid_ops[0][1], "succ", 0)
        elsif mid_ops[0][0] == :opt_send_without_block
          call_meta = call_meta!(mid_ops[0][1], "succ", 0)
        else
          reject!("safe_nav_body")
        end
      when :plus
        reject!("safe_nav_body") unless mid_ops.length == 2 && Array === mid_ops[1] &&
                                     mid_ops[1][0] == :opt_plus
        literal = yarv_leaf!(mid_ops[0], seq, params)
        reject!("safe_nav_plus_literal") unless literal["kind"] == :int && literal["value"] == f_arg
        call_meta = call_meta!(mid_ops[1][1], "+", 1)
      end
      f_term =
        case f_kind
        when :abs then "fun n => if n < 0 then -n else n"
        when :succ then "fun n => n + 1"
        when :plus then "fun n => n + #{lean_int(f_arg)}"
        end
      p = "cert#{index}"
      lean = +"namespace GenOpcodeExt\n\n"
      lean << render_meta("#{p}_call", call_meta)
      lean << render_meta_hypothesis("#{p}_call", "#{p}_call_ok", fingerprint[0], fingerprint[1])
      lean << "def #{p}_f : Int -> Int := #{f_term}\n\n"
      lean << "theorem translation#{index} (x : Option Int) :\n"
      lean << "    execSafe #{p}_f [] [SafeOp.pushOpt x, .dup, .branchNil 1, .callUnary, .label 1, .leave]\n"
      lean << "      = some [Option.map #{p}_f x] := by\n"
      lean << "  have _ := #{p}_call_ok\n"
      lean << "  exact safeNav_preserves #{p}_f x\n\n"
      lean << "end GenOpcodeExt\n"
      row_extra = {"pattern" => "safe_nav", "method" => call.name.to_s}
      # build_certificate callers only consume [pattern, text]; keep metadata via
      # the returned pair (pattern is re-derived by caller from result above).
      ["safe_nav", lean]
    end

    # ------------------------------------------------------------------
    # Array/Hash literal lookup patterns
    # ------------------------------------------------------------------

    def parse_array_literal!(node)
      reject!("array_literal") unless Prism::ArrayNode === node
      reject!("array_too_large") if node.elements.length > 64
      node.elements.map do |element|
        element = unwrap(element)
        case element
        when Prism::IntegerNode then element.value
        when Prism::NilNode then nil
        else reject!("unsupported_array_element:#{element.class}")
        end
      end
    end

    def parse_hash_source!(node, params)
      reject!("hash_literal") unless Prism::HashNode === node
      reject!("hash_too_large") if node.elements.length > 64
      node.elements.map do |assoc|
        reject!("unsupported_hash_element") unless Prism::AssocNode === assoc
        key_node = unwrap(assoc.key)
        reject!("hash_keys_must_be_symbols") unless Prism::SymbolNode === key_node
        key = key_node.unescaped
        reject!("unsupported_hash_key") unless key.ascii_only?
        value_node = unwrap(assoc.value)
        case value_node
        when Prism::IntegerNode
          {"key" => key, "kind" => :int, "value" => value_node.value}
        when Prism::NilNode
          {"key" => key, "kind" => :nil, "value" => nil}
        when Prism::TrueNode
          {"key" => key, "kind" => :bool, "value" => true}
        when Prism::FalseNode
          {"key" => key, "kind" => :bool, "value" => false}
        when Prism::LocalVariableReadNode
          reject!("hash_value_scope") unless value_node.depth.zero? && params.include?(value_node.name)
          {"key" => key, "kind" => :param, "name" => value_node.name.to_s}
        else
          reject!("unsupported_hash_value:#{value_node.class}")
        end
      end
    end

    def lookup_source(node, params)
      node = unwrap(node)
      compare = nil
      if Prism::CallNode === node && [:==, :!=].include?(node.name)
        reject!("lookup_comparison_args") unless !node.block && !node.safe_navigation? &&
                                                   node.arguments&.arguments&.one?
        reject!("unsupported_lookup_comparison:#{node.name}") unless node.name == :==
        compare = source_ref!(node.arguments.arguments.first, params)
        node = unwrap(node.receiver)
      end
      return nil unless Prism::CallNode === node && node.name == :[] && !node.block &&
                        !node.safe_navigation? && node.arguments&.arguments&.one?
      receiver = unwrap(node.receiver)
      frozen = false
      base = receiver
      if Prism::CallNode === receiver && receiver.name == :freeze
        reject!("freeze_arguments") if receiver.arguments || receiver.block || receiver.safe_navigation?
        frozen = true
        base = unwrap(receiver.receiver)
      end
      index_node = unwrap(node.arguments.arguments.first)
      case base
      when Prism::ArrayNode
        reject!("array_literal_requires_freeze") unless frozen
        entries = parse_array_literal!(base)
        {"kind" => :opt_ary_freeze, "entries" => entries, "index" => index_node,
         "compare" => compare, "frozen" => true}
      when Prism::HashNode
        entries = parse_hash_source!(base, params)
        dynamic = entries.any? { |entry| entry["kind"] == :param }
        if frozen
          reject!("dynamic_frozen_hash") if dynamic
          reject!("unsupported_frozen_hash_value") if entries.any? { |e| !%i[int nil].include?(e["kind"]) }
          {"kind" => :opt_hash_freeze, "entries" => entries, "index" => index_node,
           "compare" => compare, "frozen" => true}
        elsif dynamic
          {"kind" => :newhash, "entries" => entries, "index" => index_node,
           "compare" => compare, "frozen" => false}
        else
          reject!("unsupported_duphash_value") if entries.any? { |e| !%i[int nil].include?(e["kind"]) }
          {"kind" => :duphash, "entries" => entries, "index" => index_node,
           "compare" => compare, "frozen" => false}
        end
      else
        return nil unless frozen
        reject!("unsupported_lookup_receiver:#{base.class}")
      end
    end

    def build_lookup(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.one?
      params = method_params!(node)
      source = lookup_source(body.body.first, params)
      return nil unless source
      validate_sequence_header!(node, seq, params)
      case source["kind"]
      when :opt_ary_freeze then build_array_freeze(node, seq, index, params, source)
      when :opt_hash_freeze, :duphash then build_static_hash(node, seq, index, params, source)
      when :newhash then build_new_hash(node, seq, index, params, source)
      else reject!("unsupported_lookup_kind")
      end
    end

    def assert_no_labels!(ops)
      reject!("unexpected_label_or_branch") unless ops.all? { |op| Array === op }
    end

    def build_array_freeze(_node, seq, index, params, source)
      ops = clean_ops(seq)
      assert_no_labels!(ops)
      reject!("ary_freeze_length") unless ops.length >= 4
      head = ops[0]
      reject!("ary_freeze_instruction") unless Array === head && head[0] == :opt_ary_freeze
      reject!("ary_freeze_instruction") unless head.length == 3 && Array === head[1]
      mf = call_meta!(head[2], "freeze", 0)
      yarv_entries = head[1].map do |element|
        reject!("ary_freeze_element") unless element.nil? || Integer === element
        element
      end
      reject!("ary_freeze_values") unless yarv_entries == source["entries"]
      index_ref = source_ref!(source["index"], params)
      reject!("ary_freeze_index") unless %i[param int].include?(index_ref["kind"])
      idx_ref = match_ref!(index_ref, yarv_leaf!(ops[1], seq, params))
      reject!("ary_freeze_aref") unless Array === ops[2] && ops[2][0] == :opt_aref
      ma = call_meta!(ops[2][1], "[]", 1)
      compare = source["compare"]
      if compare
        y_source = compare
        y_ref = match_ref!(y_source, yarv_leaf!(ops[3], seq, params))
        reject!("ary_freeze_eq") unless Array === ops[4] && ops[4][0] == :opt_eq
        me = call_meta!(ops[4][1], "==", 1)
        reject!("ary_freeze_tail") unless ops.length == 6 && ops[5] == [:leave]
      else
        y_ref = nil
        me = nil
        reject!("ary_freeze_tail") unless ops.length == 4 && ops[3] == [:leave]
      end
      p = "cert#{index}"
      xs_lean = "[#{yarv_entries.map { |v| lean_opt_int(v) }.join(', ')}]"
      lean = +"namespace GenOpcodeExt\n\n"
      lean << "def #{p}_xs : List (Option Int) := #{xs_lean}\n"
      lean << render_meta("#{p}_mf", mf)
      lean << render_meta_hypothesis("#{p}_mf", "#{p}_hf", "freeze", 0)
      lean << render_meta("#{p}_ma", ma)
      lean << render_meta_hypothesis("#{p}_ma", "#{p}_ha", "[]", 1)
      if compare
        lean << render_meta("#{p}_me", me)
        lean << render_meta_hypothesis("#{p}_me", "#{p}_he", "==", 1)
      end
      if compare
        binders = ["(env : Env)", "(input : Value)"]
        hyps = []
        if idx_ref["kind"] == :param
          binders << "(i : Int)"
          hyps << "(hi : env #{idx_ref['slot']} = Value.int i)"
          idx_term = "i"
          idx_op = "Op.getLocal #{idx_ref['slot']}"
        else
          idx_term = lean_int(idx_ref["value"])
          idx_op = "Op.pushInt #{idx_term}"
        end
        if y_ref["kind"] == :param
          hyps << "(hy : env #{y_ref['slot']} = input)"
          y_term = "input"
          y_op = "Op.getLocal #{y_ref['slot']}"
        else
          y_term = render_leaf_value(y_ref)
          y_op = render_op_from_leaf(y_ref)
        end
        op_list = [
          "Op.aryFreeze #{p}_xs #{p}_mf", idx_op, "Op.aref #{p}_ma", y_op,
          "Op.eq #{p}_me", "Op.leave"
        ]
        all_binders = (binders + hyps).join(" ")
        lean << "\ntheorem translation#{index} #{all_binders} :\n"
        lean << "    run { stack := [], locals := env } #{render_ops(op_list)}\n"
        lean << "    = some { stack := [Value.bool (valueEq (optToValue (aryAt #{p}_xs #{idx_term})) #{y_term})], locals := env } := by\n"
        simp_items = ["run", "step", "#{p}_hf", "#{p}_ha", "#{p}_he"]
        simp_items << "hi" if idx_ref["kind"] == :param
        simp_items << "hy" if y_ref["kind"] == :param
        lean << "  simp [#{simp_items.join(', ')}]\n"
      else
        if idx_ref["kind"] == :param
          lean << "\ntheorem translation#{index} (env : Env) (i : Int)\n"
          lean << "    (hi : env #{idx_ref['slot']} = Value.int i) :\n"
          lean << "    run { stack := [], locals := env }\n"
          lean << "      [Op.aryFreeze #{p}_xs #{p}_mf, Op.getLocal #{idx_ref['slot']}, Op.aref #{p}_ma, Op.leave]\n"
          lean << "    = some { stack := [optToValue (aryAt #{p}_xs i)], locals := env } := by\n"
          lean << "  exact optAryFreeze_local_preserves #{p}_xs #{idx_ref['slot']} i env #{p}_mf #{p}_ma #{p}_hf #{p}_ha hi\n"
        else
          lean << "\ntheorem translation#{index} (env : Env) :\n"
          lean << "    run { stack := [], locals := env }\n"
          lean << "      [Op.aryFreeze #{p}_xs #{p}_mf, Op.pushInt #{lean_int(idx_ref['value'])}, Op.aref #{p}_ma, Op.leave]\n"
          lean << "    = some { stack := [optToValue (aryAt #{p}_xs #{lean_int(idx_ref['value'])})], locals := env } := by\n"
          lean << "  simp [run, step, #{p}_hf, #{p}_ha]\n"
        end
      end
      lean << "\nend GenOpcodeExt\n"
      ["opt_ary_freeze", lean]
    end

    def render_leaf_value(ref)
      case ref["kind"]
      when :int then "Value.int #{lean_int(ref['value'])}"
      when :nil then "Value.nil"
      when :bool then "Value.bool #{ref['value'] ? 'true' : 'false'}"
      when :symbol then "Value.sym #{lean_string(ref['value'])}"
      else reject!("unsupported_constant_leaf")
      end
    end

    def denormalize_hash_entries(hash_arg)
      reject!("yarv_hash_literal") unless Hash === hash_arg
      hash_arg.map do |key, value|
        reject!("yarv_hash_key") unless Symbol === key
        reject!("yarv_hash_value") unless value.nil? || Integer === value
        kind = value.nil? ? :nil : :int
        {"key" => key.to_s, "kind" => kind, "value" => value}
      end
    end

    def static_hash_map(entries)
      entries.each_with_object({}) do |entry, map|
        map[entry["key"]] = [entry["kind"], entry["value"]]
      end
    end

    def build_static_hash(_node, seq, index, params, source)
      ops = clean_ops(seq)
      assert_no_labels!(ops)
      reject!("hash_lookup_length") unless ops.length == 6
      first = ops[0]
      kind = source["kind"]
      if kind == :opt_hash_freeze
        reject!("hash_freeze_instruction") unless Array === first && first.length == 3 && first[0] == :opt_hash_freeze
        entries = denormalize_hash_entries(first[1])
        mf = call_meta!(first[2], "freeze", 0)
        base_op = "Op.hashFreeze #{'cert'}%d_entries #{'cert'}%d_mf"
      elsif kind == :duphash
        reject!("duphash_instruction") unless Array === first && first.length == 2 && first[0] == :duphash
        entries = denormalize_hash_entries(first[1])
        mf = nil
      else
        reject!("static_hash_kind")
      end
      source_entries = source["entries"]
      reject!("static_hash_value_kind") if source_entries.any? { |e| !%i[int nil].include?(e["kind"]) }
      reject!("hash_entries_mismatch") unless static_hash_map(source_entries) == static_hash_map(entries)
      key_source = source_ref!(source["index"], params)
      reject!("hash_key_kind") unless %i[param symbol].include?(key_source["kind"])
      key_ref = match_ref!(key_source, yarv_leaf!(ops[1], seq, params))
      raise Unsupported.new("hash_key_missing") if key_ref.nil?
      reject!("hash_aref") unless Array === ops[2] && ops[2][0] == :opt_aref
      ma = call_meta!(ops[2][1], "[]", 1)
      compare = source["compare"]
      reject!("hash_comparison_required") unless compare
      y_source = compare
      y_ref = match_ref!(y_source, yarv_leaf!(ops[3], seq, params))
      reject!("hash_eq") unless Array === ops[4] && ops[4][0] == :opt_eq
      me = call_meta!(ops[4][1], "==", 1)
      reject!("hash_tail") unless ops[5] == [:leave]
      p = "cert#{index}"
      entries_lean = "[#{entries.map { |e| "(#{lean_string(e['key'])}, #{lean_opt_int(e['value'])})" }.join(', ')}]"
      lean = +"namespace GenOpcodeExt\n\n"
      lean << "def #{p}_entries : List (String × Option Int) := #{entries_lean}\n"
      if mf
        lean << render_meta("#{p}_mf", mf)
        lean << render_meta_hypothesis("#{p}_mf", "#{p}_hf", "freeze", 0)
      end
      lean << render_meta("#{p}_ma", ma)
      lean << render_meta_hypothesis("#{p}_ma", "#{p}_ha", "[]", 1)
      lean << render_meta("#{p}_me", me)
      lean << render_meta_hypothesis("#{p}_me", "#{p}_he", "==", 1)

      binders = ["(env : Env)", "(input : Value)"]
      hyps = []
      if key_ref["kind"] == :param
        binders << "(key : String)"
        hyps << "(hk : env #{key_ref['slot']} = Value.sym key)"
        key_term = "key"
        key_op = "Op.getLocal #{key_ref['slot']}"
      else
        key_term = lean_string(key_ref["value"])
        key_op = "Op.pushSym #{key_term}"
      end
      if y_ref["kind"] == :param
        hyps << "(hy : env #{y_ref['slot']} = input)"
        y_term = "input"
        y_op = "Op.getLocal #{y_ref['slot']}"
      else
        y_term = render_leaf_value(y_ref)
        y_op = render_op_from_leaf(y_ref)
      end
      first_op =
        if kind == :opt_hash_freeze
          "Op.hashFreeze #{p}_entries #{p}_mf"
        else
          "Op.pushDupHash #{p}_entries"
        end
      op_list = [first_op, key_op, "Op.aref #{p}_ma", y_op, "Op.eq #{p}_me", "Op.leave"]
      lean << "\n-- Apply the base hash theorem to the canonical pushed-operand program.\n"
      lean << "theorem #{p}_hash_base (key : String) (input : Value) :\n"
      if kind == :opt_hash_freeze
        lean << "    run { stack := [], locals := fun _ => Value.nil }\n"
        lean << "      [Op.hashFreeze #{p}_entries #{p}_mf, Op.pushSym key, Op.aref #{p}_ma, Op.pushVal input, Op.eq #{p}_me, Op.leave]\n"
        lean << "    = some { stack := [Value.bool (valueEq (hashLookup (litEntries #{p}_entries) key) input)],\n"
        lean << "             locals := fun _ => Value.nil } :=\n"
        lean << "  (hashLiteral_preserves #{p}_entries [] key input #{p}_mf #{p}_ma #{p}_me #{p}_hf #{p}_ha #{p}_he).1\n"
      else
        lean << "    run { stack := [], locals := fun _ => Value.nil }\n"
        lean << "      [Op.pushDupHash #{p}_entries, Op.pushSym key, Op.aref #{p}_ma, Op.pushVal input, Op.eq #{p}_me, Op.leave]\n"
        lean << "    = some { stack := [Value.bool (valueEq (hashLookup (litEntries #{p}_entries) key) input)],\n"
        lean << "             locals := fun _ => Value.nil } :=\n"
        lean << "  (hashLiteral_preserves #{p}_entries [] key input\n"
        lean << "    { mid := \"freeze\", flag := 16, argc := 0 } #{p}_ma #{p}_me\n"
        lean << "    (by decide) #{p}_ha #{p}_he).2.1\n"
      end
      lean << "\ntheorem translation#{index} #{(binders + hyps).join(' ')} :\n"
      lean << "    run { stack := [], locals := env } #{render_ops(op_list)}\n"
      lean << "    = some { stack := [Value.bool (valueEq (hashLookup (litEntries #{p}_entries) #{key_term}) #{y_term})],\n"
      lean << "             locals := env } := by\n"
      simp_items = ["run", "step", "#{p}_ha", "#{p}_he"]
      simp_items << "#{p}_hf" if mf
      simp_items << "hk" if key_ref["kind"] == :param
      simp_items << "hy" if y_ref["kind"] == :param
      lean << "  simp [#{simp_items.join(', ')}]\n\n"
      lean << "end GenOpcodeExt\n"
      [kind.to_s, lean]
    end

    def build_new_hash(_node, seq, index, params, source)
      ops = clean_ops(seq)
      assert_no_labels!(ops)
      entries = source["entries"]
      reject!("newhash_empty") if entries.empty?
      reject!("newhash_key_duplicates") unless entries.map { |e| e["key"] }.uniq.length == entries.length
      key_source = source_ref!(source["index"], params)
      reject!("newhash_key_kind") unless %i[param symbol].include?(key_source["kind"])
      compare = source["compare"]
      reject!("newhash_comparison_required") unless compare
      y_source = compare
      positions = {}
      rhs_ops = []
      dynamic_names = {}
      dyn_bindings = []
      entries.each do |entry|
        # Key push (symbol keys only).
        expected_key_op = Array === ops[positions.fetch(:pos, 0)] ? ops[positions.fetch(:pos, 0)] : nil
        pos = positions.fetch(:pos, 0)
        key_ins = ops[pos]
        reject!("newhash_key_push") unless key_ins == [:putobject, entry["key"].to_sym]
        rhs_ops << "Op.pushSym #{lean_string(entry['key'])}"
        positions[:pos] = pos + 1
        val_ins = ops[positions[:pos]]
        case entry["kind"]
        when :param
          leaf = yarv_leaf!(val_ins, seq, params)
          reject!("newhash_value_param") unless leaf["kind"] == :param && leaf["name"] == entry["name"]
          unless dynamic_names.key?(entry["name"])
            var = "v#{dyn_bindings.length}"
            dynamic_names[entry["name"]] = var
            dyn_bindings << {"name" => entry["name"], "slot" => leaf["slot"], "lean" => var}
          else
            reject!("newhash_param_slot_mismatch") unless dyn_bindings.find { |b| b["name"] == entry["name"] }["slot"] == leaf["slot"]
          end
          rhs_ops << "Op.getLocal #{leaf['slot']}"
        when :int, :nil, :bool
          leaf = yarv_leaf!(val_ins, seq, params)
          expected_kind = entry["kind"]
          reject!("newhash_value_literal") unless leaf["kind"] == expected_kind && leaf["value"] == entry["value"]
          rhs_ops << render_op_from_leaf(leaf)
        else
          reject!("newhash_value_kind")
        end
        positions[:pos] += 1
      end
      pos = positions[:pos]
      newhash = ops[pos]
      reject!("newhash_instruction") unless Array === newhash && newhash[0] == :newhash &&
                                            newhash.length == 2 && newhash[1] == 2 * entries.length
      rhs_ops << "Op.newHash #{2 * entries.length}"
      pos += 1
      key_ref = match_ref!(key_source, yarv_leaf!(ops[pos], seq, params))
      key_op = render_op_from_leaf(key_ref)
      rhs_ops << key_op
      pos += 1
      reject!("newhash_aref") unless Array === ops[pos] && ops[pos][0] == :opt_aref
      ma = call_meta!(ops[pos][1], "[]", 1)
      rhs_ops << "Op.aref #{'cert'}%d_ma"
      pos += 1
      y_ref = match_ref!(y_source, yarv_leaf!(ops[pos], seq, params))
      rhs_ops << render_op_from_leaf(y_ref)
      pos += 1
      reject!("newhash_eq") unless Array === ops[pos] && ops[pos][0] == :opt_eq
      me = call_meta!(ops[pos][1], "==", 1)
      rhs_ops << "Op.eq #{'cert'}%d_me"
      pos += 1
      reject!("newhash_tail") unless pos == ops.length - 1 && ops[pos] == [:leave]
      rhs_ops << "Op.leave"
      p = "cert#{index}"
      rhs_ops = rhs_ops.map { |op| op.gsub("cert%d_", "#{p}_") }
      lean = +"namespace GenOpcodeExt\n\n"
      lean << render_meta("#{p}_ma", ma)
      lean << render_meta_hypothesis("#{p}_ma", "#{p}_ha", "[]", 1)
      lean << render_meta("#{p}_me", me)
      lean << render_meta_hypothesis("#{p}_me", "#{p}_he", "==", 1)
      dyn_params = dyn_bindings.map { |b| "(#{b['lean']} : Int)" }.join(" ")
      dyn_type = dyn_bindings.empty? ? "" : " " + dyn_bindings.map { |b| "(#{b['lean']} : Int)" }.join(" ")
      dyn_entries = entries.map do |entry|
        term =
          case entry["kind"]
          when :param then "Value.int #{dynamic_names.fetch(entry['name'])}"
          when :int then "Value.int #{lean_int(entry['value'])}"
          when :nil then "Value.nil"
          when :bool then "Value.bool #{entry['value'] ? 'true' : 'false'}"
          end
        "(#{lean_string(entry['key'])}, #{term})"
      end.join(", ")
      signature_dyn = dyn_bindings.empty? ? "" : " " + dyn_bindings.map { |b| "(#{b['lean']} : Int)" }.join(" ")
      lean << "def #{p}_dyn#{signature_dyn} : List (String × Value) := [#{dyn_entries}]\n"

      binders = ["(env : Env)", "(input : Value)"]
      hyps = []
      if key_ref["kind"] == :param
        binders << "(key : String)"
        hyps << "(hk : env #{key_ref['slot']} = Value.sym key)"
        key_term = "key"
      else
        key_term = lean_string(key_ref["value"])
      end
      if y_ref["kind"] == :param
        hyps << "(hy : env #{y_ref['slot']} = input)"
        y_term = "input"
      else
        y_term = render_leaf_value(y_ref)
      end
      dyn_bindings.each do |binding|
        binders << "(#{binding['lean']} : Int)"
        hyps << "(h#{binding['lean']} : env #{binding['slot']} = Value.int #{binding['lean']})"
      end
      call_dyn = dyn_bindings.empty? ? "" : " " + dyn_bindings.map { |b| b["lean"] }.join(" ")
      # Base newhash theorem instantiation.
      lean << "\n-- Apply the base dynamic-hash theorem to the canonical stack form.\n"
      lean << "theorem #{p}_hash_base#{signature_dyn} (key : String) (input : Value) :\n"
      lean << "    run { stack := hashStack (#{p}_dyn#{call_dyn}), locals := fun _ => Value.nil }\n"
      lean << "      [Op.newHash (2 * (#{p}_dyn#{call_dyn}).length), Op.pushSym key, Op.aref #{p}_ma, Op.pushVal input, Op.eq #{p}_me, Op.leave]\n"
      lean << "    = some { stack := [Value.bool (valueEq (hashLookup (#{p}_dyn#{call_dyn}) key) input)],\n"
      lean << "             locals := fun _ => Value.nil } :=\n"
      lean << "  (hashLiteral_preserves [] (#{p}_dyn#{call_dyn}) key input\n"
      lean << "    { mid := \"freeze\", flag := 16, argc := 0 } #{p}_ma #{p}_me\n"
      lean << "    (by decide) #{p}_ha #{p}_he).2.2\n"
      lean << "\ntheorem translation#{index} #{(binders + hyps).join(' ')} :\n"
      lean << "    run { stack := [], locals := env } #{render_ops(rhs_ops)}\n"
      lean << "    = some { stack := [Value.bool (valueEq (hashLookup (#{p}_dyn#{call_dyn}) #{key_term}) #{y_term})],\n"
      lean << "             locals := env } := by\n"
      simp_items = ["run", "step", "#{p}_ha", "#{p}_he", "#{p}_dyn", "newHashCollect"]
      simp_items << "hk" if key_ref["kind"] == :param
      simp_items << "hy" if y_ref["kind"] == :param
      dyn_bindings.each { |b| simp_items << "h#{b['lean']}" }
      lean << "  simp [#{simp_items.join(', ')}]\n\n"
      lean << "end GenOpcodeExt\n"
      ["newhash", lean]
    end

    # ------------------------------------------------------------------
    # Multiple assignment: opt_reverse and expandarray
    # ------------------------------------------------------------------

    def parse_return_tail!(node, seq, lvalues)
      body = node.body
      reject!("multi_write_body") unless Prism::StatementsNode === body && body.body.length == 2
      tail = unwrap(body.body[1])
      case tail
      when Prism::ArrayNode
        slots = tail.elements.map do |element|
          element = unwrap(element)
          reject!("unsupported_return_array_element") unless Prism::LocalVariableReadNode === element && element.depth.zero?
          reject!("return_local_not_defined") unless lvalues.include?(element.name.to_s)
          slot_for_name!(seq, element.name)
        end
        reject!("return_array_too_large") if slots.length > 64
        {:kind => :array, :slots => slots, :lvalues => lvalues}
      when Prism::LocalVariableReadNode
        reject!("return_local_depth") unless tail.depth.zero?
        reject!("return_local_not_defined") unless lvalues.include?(tail.name.to_s)
        {:kind => :local, :slot => slot_for_name!(seq, tail.name), :lvalues => lvalues}
      else
        reject!("unsupported_return_expression:#{tail.class}")
      end
    end

    def build_multi_write(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.any? &&
                        Prism::MultiWriteNode === body.body.first
      params = method_params!(node)
      validate_sequence_header!(node, seq, params)
      stmt = body.body.first
      reject!("multi_write_splat") if stmt.rest
      reject!("multi_write_rhs_targets") unless stmt.rights.empty?
      reject!("multi_write_targets") unless stmt.lefts.all? do |target|
        Prism::LocalVariableTargetNode === target && target.depth.zero?
      end
      target_names = stmt.lefts.map(&:name)
      reject!("duplicate_targets") unless target_names.uniq.length == target_names.length
      lvalues = target_names.map(&:to_s)
      target_slots = target_names.map { |name| slot_for_name!(seq, name) }
      ops = clean_ops(seq)
      assert_no_labels!(ops)
      value = unwrap(stmt.value)
      if Prism::LocalVariableReadNode === value && value.depth.zero?
        build_expandarray(node, seq, index, params, stmt, lvalues, target_slots, ops)
      elsif Prism::ArrayNode === value
        build_opt_reverse(node, seq, index, params, stmt, lvalues, target_slots, ops)
      else
        reject!("unsupported_multi_write_value:#{value.class}")
      end
    end

    def build_expandarray(node, seq, index, params, stmt, lvalues, target_slots, ops)
      n = target_slots.length
      reject!("expandarray_size") unless n >= 1
      value = unwrap(stmt.value)
      reject!("expandarray_value_scope") unless value.depth.zero? && params.include?(value.name)
      reject!("expandarray_head") unless ops.length >= n + 3 && Array === ops[0] && ops[0][0] == :getlocal_WC_0
      input_slot = slot_from_operand!(seq, ops[0][1])
      reject!("expandarray_input_slot") unless seq[10][input_slot].to_s == value.name.to_s
      reject!("expandarray_instruction") unless Array === ops[1] && ops[1] == [:expandarray, n, 0]
      target_slots.each_with_index do |slot, j|
        ins = ops[2 + j]
        reject!("expandarray_setlocal") unless Array === ins && ins[0] == :setlocal_WC_0 &&
                                               slot_from_operand!(seq, ins[1]) == slot
      end
      tail_start = 2 + n
      tail_ops = ops[tail_start..]
      tail = parse_return_tail!(node, seq, lvalues)
      p = "cert#{index}"
      slots_lean = "[#{target_slots.join(', ')}]"
      lean = +"namespace GenOpcodeExt\n\n"
      lean << "def #{p}_slots : List Nat := #{slots_lean}\n"
      lean << "def #{p}_finalEnv (env : Env) (xs : List (Option Int)) : Env :=\n"
      lean << "  assignAll env #{p}_slots (padTake #{n} xs)\n"
      if tail[:kind] == :array
        out_slots = tail[:slots]
        expected_tail = out_slots.map { |slot| [:getlocal_WC_0, seq[10].size + 2 - slot] } +
                        [[:newarray, out_slots.length], [:leave]]
        reject!("expandarray_tail") unless tail_ops == expected_tail
        lean << "def #{p}_outSlots : List Nat := [#{out_slots.join(', ')}]\n"
        lean << "def #{p}_tail : List Op := #{p}_outSlots.map Op.getLocal ++ [Op.newArray #{p}_outSlots.length, Op.leave]\n"
        lean << "\ntheorem translation#{index} (env : Env) (xs : List (Option Int))\n"
        lean << "    (hxs : env #{input_slot} = Value.ary xs) :\n"
        lean << "    run { stack := [], locals := env }\n"
        lean << "      ([Op.getLocal #{input_slot}] ++ (Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal) ++ #{p}_tail)\n"
        lean << "    = some { stack := [Value.ary ((#{p}_outSlots.map (#{p}_finalEnv env xs)).map valueToOpt)],\n"
        lean << "             locals := #{p}_finalEnv env xs } := by\n"
        lean << "  have hpre : run { stack := [], locals := env } [Op.getLocal #{input_slot}]\n"
        lean << "      = some { stack := [Value.ary xs], locals := env } := by\n"
        lean << "    simp [run, step, hxs]\n"
        lean << "  have hcore : run { stack := [Value.ary xs], locals := env }\n"
        lean << "      (Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal)\n"
        lean << "      = some { stack := [], locals := #{p}_finalEnv env xs } := by\n"
        lean << "    simpa [#{p}_finalEnv, #{p}_slots] using expandArray_preserves #{p}_slots xs env\n"
        lean << "  have htail : run { stack := [], locals := #{p}_finalEnv env xs } #{p}_tail\n"
        lean << "      = some { stack := [Value.ary ((#{p}_outSlots.map (#{p}_finalEnv env xs)).map valueToOpt)],\n"
        lean << "               locals := #{p}_finalEnv env xs } := by\n"
        lean << "    simpa [#{p}_tail] using run_getLocals_newArray (#{p}_finalEnv env xs) #{p}_outSlots\n"
        lean << "  rw [show ([Op.getLocal #{input_slot}] ++ (Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal) ++ #{p}_tail)\n"
        lean << "        = [Op.getLocal #{input_slot}] ++ ((Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal) ++ #{p}_tail) by simp [List.append_assoc]]\n"
        lean << "  rw [run_append, hpre]; dsimp only; rw [run_append, hcore]; dsimp only\n"
        lean << "  exact htail\n"
      else
        out_slot = tail[:slot]
        expected_tail = [[:getlocal_WC_0, seq[10].size + 2 - out_slot], [:leave]]
        reject!("expandarray_tail") unless tail_ops == expected_tail
        lean << "def #{p}_tail : List Op := [Op.getLocal #{out_slot}, Op.leave]\n"
        lean << "\ntheorem translation#{index} (env : Env) (xs : List (Option Int))\n"
        lean << "    (hxs : env #{input_slot} = Value.ary xs) :\n"
        lean << "    run { stack := [], locals := env }\n"
        lean << "      ([Op.getLocal #{input_slot}] ++ (Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal) ++ #{p}_tail)\n"
        lean << "    = some { stack := [#{p}_finalEnv env xs #{out_slot}], locals := #{p}_finalEnv env xs } := by\n"
        lean << "  have hpre : run { stack := [], locals := env } [Op.getLocal #{input_slot}]\n"
        lean << "      = some { stack := [Value.ary xs], locals := env } := by\n"
        lean << "    simp [run, step, hxs]\n"
        lean << "  have hcore : run { stack := [Value.ary xs], locals := env }\n"
        lean << "      (Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal)\n"
        lean << "      = some { stack := [], locals := #{p}_finalEnv env xs } := by\n"
        lean << "    simpa [#{p}_finalEnv, #{p}_slots] using expandArray_preserves #{p}_slots xs env\n"
        lean << "  have htail : run { stack := [], locals := #{p}_finalEnv env xs } #{p}_tail\n"
        lean << "      = some { stack := [#{p}_finalEnv env xs #{out_slot}], locals := #{p}_finalEnv env xs } := by\n"
        lean << "    simp [#{p}_tail, run, step]\n"
        lean << "  rw [show ([Op.getLocal #{input_slot}] ++ (Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal) ++ #{p}_tail)\n"
        lean << "        = [Op.getLocal #{input_slot}] ++ ((Op.expandArray #{n} 0 :: #{p}_slots.map Op.setLocal) ++ #{p}_tail) by simp [List.append_assoc]]\n"
        lean << "  rw [run_append, hpre]; dsimp only; rw [run_append, hcore]; dsimp only\n"
        lean << "  exact htail\n"
      end
      lean << "\nend GenOpcodeExt\n"
      ["expandarray", lean]
    end

    def build_opt_reverse(node, seq, index, params, stmt, lvalues, target_slots, ops)
      value = unwrap(stmt.value)
      rhs_nodes = value.elements.map { |e| unwrap(e) }
      n = target_slots.length
      reject!("opt_reverse_size") unless n >= 3 && rhs_nodes.length == n
      reject!("opt_reverse_length") unless ops.length >= 2 * n + 1
      prologue_ops = []
      rhs_defs = []
      rhs_nodes.each_with_index do |rhs, j|
        ins = ops[j]
        case rhs
        when Prism::LocalVariableReadNode
          reject!("opt_reverse_rhs_scope") unless rhs.depth.zero?
          reject!("opt_reverse_getlocal") unless Array === ins && ins[0] == :getlocal_WC_0
          slot = slot_from_operand!(seq, ins[1])
          reject!("opt_reverse_rhs_slot") unless seq[10][slot].to_s == rhs.name.to_s
          prologue_ops << "Op.getLocal #{slot}"
          rhs_defs << "fun e => e #{slot}"
        when Prism::IntegerNode
          leaf = yarv_leaf!(ins, seq, params)
          reject!("opt_reverse_int") unless leaf["kind"] == :int && leaf["value"] == rhs.value
          prologue_ops << "Op.pushInt #{lean_int(rhs.value)}"
          rhs_defs << "fun _ => Value.int #{lean_int(rhs.value)}"
        when Prism::NilNode
          leaf = yarv_leaf!(ins, seq, params)
          reject!("opt_reverse_nil") unless leaf["kind"] == :nil
          prologue_ops << "Op.pushVal Value.nil"
          rhs_defs << "fun _ => Value.nil"
        when Prism::TrueNode, Prism::FalseNode
          leaf = yarv_leaf!(ins, seq, params)
          expected = Prism::TrueNode === rhs
          reject!("opt_reverse_bool") unless leaf["kind"] == :bool && leaf["value"] == expected
          prologue_ops << "Op.pushVal (Value.bool #{expected ? 'true' : 'false'})"
          rhs_defs << "fun _ => Value.bool #{expected ? 'true' : 'false'}"
        else
          reject!("unsupported_opt_reverse_rhs:#{rhs.class}")
        end
      end
      reverse_ins = ops[n]
      reject!("opt_reverse_instruction") unless Array === reverse_ins && reverse_ins[0] == :opt_reverse &&
                                                 reverse_ins[1] == n
      setlocal_ops = []
      target_slots.each_with_index do |slot, j|
        ins = ops[n + 1 + j]
        reject!("opt_reverse_setlocal") unless Array === ins && ins[0] == :setlocal_WC_0 &&
                                               slot_from_operand!(seq, ins[1]) == slot
        setlocal_ops << "Op.setLocal #{slot}"
      end
      tail_start = 2 * n + 1
      tail_ops = ops[tail_start..]
      tail = parse_return_tail!(node, seq, lvalues)
      p = "cert#{index}"
      lean = +"namespace GenOpcodeExt\n\n"
      lean << "def #{p}_slots : List Nat := [#{target_slots.join(', ')}]\n"
      lean << "def #{p}_rhs : List (Env -> Value) := [#{rhs_defs.join(', ')}]\n"
      lean << "def #{p}_prologue : List Op := [#{prologue_ops.join(', ')}]\n"
      lean << "def #{p}_core : List Op := Op.optReverse #{n} :: #{p}_slots.map Op.setLocal\n"
      lean << "def #{p}_finalEnv (env : Env) : Env := multiAssignSource env #{p}_slots #{p}_rhs\n"
      if tail[:kind] == :array
        out_slots = tail[:slots]
        expected_tail = out_slots.map { |slot| [:getlocal_WC_0, seq[10].size + 2 - slot] } +
                        [[:newarray, out_slots.length], [:leave]]
        reject!("opt_reverse_tail") unless tail_ops == expected_tail
        lean << "def #{p}_outSlots : List Nat := [#{out_slots.join(', ')}]\n"
        lean << "def #{p}_tail : List Op := #{p}_outSlots.map Op.getLocal ++ [Op.newArray #{p}_outSlots.length, Op.leave]\n"
        lean << "\ntheorem translation#{index} (env : Env) :\n"
        lean << "    run { stack := [], locals := env } (#{p}_prologue ++ (#{p}_core ++ #{p}_tail))\n"
        lean << "    = some { stack := [Value.ary ((#{p}_outSlots.map (#{p}_finalEnv env)).map valueToOpt)],\n"
        lean << "             locals := #{p}_finalEnv env } := by\n"
        lean << "  have hpre : run { stack := [], locals := env } #{p}_prologue\n"
        lean << "      = some { stack := (#{p}_rhs.map (fun f => f env)).reverse, locals := env } := by\n"
        lean << "    simp [#{p}_prologue, #{p}_rhs, run, step]\n"
        lean << "  have hcore : run { stack := (#{p}_rhs.map (fun f => f env)).reverse, locals := env } #{p}_core\n"
        lean << "      = some { stack := [], locals := #{p}_finalEnv env } := by\n"
        lean << "    simpa [#{p}_core, #{p}_finalEnv, #{p}_slots, #{p}_rhs]\n"
        lean << "      using optReverse_multiAssign_preserves #{p}_slots #{p}_rhs env (by decide)\n"
        lean << "  have htail : run { stack := [], locals := #{p}_finalEnv env } #{p}_tail\n"
        lean << "      = some { stack := [Value.ary ((#{p}_outSlots.map (#{p}_finalEnv env)).map valueToOpt)],\n"
        lean << "               locals := #{p}_finalEnv env } := by\n"
        lean << "    simpa [#{p}_tail] using run_getLocals_newArray (#{p}_finalEnv env) #{p}_outSlots\n"
        lean << "  rw [run_append, hpre]; dsimp only; rw [run_append, hcore]; dsimp only\n"
        lean << "  exact htail\n"
      else
        out_slot = tail[:slot]
        expected_tail = [[:getlocal_WC_0, seq[10].size + 2 - out_slot], [:leave]]
        reject!("opt_reverse_tail") unless tail_ops == expected_tail
        lean << "def #{p}_tail : List Op := [Op.getLocal #{out_slot}, Op.leave]\n"
        lean << "\ntheorem translation#{index} (env : Env) :\n"
        lean << "    run { stack := [], locals := env } (#{p}_prologue ++ (#{p}_core ++ #{p}_tail))\n"
        lean << "    = some { stack := [#{p}_finalEnv env #{out_slot}], locals := #{p}_finalEnv env } := by\n"
        lean << "  have hpre : run { stack := [], locals := env } #{p}_prologue\n"
        lean << "      = some { stack := (#{p}_rhs.map (fun f => f env)).reverse, locals := env } := by\n"
        lean << "    simp [#{p}_prologue, #{p}_rhs, run, step]\n"
        lean << "  have hcore : run { stack := (#{p}_rhs.map (fun f => f env)).reverse, locals := env } #{p}_core\n"
        lean << "      = some { stack := [], locals := #{p}_finalEnv env } := by\n"
        lean << "    simpa [#{p}_core, #{p}_finalEnv, #{p}_slots, #{p}_rhs]\n"
        lean << "      using optReverse_multiAssign_preserves #{p}_slots #{p}_rhs env (by decide)\n"
        lean << "  have htail : run { stack := [], locals := #{p}_finalEnv env } #{p}_tail\n"
        lean << "      = some { stack := [#{p}_finalEnv env #{out_slot}], locals := #{p}_finalEnv env } := by\n"
        lean << "    simp [#{p}_tail, run, step]\n"
        lean << "  rw [run_append, hpre]; dsimp only; rw [run_append, hcore]; dsimp only\n"
        lean << "  exact htail\n"
      end
      lean << "\nend GenOpcodeExt\n"
      ["opt_reverse", lean]
    end

    # ------------------------------------------------------------------
    # Nop-containing rescue/ensure pure integer method
    # ------------------------------------------------------------------

    def parse_nop_expression(node, params)
      node = unwrap(node)
      return nil unless Prism::CallNode === node && !node.block && !node.safe_navigation?
      case node.name
      when :+
        args = node.arguments&.arguments
        receiver = unwrap(node.receiver)
        return nil unless args&.one? && Prism::IntegerNode === args.first &&
                          Prism::LocalVariableReadNode === receiver && receiver.depth.zero?
        return nil unless params.include?(receiver.name)
        {:op => :plus, "param" => receiver.name.to_s, "k" => args.first.value, "call" => node}
      when :abs
        receiver = unwrap(node.receiver)
        return nil unless !node.arguments && Prism::LocalVariableReadNode === receiver && receiver.depth.zero?
        return nil unless params.include?(receiver.name)
        {:op => :abs, "param" => receiver.name.to_s, "call" => node}
      when :succ
        receiver = unwrap(node.receiver)
        return nil unless !node.arguments && Prism::LocalVariableReadNode === receiver && receiver.depth.zero?
        return nil unless params.include?(receiver.name)
        {:op => :succ, "param" => receiver.name.to_s, "call" => node}
      end
    end

    def nop_source(node, seq, params)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.one?
      first = body.body.first
      return nil unless Prism::BeginNode === first
      reject!("begin_else") if first.else_clause
      reject!("begin_without_rescue_or_ensure") unless first.rescue_clause || first.ensure_clause
      stmts = first.statements
      reject!("begin_body") unless Prism::StatementsNode === stmts && stmts.body.one?
      expr = parse_nop_expression(stmts.body.first, params)
      reject!("unsupported_nop_expression") unless expr
      if first.rescue_clause
        reject!("rescue_clause_shape") unless Prism::StatementsNode === first.rescue_clause.statements &&
                                              first.rescue_clause.statements.body.one?
        fallback = unwrap(first.rescue_clause.statements.body.first)
        reject!("unsupported_rescue_fallback") unless [Prism::IntegerNode, Prism::NilNode,
                                                      Prism::TrueNode, Prism::FalseNode].any? { |klass| klass === fallback }
      end
      if first.ensure_clause
        reject!("ensure_clause_shape") unless Prism::StatementsNode === first.ensure_clause.statements &&
                                              first.ensure_clause.statements.body.one?
        ensure_expr = unwrap(first.ensure_clause.statements.body.first)
        reject!("unsupported_ensure_expression") unless [Prism::IntegerNode, Prism::NilNode,
                                                         Prism::TrueNode, Prism::FalseNode].any? { |klass| klass === ensure_expr }
      end
      expr
    end

    STRIP_NOPS_LEAN = <<~'LEAN'
      def stripNops : List Op -> List Op
        | [] => []
        | .nop :: rest => stripNops rest
        | op :: rest => op :: stripNops rest

      theorem stripNops_preserves (st : State) (ops : List Op) :
          run st ops = run st (stripNops ops) := by
        induction ops generalizing st with
        | nil => rfl
        | cons op rest ih =>
            cases op with
            | nop =>
                simp only [stripNops]
                rw [show Op.nop :: rest = [] ++ [Op.nop] ++ rest by rfl, nop_preserves]
                exact ih st
            | pushVal v =>
                simp only [stripNops]
                cases h : step st (Op.pushVal v) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | pushInt n =>
                simp only [stripNops]
                cases h : step st (Op.pushInt n) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | pushSym s =>
                simp only [stripNops]
                cases h : step st (Op.pushSym s) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | pushAry xs =>
                simp only [stripNops]
                cases h : step st (Op.pushAry xs) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | pushHash entries =>
                simp only [stripNops]
                cases h : step st (Op.pushHash entries) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | pushDupHash entries =>
                simp only [stripNops]
                cases h : step st (Op.pushDupHash entries) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | newHash operand =>
                simp only [stripNops]
                cases h : step st (Op.newHash operand) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | aryFreeze xs m =>
                simp only [stripNops]
                cases h : step st (Op.aryFreeze xs m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | hashFreeze entries m =>
                simp only [stripNops]
                cases h : step st (Op.hashFreeze entries m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | dup =>
                simp only [stripNops]
                cases h : step st Op.dup with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | pop =>
                simp only [stripNops]
                cases h : step st Op.pop with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | swap =>
                simp only [stripNops]
                cases h : step st Op.swap with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | optReverse n =>
                simp only [stripNops]
                cases h : step st (Op.optReverse n) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | expandArray n flags =>
                simp only [stripNops]
                cases h : step st (Op.expandArray n flags) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | getLocal slot =>
                simp only [stripNops]
                cases h : step st (Op.getLocal slot) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | setLocal slot =>
                simp only [stripNops]
                cases h : step st (Op.setLocal slot) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | aref m =>
                simp only [stripNops]
                cases h : step st (Op.aref m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | eq m =>
                simp only [stripNops]
                cases h : step st (Op.eq m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | optPlus m =>
                simp only [stripNops]
                cases h : step st (Op.optPlus m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | optSucc m =>
                simp only [stripNops]
                cases h : step st (Op.optSucc m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | optAbs m =>
                simp only [stripNops]
                cases h : step st (Op.optAbs m) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | newArray n =>
                simp only [stripNops]
                cases h : step st (Op.newArray n) with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
            | leave =>
                simp only [stripNops]
                cases h : step st Op.leave with
                | none => simp [run, h]
                | some st' => simp [run, h, ih st']
    LEAN

    def build_nop(node, seq, index)
      body = node.body
      return nil unless Prism::StatementsNode === body && body.body.one? &&
                        Prism::BeginNode === body.body.first
      params = method_params!(node)
      # Rescue/ensure methods carry an exception table; only their normal pure
      # linear path is modelled here.
      validate_sequence_header!(node, seq, params, allow_catch: true)
      expr = nop_source(node, seq, params)
      reject!("nop_source") unless expr
      ops = clean_ops(seq)
      linear = ops.reject { |op| Symbol === op }
      reject!("nop_not_present") unless linear.any? { |op| op == [:nop] }
      x_ref = {"kind" => :param, "name" => expr["param"]}
      # Reconstruct the expected non-label, non-nop linear program.
      x_slot = slot_for_name!(seq, expr["param"])
      non_nops = linear.reject { |op| op == [:nop] }
      reject!("nop_missing_leave") unless non_nops.last == [:leave]
      params_ref = params
      case expr[:op]
      when :plus
        reject!("nop_plus_length") unless non_nops.length == 4
        head = non_nops[0]
        reject!("nop_plus_getlocal") unless Array === head && head[0] == :getlocal_WC_0 &&
                                           slot_from_operand!(seq, head[1]) == x_slot
        lit = yarv_leaf!(non_nops[1], seq, params_ref)
        reject!("nop_plus_literal") unless lit["kind"] == :int && lit["value"] == expr["k"]
        reject!("nop_plus_call") unless Array === non_nops[2] && non_nops[2][0] == :opt_plus
        meta = call_meta!(non_nops[2][1], "+", 1)
      when :abs
        reject!("nop_abs_length") unless non_nops.length == 3
        head = non_nops[0]
        reject!("nop_abs_getlocal") unless Array === head && head[0] == :getlocal_WC_0 &&
                                          slot_from_operand!(seq, head[1]) == x_slot
        reject!("nop_abs_call") unless Array === non_nops[1] && non_nops[1][0] == :opt_send_without_block
        meta = call_meta!(non_nops[1][1], "abs", 0)
      when :succ
        reject!("nop_succ_length") unless non_nops.length == 3
        head = non_nops[0]
        reject!("nop_succ_getlocal") unless Array === head && head[0] == :getlocal_WC_0 &&
                                           slot_from_operand!(seq, head[1]) == x_slot
        reject!("nop_succ_call") unless Array === non_nops[1] && non_nops[1][0] == :opt_succ
        meta = call_meta!(non_nops[1][1], "succ", 0)
      end
      # Map the actual linear sequence (labels dropped) including nops.
      op_terms = linear.map do |ins|
        if ins == [:nop]
          "Op.nop"
        elsif Array === ins && ins[0] == :getlocal_WC_0
          reject!("nop_extra_getlocal") unless slot_from_operand!(seq, ins[1]) == x_slot
          "Op.getLocal #{x_slot}"
        elsif Array === ins && ins[0] == :leave
          "Op.leave"
        elsif expr[:op] == :plus && ins == non_nops[1]
          "Op.pushInt #{lean_int(expr['k'])}"
        elsif expr[:op] == :plus && ins == non_nops[2]
          "Op.optPlus #{'cert'}%d_m"
        elsif expr[:op] == :abs && ins == non_nops[1]
          "Op.optAbs #{'cert'}%d_m"
        elsif expr[:op] == :succ && ins == non_nops[1]
          "Op.optSucc #{'cert'}%d_m"
        else
          reject!("nop_unexpected_instruction:#{ins.inspect}")
        end
      end
      p = "cert#{index}"
      op_terms = op_terms.map { |term| term.gsub("cert%d_", "#{p}_") }
      clean_terms = op_terms.reject { |term| term == "Op.nop" }
      lean = +"namespace GenOpcodeExt\n\n"
      lean << STRIP_NOPS_LEAN
      lean << "\n"
      lean << render_meta("#{p}_m", meta)
      mid = expr[:op] == :plus ? "+" : (expr[:op] == :abs ? "abs" : "succ")
      argc = expr[:op] == :plus ? 1 : 0
      lean << render_meta_hypothesis("#{p}_m", "#{p}_h", mid, argc)
      lean << "def #{p}_actual : List Op := #{render_ops(op_terms)}\n"
      lean << "def #{p}_clean : List Op := #{render_ops(clean_terms)}\n"
      lean << "\ntheorem translation#{index} (env : Env) (a : Int)\n"
      lean << "    (ha : env #{x_slot} = Value.int a) :\n"
      lean << "    run { stack := [], locals := env } #{p}_actual\n"
      expected =
        case expr[:op]
        when :plus then "Value.int (a + #{lean_int(expr['k'])})"
        when :abs then "Value.int (intAbs a)"
        when :succ then "Value.int (a + 1)"
        end
      lean << "    = some { stack := [#{expected}], locals := env } := by\n"
      lean << "  have hstrip : run { stack := [], locals := env } #{p}_actual\n"
      lean << "      = run { stack := [], locals := env } #{p}_clean := by\n"
      lean << "    simpa [#{p}_actual, #{p}_clean, stripNops] using\n"
      lean << "      stripNops_preserves { stack := [], locals := env } #{p}_actual\n"
      lean << "  rw [hstrip]\n"
      if expr[:op] == :plus
        lean << "  exact getlocal_add_const_preserves #{x_slot} a #{lean_int(expr['k'])} env #{p}_m #{p}_h ha\n"
      else
        lean << "  simp [#{p}_clean, run, step, #{p}_h, ha, intAbs]\n"
      end
      lean << "\nend GenOpcodeExt\n"
      ["nop", lean]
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
        "tool" => "gen_opcode_ext",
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
                    taxonomy["verified_count"] == 62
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
